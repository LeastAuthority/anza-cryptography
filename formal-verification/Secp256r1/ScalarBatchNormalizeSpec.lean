import Secp256r1.CurveImplementationProof

/-!
# Refinement of the translated batch-normalization routine

This module proves the forward prefix-product and reverse batch-inversion
loops generated from `group::batch_normalize`.  Identity points contribute
the multiplicative unit, so the sole field inversion is always applied to a
nonzero value.  The eventual public theorem specializes the result to the
16-entry table used by translated variable-time scalar multiplication.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Secp256r1.ScalarBatchNormalizeSpec

open CanonicalField P256Curve CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveFieldPrimitiveSpec

noncomputable section

set_option maxHeartbeats 200000
set_option maxRecDepth 8192

local instance : DecidableEq Rep := Classical.decEq _
local instance : Inhabited ProjectiveRep := ⟨ProjectiveRep.identity⟩
local instance : Inhabited group.AffinePoint :=
  ⟨group.AffinePoint.IDENTITY⟩

/-- Forget the proof fields in an array of canonical projective points. -/
def rawProjectiveArray {N : Std.Usize}
    (points : Array ProjectiveRep N) : Array group.ProjectivePoint N :=
  ⟨points.val.map Subtype.val, by simpa using points.property⟩

/-- The nonzero factor contributed by a projective point. -/
def zFactor (p : ProjectiveRep) : Rep :=
  if p.z = 0 then 1 else p.z

/-- Product of the nonzero projective `z` coordinates before index `i`. -/
def prefixProduct (points : List ProjectiveRep) (i : Nat) : Rep :=
  ((points.take i).map zFactor).prod

theorem zFactor_ne_zero (p : ProjectiveRep) : zFactor p ≠ 0 := by
  unfold zFactor
  split
  · simp
  · assumption

theorem prefixProduct_ne_zero (points : List ProjectiveRep) (i : Nat) :
    prefixProduct points i ≠ 0 := by
  unfold prefixProduct
  apply List.prod_ne_zero
  intro hzero
  rcases List.mem_map.mp hzero with ⟨p, _, hp⟩
  exact zFactor_ne_zero p hp

theorem prefixProduct_zero (points : List ProjectiveRep) :
    prefixProduct points 0 = 1 := by
  simp [prefixProduct]

theorem prefixProduct_succ (points : List ProjectiveRep) (i : Nat)
    (hi : i < points.length) :
    prefixProduct points (i + 1) =
      prefixProduct points i * zFactor points[i] := by
  unfold prefixProduct
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

theorem list_getElem!_eq_getElem {A : Type} [Inhabited A]
    (xs : List A) (i : Nat) (hi : i < xs.length) : xs[i]! = xs[i] := by
  rw [List.getElem!_eq_getElem?_getD]
  have hopt : xs[i]? = some xs[i] :=
    (List.getElem?_eq_some_getElem_iff hi).mpr trivial
  rw [hopt]
  rfl

/-- Exact translated identity test on a well-formed projective point. -/
theorem projective_is_identity_exact (p : ProjectiveRep) :
    group.ProjectivePoint.is_identity p.1 = ok (decide (p.z = 0)) := by
  unfold group.ProjectivePoint.is_identity
  simpa only [ProjectiveRep.z] using isZero_exact p.z

/-- Raw canonical representative of a prefix product. -/
def prefixRaw (points : List ProjectiveRep) (i : Nat) : field.FieldElement :=
  (prefixProduct points i).1

def ForwardInv {N : Std.Usize} (points : Array ProjectiveRep N)
    (state : (Array field.FieldElement N) × field.FieldElement × Std.Usize) :
    Prop :=
  let (products, acc, i) := state
  i.val ≤ N.val ∧
  acc = prefixRaw points.val i.val ∧
  ∀ (j : Nat) (hj : j < products.val.length), j < i.val →
    products.val[j] = prefixRaw points.val j

def ForwardPost {N : Std.Usize} (points : Array ProjectiveRep N)
    (state : (Array field.FieldElement N) × field.FieldElement) : Prop :=
  let (products, acc) := state
  acc = prefixRaw points.val N.val ∧
  ∀ (j : Nat) (hj : j < products.val.length),
    products.val[j] = prefixRaw points.val j

theorem forward_body_spec {N : Std.Usize}
    (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N) (acc : field.FieldElement)
    (i : Std.Usize) (hinv : ForwardInv points (products, acc, i)) :
    group.batch_normalize_loop0.body (rawProjectiveArray points)
        products acc i ⦃ flow =>
      match flow with
      | .done out => ForwardPost points out
      | .cont next => ForwardInv points next ∧
          N.val - next.2.2.val < N.val - i.val ⦄ := by
  simp only [ForwardInv] at hinv
  rcases hinv with ⟨hiN, hacc, hproducts⟩
  unfold group.batch_normalize_loop0.body
  split
  · rename_i hi
    step as ⟨point, hpoint⟩
    step as ⟨products', hproducts'⟩
    have hipoints : i.val < points.val.length := by simpa using hi
    let p : ProjectiveRep := points.val[i.val]
    have hpointp : point = p.1 := by
      rw [hpoint]
      simp [rawProjectiveArray, p, hipoints]
    rw [hpointp, projective_is_identity_exact p]
    by_cases hz : p.z = 0
    · simp [hz]
      step as ⟨i', hi'⟩
      simp only [ForwardInv]
      constructor
      · constructor
        · have hiNat : i.val < N.val := by simpa using hi
          omega
        · constructor
          · rw [hacc]
            change (prefixProduct points.val i.val).1 =
                (prefixProduct points.val i'.val).1
            apply congrArg Subtype.val
            rw [hi', prefixProduct_succ points.val i.val hipoints]
            change prefixProduct points.val i.val =
              prefixProduct points.val i.val * zFactor p
            rw [show zFactor p = 1 by simp [zFactor, hz]]
            simp
          · intro j hj hji'
            simp only [hproducts', Array.set_val_eq] at hj ⊢
            by_cases hji : j = i.val
            · subst j
              rw [List.getElem_set_self]
              exact hacc
            · rw [List.getElem_set_ne (by omega)]
              exact hproducts j (by simpa using hj) (by omega)
      · have hiNat : i.val < N.val := by simpa using hi
        omega
    · simp [hz]
      have hmul := mul_exact (prefixProduct points.val i.val) p.z
      have hmulRaw :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
              (prefixRaw points.val i.val) p.1.z =
            ok ((prefixProduct points.val i.val * p.z).1) := by
        simpa only [prefixRaw, ProjectiveRep.z] using hmul
      rw [hacc, hmulRaw]
      step as ⟨i', hi'⟩
      simp only [ForwardInv]
      constructor
      · constructor
        · have hiNat : i.val < N.val := by simpa using hi
          omega
        · constructor
          · change (prefixProduct points.val i.val * p.z).1 =
                (prefixProduct points.val i'.val).1
            apply congrArg Subtype.val
            rw [hi', prefixProduct_succ points.val i.val hipoints]
            change prefixProduct points.val i.val * p.z =
              prefixProduct points.val i.val * zFactor p
            rw [show zFactor p = p.z by simp [zFactor, hz]]
          · intro j hj hji'
            simp only [hproducts', Array.set_val_eq] at hj ⊢
            by_cases hji : j = i.val
            · subst j
              rw [List.getElem_set_self]
              exact hacc
            · rw [List.getElem_set_ne (by omega)]
              exact hproducts j (by simpa using hj) (by omega)
      · have hiNat : i.val < N.val := by simpa using hi
        omega
  · rename_i hi
    simp only [ForwardPost]
    have hnotlt : ¬ i.val < N.val := by simpa using hi
    have hieq : i.val = N.val := by omega
    constructor
    · simpa [hieq] using hacc
    · intro j hj
      have hjN : j < N.val := by simpa [products.property] using hj
      exact hproducts j hj (by omega)

theorem forward_loop_spec {N : Std.Usize}
    (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N) (acc : field.FieldElement)
    (i : Std.Usize) (hinv : ForwardInv points (products, acc, i)) :
    group.batch_normalize_loop0 (rawProjectiveArray points)
      products acc i ⦃ ForwardPost points ⦄ := by
  unfold group.batch_normalize_loop0
  apply loop.spec_decr_nat
    (fun state => N.val - state.2.2.val)
    (ForwardInv points) (ForwardPost points)
  · intro state hstate
    rcases state with ⟨products, acc, i⟩
    apply WP.spec_mono (forward_body_spec points products acc i hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

theorem oneRaw_eq_rep_one :
    field.FieldElement.ONE = (1 : Rep).1 := by
  change oneRaw = (1 : Rep).1
  exact congrArg Subtype.val oneFieldRep_eq_one

theorem forward_complete {N : Std.Usize}
    (points : Array ProjectiveRep N) :
    group.batch_normalize_loop0 (rawProjectiveArray points)
      (Array.repeat N field.FieldElement.ONE) field.FieldElement.ONE 0#usize
      ⦃ ForwardPost points ⦄ := by
  apply forward_loop_spec
  simp only [ForwardInv]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [oneRaw_eq_rep_one]
    change (1 : Rep).1 = (prefixProduct points.val 0).1
    rw [prefixProduct_zero]
  · intro j _ hj
    norm_num at hj

theorem z_eq_zero_iff (p : ProjectiveRep) :
    p.z = 0 ↔ p.1.z = zeroRaw := by
  have hzero' := congrArg Subtype.val zeroFieldRep_eq_zero
  change zeroRaw = (0 : Rep).1 at hzero'
  have hzero : (0 : Rep).1 = zeroRaw := hzero'.symm
  constructor
  · intro h
    exact (congrArg Subtype.val h).trans hzero
  · intro h
    apply Subtype.ext
    exact h.trans hzero.symm

/-- The canonical affine value denoted by a projective representative. -/
def normalizedAffine (p : ProjectiveRep) : AffineRep :=
  AffineRep.ofMathlib p.toAffine

theorem normalizedAffine_toMathlib (p : ProjectiveRep) :
    (normalizedAffine p).toMathlib = p.toAffine :=
  AffineRep.toMathlib_ofMathlib p.toAffine

theorem normalizedAffine_raw_of_zero (p : ProjectiveRep) (hz : p.z = 0) :
    (normalizedAffine p).1 = group.AffinePoint.IDENTITY := by
  have hzraw : p.1.z = zeroRaw := (z_eq_zero_iff p).mp hz
  rw [normalizedAffine, ProjectiveRep.toAffine_of_z_eq_zeroRaw p hzraw]
  change rustAffineIdentity = group.AffinePoint.IDENTITY
  unfold rustAffineIdentity group.AffinePoint.IDENTITY
  rw [generated_zero]

/-- Raw affine coordinates produced from an already-computed inverse of `z`. -/
def affineRawWithInverse (p : ProjectiveRep) (zinv : Rep) :
    group.AffinePoint :=
  { x := (p.x * (zinv * zinv)).1
    y := (p.y * (zinv * zinv) * zinv).1
    infinity := false }

theorem affineRawWithInverse_eq_normalized (p : ProjectiveRep)
    (hz : p.z ≠ 0) :
    affineRawWithInverse p p.z⁻¹ = (normalizedAffine p).1 := by
  have hx : p.x * (p.z⁻¹ * p.z⁻¹) = p.normalizedX := by
    simp only [ProjectiveRep.normalizedX, div_eq_mul_inv, pow_two,
      mul_inv]
  have hy : p.y * (p.z⁻¹ * p.z⁻¹) * p.z⁻¹ = p.normalizedY := by
    simp only [ProjectiveRep.normalizedY, div_eq_mul_inv, pow_succ,
      pow_zero, one_mul, mul_inv, mul_assoc]
  have hzraw : p.1.z ≠ zeroRaw := (z_eq_zero_iff p).not.mp hz
  rw [normalizedAffine, ProjectiveRep.toAffine_of_z_ne_zeroRaw p hzraw]
  simp only [affineRawWithInverse, WeierstrassCurve.Affine.Point.mk,
    AffineRep.ofMathlib]
  rw [hx, hy]

def ProductsCorrect {N : Std.Usize} (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N) : Prop :=
  ∀ (j : Nat) (hj : j < products.val.length),
    products.val[j] = prefixRaw points.val j

def ReverseInv {N : Std.Usize} (points : Array ProjectiveRep N)
    (state : field.FieldElement × Array group.AffinePoint N × Std.Usize) :
    Prop :=
  let (accInv, out, i) := state
  i.val ≤ N.val ∧
  accInv = ((prefixProduct points.val i.val)⁻¹).1 ∧
  (∀ (j : Nat) (hj : j < out.val.length), j < i.val →
    out.val[j] = group.AffinePoint.IDENTITY) ∧
  (∀ (j : Nat) (hj : j < out.val.length), i.val ≤ j →
    out.val[j] = (normalizedAffine points.val[j]!).1)

def ReversePost {N : Std.Usize} (points : Array ProjectiveRep N)
    (out : Array group.AffinePoint N) : Prop :=
  ∀ (j : Nat) (hj : j < out.val.length),
    out.val[j] = (normalizedAffine points.val[j]!).1

theorem reverse_body_spec {N : Std.Usize}
    (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N)
    (hproducts : ProductsCorrect points products)
    (accInv : field.FieldElement) (out : Array group.AffinePoint N)
    (i : Std.Usize) (hinv : ReverseInv points (accInv, out, i)) :
    group.batch_normalize_loop1.body (rawProjectiveArray points)
        products accInv out i ⦃ flow =>
      match flow with
      | .done out' => ReversePost points out'
      | .cont next => ReverseInv points next ∧ next.2.2.val < i.val ⦄ := by
  simp only [ReverseInv] at hinv
  rcases hinv with ⟨hiN, haccInv, hunprocessed, hprocessed⟩
  unfold group.batch_normalize_loop1.body
  split
  · rename_i hi
    step as ⟨i1, hi1⟩
    step as ⟨point, hpoint⟩
    have hiPos : 0 < i.val := by simpa using hi
    have hi1Nat : i1.val = i.val - 1 := hi1
    have hi1Points : i1.val < points.val.length := by
      have hiNat : i.val ≤ N.val := hiN
      simpa [points.property] using (show i1.val < N.val by omega)
    let p : ProjectiveRep := points.val[i1.val]
    have hpointp : point = p.1 := by
      rw [hpoint]
      simp [rawProjectiveArray, p]
    rw [hpointp, projective_is_identity_exact p]
    by_cases hz : p.z = 0
    · simp [hz]
      simp only [ReverseInv]
      constructor
      · constructor
        · omega
        · constructor
          · rw [haccInv]
            apply congrArg Subtype.val
            have hs := prefixProduct_succ points.val i1.val hi1Points
            rw [show i.val = i1.val + 1 by omega, hs]
            change (prefixProduct points.val i1.val * zFactor p)⁻¹ =
              (prefixProduct points.val i1.val)⁻¹
            rw [show zFactor p = 1 by simp [zFactor, hz]]
            simp
          · constructor
            · intro j hj hji1
              exact hunprocessed j hj (by omega)
            · intro j hj hi1j
              by_cases hji : j = i1.val
              · subst j
                have hpget : points.val[i1.val]! = p := by
                  exact (list_getElem!_eq_getElem points.val i1.val hi1Points)
                rw [hpget]
                rw [normalizedAffine_raw_of_zero p hz]
                exact hunprocessed i1.val hj (by omega)
              · exact hprocessed j hj (by omega)
      · omega
    · simp [hz]
      step as ⟨product, hproduct⟩
      have hproductPrefix : product = prefixRaw points.val i1.val := by
        rw [hpoint] at hpointp
        rw [hproduct]
        exact hproducts i1.val (by simpa [products.property] using hi1Points)
      have hzInv :
          (prefixProduct points.val i.val)⁻¹ *
              prefixProduct points.val i1.val = p.z⁻¹ := by
        have hs := prefixProduct_succ points.val i1.val hi1Points
        rw [show i.val = i1.val + 1 by omega, hs]
        rw [show zFactor p = p.z by simp [zFactor, hz]]
        rw [mul_inv,
          mul_comm (prefixProduct points.val i1.val)⁻¹ p.z⁻¹,
          mul_assoc,
          inv_mul_cancel₀ (prefixProduct_ne_zero points.val i1.val), mul_one]
      have hmulZ := mul_exact
        ((prefixProduct points.val i.val)⁻¹)
        (prefixProduct points.val i1.val)
      have hzinvRun :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
              accInv product = ok (p.z⁻¹).1 := by
        rw [haccInv, hproductPrefix]
        simpa [hzInv] using hmulZ
      rw [hzinvRun]
      have hmulAcc := mul_exact
        ((prefixProduct points.val i.val)⁻¹) p.z
      have haccNext :
          (prefixProduct points.val i.val)⁻¹ * p.z =
            (prefixProduct points.val i1.val)⁻¹ := by
        have hs := prefixProduct_succ points.val i1.val hi1Points
        rw [show i.val = i1.val + 1 by omega, hs]
        rw [show zFactor p = p.z by simp [zFactor, hz]]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      have haccNextRun :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
              accInv p.1.z =
            ok ((prefixProduct points.val i1.val)⁻¹).1 := by
        have hmulAcc' := hmulAcc
        rw [haccNext] at hmulAcc'
        rw [haccInv]
        simpa only [ProjectiveRep.z] using hmulAcc'
      rw [haccNextRun]
      simp only [bind_tc_ok]
      rw [SquareRefinement.field_square_eq_rep p.z⁻¹]
      simp only [bind_tc_ok]
      have hmulX := mul_exact p.x (p.z⁻¹ * p.z⁻¹)
      have hmulXRaw :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
              p.1.x (p.z⁻¹ * p.z⁻¹).1 =
            ok (p.x * (p.z⁻¹ * p.z⁻¹)).1 := by
        simpa only [ProjectiveRep.x] using hmulX
      rw [hmulXRaw]
      simp only [bind_tc_ok]
      have hmulY := mul_exact p.y (p.z⁻¹ * p.z⁻¹)
      have hmulYRaw :
          field.FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul
              p.1.y (p.z⁻¹ * p.z⁻¹).1 =
            ok (p.y * (p.z⁻¹ * p.z⁻¹)).1 := by
        simpa only [ProjectiveRep.y] using hmulY
      rw [hmulYRaw]
      simp only [bind_tc_ok]
      rw [mul_exact (p.y * (p.z⁻¹ * p.z⁻¹)) p.z⁻¹]
      step as ⟨out', hout'⟩
      simp only [ReverseInv]
      constructor
      · constructor
        · omega
        · constructor
          · trivial
          · constructor
            · intro j hj hji1
              simp only [hout', Array.set_val_eq] at hj ⊢
              rw [List.getElem_set_ne (by omega)]
              exact hunprocessed j (by simpa using hj) (by omega)
            · intro j hj hi1j
              simp only [hout', Array.set_val_eq] at hj ⊢
              by_cases hji : j = i1.val
              · subst j
                rw [List.getElem_set_self]
                have hpget : points.val[i1.val]! = p := by
                  exact (list_getElem!_eq_getElem points.val i1.val hi1Points)
                rw [hpget]
                exact affineRawWithInverse_eq_normalized p hz
              · rw [List.getElem_set_ne (by omega)]
                exact hprocessed j (by simpa using hj) (by omega)
      · omega
  · rename_i hi
    simp only [ReversePost]
    have hnotpos : ¬ 0 < i.val := by simpa using hi
    intro j hj
    exact hprocessed j hj (by omega)

theorem reverse_loop_spec {N : Std.Usize}
    (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N)
    (hproducts : ProductsCorrect points products)
    (accInv : field.FieldElement) (out : Array group.AffinePoint N)
    (i : Std.Usize) (hinv : ReverseInv points (accInv, out, i)) :
    group.batch_normalize_loop1 (rawProjectiveArray points)
      products accInv out i ⦃ ReversePost points ⦄ := by
  unfold group.batch_normalize_loop1
  apply loop.spec_decr_nat
    (fun state => state.2.2.val)
    (ReverseInv points) (ReversePost points)
  · intro state hstate
    rcases state with ⟨accInv, out, i⟩
    apply WP.spec_mono
      (reverse_body_spec points products hproducts accInv out i hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

theorem reverse_complete {N : Std.Usize}
    (points : Array ProjectiveRep N)
    (products : Array field.FieldElement N)
    (hproducts : ProductsCorrect points products) :
    group.batch_normalize_loop1 (rawProjectiveArray points) products
      ((prefixProduct points.val N.val)⁻¹).1
      (Array.repeat N group.AffinePoint.IDENTITY) N
      ⦃ ReversePost points ⦄ := by
  apply reverse_loop_spec points products hproducts
  simp only [ReverseInv]
  refine ⟨le_rfl, trivial, ?_, ?_⟩
  · intro j hj _
    simp [Array.repeat, hj]
  · intro j hj hNj
    have hjN : j < N.val := by
      simpa [(Array.repeat N group.AffinePoint.IDENTITY).property] using hj
    omega

/-- The actual generated batch-normalization evaluator succeeds and every
output entry is exactly the canonical affine encoding of the corresponding
well-formed projective input.  This generic theorem in particular covers the
16-entry scalar-multiplication table. -/
theorem batch_normalize_exact {N : Std.Usize}
    (points : Array ProjectiveRep N) :
    ∃ out : Array group.AffinePoint N,
      group.batch_normalize (rawProjectiveArray points) = ok out ∧
      ReversePost points out := by
  obtain ⟨forward, hforwardRun, hforwardPost⟩ :=
    WP.spec_imp_exists (forward_complete points)
  rcases forward with ⟨products, acc⟩
  simp only [ForwardPost] at hforwardPost
  rcases hforwardPost with ⟨hacc, hproducts⟩
  have hproducts' : ProductsCorrect points products := hproducts
  have hinvert := ImplementationProof.rustRefinesField.invert_nonzero
    (prefixProduct points.val N.val)
    (prefixProduct_ne_zero points.val N.val)
  have hinvert' :
      field.FieldElement.invert (prefixRaw points.val N.val) =
        ok (some ((prefixProduct points.val N.val)⁻¹).1) := by
    simpa only [field.verification_invert, prefixRaw] using hinvert
  obtain ⟨out, houtRun, houtPost⟩ :=
    WP.spec_imp_exists (reverse_complete points products hproducts')
  refine ⟨out, ?_, houtPost⟩
  unfold group.batch_normalize
  simp only [hforwardRun, bind_tc_ok]
  rw [hacc]
  change (do
    let o ← field.FieldElement.invert (prefixRaw points.val N.val)
    match o with
    | none => ok (Array.repeat N group.AffinePoint.IDENTITY)
    | some acc_inverse =>
        group.batch_normalize_loop1 (rawProjectiveArray points) products
          acc_inverse (Array.repeat N group.AffinePoint.IDENTITY) N) = ok out
  rw [hinvert']
  exact houtRun

/-- Final form consumed by the translated scalar-multiplication proof. -/
theorem batch_normalize_16_exact
    (points : Array ProjectiveRep 16#usize) :
    ∃ out : Array group.AffinePoint 16#usize,
      group.batch_normalize (rawProjectiveArray points) = ok out ∧
      ∀ (j : Nat) (hj : j < 16),
        ∃ hout : AffineWellFormed out.val[j]!,
          AffineRep.toMathlib (⟨out.val[j]!, hout⟩ : AffineRep) =
            ProjectiveRep.toAffine points.val[j]! := by
  obtain ⟨out, hrun, hpost⟩ := batch_normalize_exact points
  refine ⟨out, hrun, ?_⟩
  intro j hj
  have hjOut : j < out.val.length := by
    simpa [out.property] using hj
  have hjPoints : j < points.val.length := by
    simpa [points.property] using hj
  let p : ProjectiveRep := points.val[j]
  have hpget : points.val[j]! = p :=
    list_getElem!_eq_getElem points.val j hjPoints
  have houtget : out.val[j]! = out.val[j] :=
    list_getElem!_eq_getElem out.val j hjOut
  have hraw : out.val[j]! = (normalizedAffine p).1 := by
    rw [houtget, hpost j hjOut, hpget]
  have hwf : AffineWellFormed out.val[j]! := by
    rw [hraw]
    exact (normalizedAffine p).2
  refine ⟨hwf, ?_⟩
  have heq : (⟨out.val[j]!, hwf⟩ : AffineRep) = normalizedAffine p :=
    Subtype.ext hraw
  rw [heq, normalizedAffine_toMathlib, hpget]

/-- Hoare-style form convenient for composition with the surrounding
generated scalar-multiplication evaluator. -/
theorem batch_normalize_16_spec
    (points : Array ProjectiveRep 16#usize) :
    group.batch_normalize (rawProjectiveArray points) ⦃ out =>
      ∀ (j : Nat) (_hj : j < 16),
        ∃ hout : AffineWellFormed out.val[j]!,
          AffineRep.toMathlib (⟨out.val[j]!, hout⟩ : AffineRep) =
            ProjectiveRep.toAffine points.val[j]! ⦄ := by
  obtain ⟨out, hrun, hout⟩ := batch_normalize_16_exact points
  rw [hrun]
  exact hout

#print axioms batch_normalize_16_exact
#print axioms batch_normalize_16_spec

end

end Secp256r1.ScalarBatchNormalizeSpec
