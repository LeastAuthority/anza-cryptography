import Secp256r1.MulSpec
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

/-!
# The concrete P-256 Weierstrass curve

This module constructs the standard P-256 curve over the canonical Rust field
representatives, proves nonsingularity and the generator equation, and connects
the concrete Aeneas-generated Montgomery constants and constructors to the
Mathlib curve and point.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.P256Curve

open FieldQuotient CanonicalField

noncomputable def decodeRingEquiv : Rep ≃+* F where
  toEquiv := equivZMod
  map_add' := decodeRep_add
  map_mul' := decodeRep_mul

theorem decodeRingEquiv_apply (x : Rep) :
    decodeRingEquiv x = decodeRep x := rfl

@[simp] theorem decodeRingEquiv_encodeRep (x : F) :
    decodeRingEquiv (encodeRep x) = x := decodeRep_encodeRep x

abbrev BNat : ℕ :=
  41058363725152142129326129780047268409114441015993725554835256314039467401291

abbrev GxNat : ℕ :=
  48439561293906451759052585252797914202762949526041747995844080717082404635286

abbrev GyNat : ℕ :=
  36134250956749795798585127919587881956611106672985015071877198253568414405109

noncomputable def W : WeierstrassCurve Rep where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3
  a₆ := encodeRep (BNat : F)

/-- The same concrete curve directly over Mathlib's prime field. -/
def standardWF : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3
  a₆ := (BNat : F)

/-- Mapping every canonical Montgomery representative through its field
equivalence gives the standard coefficient tuple exactly. -/
theorem W_map_decodeRingEquiv :
    W.map decodeRingEquiv.toRingHom = standardWF := by
  ext <;> simp [W, standardWF]
  exact map_ofNat decodeRingEquiv 3

theorem decode_W_delta :
    decodeRep W.Δ =
      (-16 * (4 * (-3 : F)^3 + 27 * (BNat : F)^2)) := by
  change decodeRingEquiv W.Δ = _
  have h2 : decodeRingEquiv (2 : Rep) = (2 : F) := map_ofNat decodeRingEquiv 2
  have h3 : decodeRingEquiv (3 : Rep) = (3 : F) := map_ofNat decodeRingEquiv 3
  have h4 : decodeRingEquiv (4 : Rep) = (4 : F) := map_ofNat decodeRingEquiv 4
  have h8 : decodeRingEquiv (8 : Rep) = (8 : F) := map_ofNat decodeRingEquiv 8
  have h16 : decodeRingEquiv (16 : Rep) = (16 : F) := map_ofNat decodeRingEquiv 16
  have h27 : decodeRingEquiv (27 : Rep) = (27 : F) := map_ofNat decodeRingEquiv 27
  simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    h2, h3, h4, h8, h27]
  ring_nf
  change
    ((-728260948131936173017585746568841898806753690931896248358826565441869946166669478362174227066145690012638934462888317213424941618469983205117471205897604464 : ℤ) : F) =
      ((-23458729633260105198173127524892125527122417725473985901879591554156648069724240 : ℤ) : F)
  apply (ZMod.intCast_eq_intCast_iff' _ _ P).2
  norm_num [P]

theorem W_delta_decode_value :
    decodeRep W.Δ =
      (47064476442213300654454205837611899485069387829947879813735601543372794627813 : F) := by
  rw [decode_W_delta]
  ring_nf
  change
    ((-728260948131936173017585746568841898806753690931896248358826565441869946166669478362174227066145690012638934462888317213424941618469983205117471205897604464 : ℤ) : F) =
      ((47064476442213300654454205837611899485069387829947879813735601543372794627813 : ℤ) : F)
  apply (ZMod.intCast_eq_intCast_iff' _ _ P).2
  norm_num [P]

theorem W_delta_ne_zero : W.Δ ≠ 0 := by
  intro h
  have hd := congrArg decodeRep h
  rw [W_delta_decode_value, decodeRep_zero] at hd
  have hlt :
      47064476442213300654454205837611899485069387829947879813735601543372794627813 < P := by
    norm_num [P]
  have hv := congrArg ZMod.val hd
  rw [ZMod.val_ofNat_of_lt hlt] at hv
  norm_num at hv

noncomputable instance W_isElliptic : W.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr W_delta_ne_zero⟩

noncomputable instance standardWF_isElliptic : standardWF.IsElliptic := by
  rw [← W_map_decodeRingEquiv]
  infer_instance

theorem mathlib_affine_point_addCommGroup :
    Nonempty (AddCommGroup W.toAffine.Point) := by
  classical
  exact ⟨inferInstance⟩

theorem mathlib_jacobian_point_addCommGroup :
    Nonempty (AddCommGroup W.toJacobian.Point) :=
  ⟨inferInstance⟩

noncomputable def gx : Rep := encodeRep (GxNat : F)
noncomputable def gy : Rep := encodeRep (GyNat : F)

theorem generator_equation : W.toAffine.Equation gx gy := by
  rw [WeierstrassCurve.Affine.equation_iff]
  apply decodeRingEquiv.injective
  simp [W, gx, gy]
  have hz :
      (((GyNat : ℤ) : F)^2) =
        (((GxNat : ℤ) : F)^3 - 3 * ((GxNat : ℤ) : F) + ((BNat : ℤ) : F)) := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_ofNat, ← Int.cast_mul,
      ← Int.cast_sub, ← Int.cast_add]
    apply (ZMod.intCast_eq_intCast_iff' _ _ P).2
    norm_num [GxNat, GyNat, BNat, P]
  simpa [sub_eq_add_neg] using hz

noncomputable def generator : W.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk generator_equation

def curveBRaw : RawFieldElement :=
  { limbs := Array.make 4#usize [
      15608596021259845087#u64,
      12461466548982526096#u64,
      16546823903870267094#u64,
      15866188208926050356#u64 ] }

def generatorXRaw : RawFieldElement :=
  { limbs := Array.make 4#usize [
      8784043285714375740#u64,
      8483257759279461889#u64,
      8789745728267363600#u64,
      1770019616739251654#u64 ] }

def generatorYRaw : RawFieldElement :=
  { limbs := Array.make 4#usize [
      15992936863339206154#u64,
      10037038012062884956#u64,
      15197544864945402661#u64,
      9615747158586711429#u64 ] }

theorem rawNat_curveBRaw : rawNat curveBRaw =
    99593677540221402957765480916910020772520766868399186769503856397241456836063 := by
  rw [Secp256r1.MulRefinement.rawNat_eq_limbs4]
  norm_num [curveBRaw, Secp256r1.MulRefinement.limbs4Nat,
    Secp256r1.MulRefinement.B, Array.make]

theorem rawNat_generatorXRaw : rawNat generatorXRaw =
    11110593207902424140321080247206512405358633331993495164878354046817554469948 := by
  rw [Secp256r1.MulRefinement.rawNat_eq_limbs4]
  norm_num [generatorXRaw, Secp256r1.MulRefinement.limbs4Nat,
    Secp256r1.MulRefinement.B, Array.make]

theorem rawNat_generatorYRaw : rawNat generatorYRaw =
    60359023176204190920225817201443260813112970217682417638161152432929735267850 := by
  rw [Secp256r1.MulRefinement.rawNat_eq_limbs4]
  norm_num [generatorYRaw, Secp256r1.MulRefinement.limbs4Nat,
    Secp256r1.MulRefinement.B, Array.make]

theorem curveBRaw_canonical : IsCanonical curveBRaw := by
  rw [IsCanonical, rawNat_curveBRaw]
  norm_num [P]

theorem generatorXRaw_canonical : IsCanonical generatorXRaw := by
  rw [IsCanonical, rawNat_generatorXRaw]
  norm_num [P]

theorem generatorYRaw_canonical : IsCanonical generatorYRaw := by
  rw [IsCanonical, rawNat_generatorYRaw]
  norm_num [P]

noncomputable def curveBFromRust : Rep := ⟨curveBRaw, curveBRaw_canonical⟩
noncomputable def generatorXFromRust : Rep := ⟨generatorXRaw, generatorXRaw_canonical⟩
noncomputable def generatorYFromRust : Rep := ⟨generatorYRaw, generatorYRaw_canonical⟩

theorem decode_curveBFromRust : decodeRep curveBFromRust = (BNat : F) := by
  simp only [curveBFromRust, decodeRep, decodeRaw, rawNat_curveBRaw]
  have hcast :
      ((99593677540221402957765480916910020772520766868399186769503856397241456836063 : ℕ) : F) =
        (BNat : F) * R := by
    change (_ : ZMod P) =
      (BNat : ZMod P) * (RNat : ZMod P)
    rw [← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ P).2
    norm_num [BNat, RNat, P]
  rw [hcast, mul_assoc, mul_inv_cancel₀ R_ne_zero, mul_one]

theorem decode_generatorXFromRust : decodeRep generatorXFromRust = (GxNat : F) := by
  simp only [generatorXFromRust, decodeRep, decodeRaw, rawNat_generatorXRaw]
  have hcast :
      ((11110593207902424140321080247206512405358633331993495164878354046817554469948 : ℕ) : F) =
        (GxNat : F) * R := by
    change (_ : ZMod P) =
      (GxNat : ZMod P) * (RNat : ZMod P)
    rw [← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ P).2
    norm_num [GxNat, RNat, P]
  rw [hcast, mul_assoc, mul_inv_cancel₀ R_ne_zero, mul_one]

theorem decode_generatorYFromRust : decodeRep generatorYFromRust = (GyNat : F) := by
  simp only [generatorYFromRust, decodeRep, decodeRaw, rawNat_generatorYRaw]
  have hcast :
      ((60359023176204190920225817201443260813112970217682417638161152432929735267850 : ℕ) : F) =
        (GyNat : F) * R := by
    change (_ : ZMod P) =
      (GyNat : ZMod P) * (RNat : ZMod P)
    rw [← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ P).2
    norm_num [GyNat, RNat, P]
  rw [hcast, mul_assoc, mul_inv_cancel₀ R_ne_zero, mul_one]

theorem curveBFromRust_eq : curveBFromRust = encodeRep (BNat : F) := by
  apply decodeRep_injective
  simp [decode_curveBFromRust]

theorem generatorXFromRust_eq : generatorXFromRust = gx := by
  apply decodeRep_injective
  simp [gx, decode_generatorXFromRust]

theorem generatorYFromRust_eq : generatorYFromRust = gy := by
  apply decodeRep_injective
  simp [gy, decode_generatorYFromRust]

/-! ## Connection to the Aeneas-generated Rust constants -/

theorem generated_curveB : group.CURVE_B = ok curveBRaw := by
  unfold group.CURVE_B field.FieldElement.from_montgomery_limbs curveBRaw
  rfl

theorem generated_generatorX : group.GENERATOR_X = ok generatorXRaw := by
  unfold group.GENERATOR_X field.FieldElement.from_montgomery_limbs generatorXRaw
  rfl

theorem generated_generatorY : group.GENERATOR_Y = ok generatorYRaw := by
  unfold group.GENERATOR_Y field.FieldElement.from_montgomery_limbs generatorYRaw
  rfl

theorem generated_curveB_decodes :
    group.CURVE_B = ok curveBRaw ∧
      IsCanonical curveBRaw ∧
      decodeRep curveBFromRust = (BNat : F) :=
  ⟨generated_curveB, curveBRaw_canonical, decode_curveBFromRust⟩

theorem generated_generatorX_decodes :
    group.GENERATOR_X = ok generatorXRaw ∧
      IsCanonical generatorXRaw ∧
      decodeRep generatorXFromRust = (GxNat : F) :=
  ⟨generated_generatorX, generatorXRaw_canonical, decode_generatorXFromRust⟩

theorem generated_generatorY_decodes :
    group.GENERATOR_Y = ok generatorYRaw ∧
      IsCanonical generatorYRaw ∧
      decodeRep generatorYFromRust = (GyNat : F) :=
  ⟨generated_generatorY, generatorYRaw_canonical, decode_generatorYFromRust⟩

def zeroRaw : RawFieldElement :=
  { limbs := Array.repeat 4#usize 0#u64 }

def rustAffineIdentity : group.AffinePoint :=
  { x := zeroRaw, y := zeroRaw, infinity := true }

def rustAffineGenerator : group.AffinePoint :=
  { x := generatorXRaw, y := generatorYRaw, infinity := false }

theorem generated_zero : field.FieldElement.ZERO = zeroRaw := by
  unfold field.FieldElement.ZERO zeroRaw
  rfl

theorem verification_affine_identity_result :
    group.verification_affine_identity = ok rustAffineIdentity := by
  unfold group.verification_affine_identity group.AffinePoint.IDENTITY
  rw [generated_zero]
  rfl

theorem verification_affine_generator_result :
    group.verification_affine_generator = ok rustAffineGenerator := by
  unfold group.verification_affine_generator group.AffinePoint.GENERATOR
  rw [generated_generatorX, generated_generatorY]
  rfl

/-- Semantic relation between a translated affine representation and a
Mathlib point.  The Rust infinity flag maps to Mathlib's distinguished point;
otherwise the canonical Rust coordinates must give the represented point. -/
def RepresentsAffine (raw : group.AffinePoint) (point : W.toAffine.Point) : Prop :=
  if raw.infinity then
    point = .zero
  else
    ∃ (hx : IsCanonical raw.x) (hy : IsCanonical raw.y)
      (h : W.toAffine.Equation (⟨raw.x, hx⟩ : Rep) (⟨raw.y, hy⟩ : Rep)),
      point = WeierstrassCurve.Affine.Point.mk h

theorem rustAffineIdentity_represents :
    RepresentsAffine rustAffineIdentity (.zero : W.toAffine.Point) := by
  simp [RepresentsAffine, rustAffineIdentity]

theorem rustAffineGenerator_represents :
    RepresentsAffine rustAffineGenerator generator := by
  simp only [RepresentsAffine, rustAffineGenerator, Bool.false_eq_true, if_false]
  let rx : Rep := ⟨generatorXRaw, generatorXRaw_canonical⟩
  let ry : Rep := ⟨generatorYRaw, generatorYRaw_canonical⟩
  have hrx : rx = gx := generatorXFromRust_eq
  have hry : ry = gy := generatorYFromRust_eq
  have heq : W.toAffine.Equation rx ry := by
    rw [hrx, hry]
    exact generator_equation
  refine ⟨generatorXRaw_canonical, generatorYRaw_canonical, heq, ?_⟩
  apply (WeierstrassCurve.Affine.pointEquiv W.toAffine).injective
  simp only [generator, WeierstrassCurve.Affine.pointEquiv_some]
  congr 2

theorem verification_affine_identity_represents :
    ∃ raw : group.AffinePoint,
      group.verification_affine_identity = ok raw ∧
        RepresentsAffine raw (.zero : W.toAffine.Point) :=
  ⟨rustAffineIdentity, verification_affine_identity_result,
    rustAffineIdentity_represents⟩

theorem verification_affine_generator_represents :
    ∃ raw : group.AffinePoint,
      group.verification_affine_generator = ok raw ∧
        RepresentsAffine raw generator :=
  ⟨rustAffineGenerator, verification_affine_generator_result,
    rustAffineGenerator_represents⟩

#print axioms W_delta_ne_zero
#print axioms W_isElliptic
#print axioms standardWF_isElliptic
#print axioms W_map_decodeRingEquiv
#print axioms mathlib_affine_point_addCommGroup
#print axioms mathlib_jacobian_point_addCommGroup
#print axioms generator_equation
#print axioms curveBFromRust_eq
#print axioms generatorXFromRust_eq
#print axioms generatorYFromRust_eq
#print axioms generated_curveB
#print axioms generated_curveB_decodes
#print axioms generated_generatorX_decodes
#print axioms generated_generatorY_decodes
#print axioms verification_affine_identity_result
#print axioms verification_affine_generator_result
#print axioms rustAffineIdentity_represents
#print axioms rustAffineGenerator_represents
#print axioms verification_affine_identity_represents
#print axioms verification_affine_generator_represents

end Secp256r1.P256Curve
