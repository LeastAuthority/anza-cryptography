import Secp256r1.P256Curve
import Secp256r1.OperationalSpec
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

/-!
# Canonical Rust point representations

This file makes the representation boundary between the translated Rust point
structures and Mathlib explicit.  An affine infinity encoding is required to
be the unique Rust sentinel `(0, 0, true)`.  A non-infinity encoding contains
canonical field representatives satisfying the P-256 equation.

Rust's projective identity `(0, 1, 0)` is deliberately *not* treated as a
Jacobian point representative: it does not satisfy the homogeneous equation.
Projective semantics therefore branches on `z = 0`, mapping the sentinel to
Mathlib zero and normalizing only the `z != 0` branch.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveRepresentations

open FieldQuotient CanonicalField P256Curve

noncomputable section

/-! ## Canonical affine encodings -/

/-- The representation invariant for an Aeneas-translated Rust affine point.

The infinity branch is restricted to the exact sentinel used by Rust.  This
restriction is what makes the representation, rather than merely its semantic
quotient, equivalent to Mathlib's affine point type. -/
def AffineWellFormed (raw : group.AffinePoint) : Prop :=
  ∃ (hx : IsCanonical raw.x) (hy : IsCanonical raw.y),
    (raw.infinity = true ∧ raw.x = zeroRaw ∧ raw.y = zeroRaw) ∨
    (raw.infinity = false ∧
      W.toAffine.Equation (⟨raw.x, hx⟩ : Rep) (⟨raw.y, hy⟩ : Rep))

/-- Canonical Rust affine encodings. -/
abbrev AffineRep := {raw : group.AffinePoint // AffineWellFormed raw}

namespace AffineRep

theorem x_canonical (p : AffineRep) : IsCanonical p.1.x :=
  p.2.choose

theorem y_canonical (p : AffineRep) : IsCanonical p.1.y :=
  p.2.choose_spec.choose

/-- The canonical field value carried by the Rust `x` field. -/
def x (p : AffineRep) : Rep :=
  ⟨p.1.x, x_canonical p⟩

/-- The canonical field value carried by the Rust `y` field. -/
def y (p : AffineRep) : Rep :=
  ⟨p.1.y, y_canonical p⟩

theorem shape (p : AffineRep) :
    (p.1.infinity = true ∧ p.1.x = zeroRaw ∧ p.1.y = zeroRaw) ∨
    (p.1.infinity = false ∧ W.toAffine.Equation p.x p.y) := by
  rcases p.2 with ⟨hx, hy, h⟩
  simpa only [x, y, x_canonical, y_canonical] using h

theorem eq_identity_of_infinity (p : AffineRep)
    (h : p.1.infinity = true) :
    p.1 = rustAffineIdentity := by
  rcases p.shape with hid | hfinite
  · rcases hid with ⟨_, hx, hy⟩
    cases p with
    | mk raw hraw =>
      cases raw with
      | mk x y infinity =>
        simp only at h hx hy ⊢
        subst x
        subst y
        subst infinity
        rfl
  · exact (Bool.false_ne_true (hfinite.1.symm.trans h)).elim

theorem equation_of_not_infinity (p : AffineRep)
    (h : p.1.infinity ≠ true) : W.toAffine.Equation p.x p.y := by
  rcases p.shape with hid | hfinite
  · exact (h hid.1).elim
  · exact hfinite.2

/-- Interpret a well-formed Rust affine encoding as a Mathlib point. -/
def toMathlib (p : AffineRep) : W.toAffine.Point :=
  if h : p.1.infinity = true then
    0
  else
    WeierstrassCurve.Affine.Point.mk (equation_of_not_infinity p h)

theorem toMathlib_of_infinity (p : AffineRep)
    (h : p.1.infinity = true) : p.toMathlib = 0 := by
  simp [toMathlib, h]

theorem toMathlib_of_finite (p : AffineRep)
    (h : p.1.infinity = false) :
    p.toMathlib = WeierstrassCurve.Affine.Point.mk
      (equation_of_not_infinity p (by simp [h])) := by
  simp [toMathlib, h]

theorem zeroRaw_canonical : IsCanonical zeroRaw := by
  rw [← generated_zero, IsCanonical, FieldQuotient.rawNat_ZERO]
  norm_num [P]

/-- The exact translated affine identity, equipped with its invariant. -/
def identity : AffineRep :=
  ⟨rustAffineIdentity,
    ⟨zeroRaw_canonical, zeroRaw_canonical, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

/-- The exact translated affine generator, equipped with its invariant. -/
def generatorRep : AffineRep :=
  ⟨rustAffineGenerator,
    ⟨generatorXRaw_canonical, generatorYRaw_canonical, Or.inr ⟨rfl, by
      change W.toAffine.Equation generatorXFromRust generatorYFromRust
      rw [generatorXFromRust_eq, generatorYFromRust_eq]
      exact generator_equation⟩⟩⟩

/-- Re-encode a Mathlib affine point in the unique canonical Rust form. -/
def ofMathlib : W.toAffine.Point → AffineRep
  | .zero => identity
  | .some x y h =>
      ⟨{ x := x.1, y := y.1, infinity := false },
        ⟨x.2, y.2, Or.inr ⟨rfl,
          WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h⟩⟩⟩

theorem ofMathlib_zero : ofMathlib (0 : W.toAffine.Point) = identity :=
  rfl

theorem toMathlib_identity : identity.toMathlib = 0 := by
  rfl

theorem toMathlib_generatorRep : generatorRep.toMathlib = P256Curve.generator := by
  have hrepr := rustAffineGenerator_represents
  simp only [RepresentsAffine, rustAffineGenerator, Bool.false_eq_true, if_false] at hrepr
  obtain ⟨hx, hy, heq, hp⟩ := hrepr
  simp only [toMathlib, generatorRep, rustAffineGenerator,
    Bool.false_eq_true]
  exact hp.symm

theorem verification_identity_exact :
    group.verification_affine_identity = ok identity.1 :=
  verification_affine_identity_result

theorem verification_generator_exact :
    group.verification_affine_generator = ok generatorRep.1 :=
  verification_affine_generator_result

theorem generator_x_decodes : decodeRep generatorRep.x = (GxNat : F) :=
  decode_generatorXFromRust

theorem generator_y_decodes : decodeRep generatorRep.y = (GyNat : F) :=
  decode_generatorYFromRust

theorem ofMathlib_toMathlib (p : AffineRep) :
    ofMathlib p.toMathlib = p := by
  apply Subtype.ext
  by_cases h : p.1.infinity = true
  · rw [toMathlib_of_infinity p h, ofMathlib_zero]
    exact (eq_identity_of_infinity p h).symm
  · have hf : p.1.infinity = false := Bool.eq_false_of_not_eq_true h
    rw [toMathlib, dif_neg h]
    change
      ({ x := p.x.1, y := p.y.1, infinity := false } : group.AffinePoint) = p.1
    cases p with
    | mk raw hraw =>
      cases raw with
      | mk x y infinity =>
        simp only [AffineRep.x, AffineRep.y] at hf ⊢
        subst infinity
        rfl

theorem toMathlib_ofMathlib (p : W.toAffine.Point) :
    (ofMathlib p).toMathlib = p := by
  cases p with
  | zero => rfl
  | some x y h =>
      rfl

/-- The exact canonical Rust affine representation is equivalent to Mathlib's
P-256 affine point type. -/
def equivMathlib : AffineRep ≃ W.toAffine.Point where
  toFun := toMathlib
  invFun := ofMathlib
  left_inv := ofMathlib_toMathlib
  right_inv := toMathlib_ofMathlib

end AffineRep

/-! ## Rust Jacobian encodings and their semantic quotient -/

/-- The translated raw representation of field one. -/
def oneRaw : RawFieldElement := field.FieldElement.ONE

theorem oneRaw_canonical : IsCanonical oneRaw := by
  rw [IsCanonical, oneRaw, FieldQuotient.rawNat_ONE]
  norm_num [RNat, P]

/-- Raw zero and one, packaged in the canonical field carrier. -/
def zeroFieldRep : Rep := ⟨zeroRaw, AffineRep.zeroRaw_canonical⟩
def oneFieldRep : Rep := ⟨oneRaw, oneRaw_canonical⟩

theorem zeroFieldRep_eq_zero : zeroFieldRep = 0 := by
  apply decodeRep_injective
  change decodeRaw zeroRaw = decodeRep 0
  rw [← generated_zero, FieldQuotient.decodeRaw_ZERO, decodeRep_zero]

theorem oneFieldRep_eq_one : oneFieldRep = 1 := by
  apply decodeRep_injective
  change decodeRaw oneRaw = decodeRep 1
  rw [oneRaw, FieldQuotient.decodeRaw_ONE, decodeRep_one]

/-- The exact Rust projective identity sentinel.  It is not a point on the
homogeneous curve; its `z = 0` tag is interpreted separately. -/
def rustProjectiveIdentity : group.ProjectivePoint :=
  { x := zeroRaw, y := oneRaw, z := zeroRaw }

/-- The exact translated projective generator. -/
def rustProjectiveGenerator : group.ProjectivePoint :=
  { x := generatorXRaw, y := generatorYRaw, z := oneRaw }

theorem generated_projective_identity :
    group.ProjectivePoint.IDENTITY = rustProjectiveIdentity := by
  unfold group.ProjectivePoint.IDENTITY rustProjectiveIdentity oneRaw
  rw [generated_zero]

theorem verification_projective_identity_result :
    group.verification_projective_identity = ok rustProjectiveIdentity := by
  unfold group.verification_projective_identity
  rw [generated_projective_identity]

theorem verification_projective_generator_result :
    group.verification_projective_generator = ok rustProjectiveGenerator := by
  unfold group.verification_projective_generator group.ProjectivePoint.GENERATOR
  rw [generated_generatorX, generated_generatorY]
  rfl

/-- The invariant for a canonical Rust projective encoding.

There are two disjoint cases: the exact `(0, 1, 0)` identity sentinel, or a
nonzero-`z` triple satisfying the Jacobian P-256 equation. -/
def ProjectiveWellFormed (raw : group.ProjectivePoint) : Prop :=
  ∃ (hx : IsCanonical raw.x) (hy : IsCanonical raw.y)
      (hz : IsCanonical raw.z),
    (raw.z = zeroRaw ∧ raw.x = zeroRaw ∧ raw.y = oneRaw) ∨
    (raw.z ≠ zeroRaw ∧ W.toJacobian.Equation
      ![(⟨raw.x, hx⟩ : Rep), (⟨raw.y, hy⟩ : Rep), (⟨raw.z, hz⟩ : Rep)])

/-- Canonical, valid Rust projective encodings. -/
abbrev ProjectiveRep := {raw : group.ProjectivePoint // ProjectiveWellFormed raw}

namespace ProjectiveRep

theorem x_canonical (p : ProjectiveRep) : IsCanonical p.1.x :=
  p.2.choose

theorem y_canonical (p : ProjectiveRep) : IsCanonical p.1.y :=
  p.2.choose_spec.choose

theorem z_canonical (p : ProjectiveRep) : IsCanonical p.1.z :=
  p.2.choose_spec.choose_spec.choose

def x (p : ProjectiveRep) : Rep := ⟨p.1.x, x_canonical p⟩
def y (p : ProjectiveRep) : Rep := ⟨p.1.y, y_canonical p⟩
def z (p : ProjectiveRep) : Rep := ⟨p.1.z, z_canonical p⟩

/-- The weighted Jacobian coordinate vector of a Rust triple. -/
def coords (p : ProjectiveRep) : Fin 3 → Rep := ![p.x, p.y, p.z]

theorem shape (p : ProjectiveRep) :
    (p.1.z = zeroRaw ∧ p.1.x = zeroRaw ∧ p.1.y = oneRaw) ∨
    (p.1.z ≠ zeroRaw ∧ W.toJacobian.Equation p.coords) := by
  rcases p.2 with ⟨hx, hy, hz, h⟩
  simpa only [coords, x, y, z, x_canonical, y_canonical, z_canonical] using h

theorem eq_identity_of_z_eq_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z = zeroRaw) : p.1 = rustProjectiveIdentity := by
  rcases p.shape with hid | hfinite
  · rcases hid with ⟨_, hx, hy⟩
    cases p with
    | mk raw hraw =>
      cases raw with
      | mk x y z =>
        simp only at hz hx hy ⊢
        subst x
        subst y
        subst z
        rfl
  · exact (hfinite.1 hz).elim

theorem z_ne_zero_of_ne_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z ≠ zeroRaw) : p.z ≠ 0 := by
  intro h
  apply hz
  have hrep : p.z = zeroFieldRep := h.trans zeroFieldRep_eq_zero.symm
  exact congrArg Subtype.val hrep

theorem jacobianEquation_of_ne_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z ≠ zeroRaw) : W.toJacobian.Equation p.coords := by
  rcases p.shape with hid | hfinite
  · exact (hz hid.1).elim
  · exact hfinite.2

/-- Affine `x` obtained from a non-identity Jacobian encoding. -/
def normalizedX (p : ProjectiveRep) : Rep := p.x / p.z ^ 2

/-- Affine `y` obtained from a non-identity Jacobian encoding. -/
def normalizedY (p : ProjectiveRep) : Rep := p.y / p.z ^ 3

theorem affineEquation_of_ne_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z ≠ zeroRaw) :
    W.toAffine.Equation p.normalizedX p.normalizedY := by
  have hz' : p.z ≠ 0 := z_ne_zero_of_ne_zeroRaw p hz
  have h := WeierstrassCurve.Jacobian.equation_of_Z_ne_zero
    (W := W.toJacobian) (P := p.coords) hz'
  exact h.mp (jacobianEquation_of_ne_zeroRaw p hz)

/-- Semantic interpretation of Rust Jacobian triples.

The `z = 0` branch maps the Rust-only `(0,1,0)` sentinel directly to Mathlib
zero.  Only nonzero-`z` triples are normalized and passed to `Point.mk`. -/
def toAffine (p : ProjectiveRep) : W.toAffine.Point := by
  classical
  exact if hz : p.1.z = zeroRaw then
    0
  else
    WeierstrassCurve.Affine.Point.mk (affineEquation_of_ne_zeroRaw p hz)

/-- The same semantics, embedded into Mathlib's Jacobian point type. -/
def toJacobian (p : ProjectiveRep) : W.toJacobian.Point :=
  WeierstrassCurve.Jacobian.Point.fromAffine p.toAffine

theorem toAffine_of_z_eq_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z = zeroRaw) : p.toAffine = 0 := by
  simp [toAffine, hz]

theorem toAffine_of_z_ne_zeroRaw (p : ProjectiveRep)
    (hz : p.1.z ≠ zeroRaw) :
    p.toAffine = WeierstrassCurve.Affine.Point.mk
      (affineEquation_of_ne_zeroRaw p hz) := by
  simp [toAffine, hz]

/-- The exact sentinel is a well-formed Rust projective encoding. -/
def identity : ProjectiveRep :=
  ⟨rustProjectiveIdentity,
    ⟨AffineRep.zeroRaw_canonical, oneRaw_canonical,
      AffineRep.zeroRaw_canonical, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

theorem oneRaw_ne_zeroRaw : oneRaw ≠ zeroRaw := by
  intro h
  have hrep : oneFieldRep = zeroFieldRep := Subtype.ext h
  rw [oneFieldRep_eq_one, zeroFieldRep_eq_zero] at hrep
  exact one_ne_zero hrep

/-- The exact translated generator is a well-formed Rust projective encoding. -/
def generatorRep : ProjectiveRep :=
  ⟨rustProjectiveGenerator,
    ⟨generatorXRaw_canonical, generatorYRaw_canonical, oneRaw_canonical,
      Or.inr ⟨oneRaw_ne_zeroRaw, by
        change W.toJacobian.Equation
          ![generatorXFromRust, generatorYFromRust, oneFieldRep]
        rw [oneFieldRep_eq_one,
          WeierstrassCurve.Jacobian.equation_some,
          generatorXFromRust_eq, generatorYFromRust_eq]
        exact generator_equation⟩⟩⟩

theorem toAffine_identity : identity.toAffine = 0 := by
  apply toAffine_of_z_eq_zeroRaw
  rfl

theorem toJacobian_identity : identity.toJacobian = 0 := by
  rw [toJacobian, toAffine_identity]
  rfl

theorem verification_identity_exact :
    group.verification_projective_identity = ok identity.1 :=
  verification_projective_identity_result

theorem verification_generator_exact :
    group.verification_projective_generator = ok generatorRep.1 :=
  verification_projective_generator_result

theorem generator_x_decodes : decodeRep generatorRep.x = (GxNat : F) :=
  decode_generatorXFromRust

theorem generator_y_decodes : decodeRep generatorRep.y = (GyNat : F) :=
  decode_generatorYFromRust

theorem generator_z_eq_one : generatorRep.z = 1 :=
  oneFieldRep_eq_one

theorem toAffine_generatorRep : generatorRep.toAffine = P256Curve.generator := by
  rw [toAffine_of_z_ne_zeroRaw _ oneRaw_ne_zeroRaw]
  have hx : generatorRep.normalizedX = gx := by
    change generatorXFromRust / oneFieldRep ^ 2 = gx
    rw [oneFieldRep_eq_one, generatorXFromRust_eq]
    simp
  have hy : generatorRep.normalizedY = gy := by
    change generatorYFromRust / oneFieldRep ^ 3 = gy
    rw [oneFieldRep_eq_one, generatorYFromRust_eq]
    simp
  unfold P256Curve.generator
  congr 1

/-- Re-encode a Mathlib affine point using the Rust sentinel at infinity and
the canonical `z = 1` Jacobian representative otherwise. -/
def ofAffine : W.toAffine.Point → ProjectiveRep
  | .zero => identity
  | .some x y h =>
      ⟨{ x := x.1, y := y.1, z := oneRaw },
        ⟨x.2, y.2, oneRaw_canonical, Or.inr ⟨oneRaw_ne_zeroRaw, by
          change W.toJacobian.Equation ![x, y, oneFieldRep]
          rw [oneFieldRep_eq_one, WeierstrassCurve.Jacobian.equation_some]
          exact WeierstrassCurve.Affine.equation_iff_nonsingular.mpr h⟩⟩⟩

theorem toAffine_ofAffine (P : W.toAffine.Point) :
    (ofAffine P).toAffine = P := by
  cases P with
  | zero => exact toAffine_identity
  | some x y h =>
      have hz : (ofAffine (.some x y h)).1.z ≠ zeroRaw := oneRaw_ne_zeroRaw
      rw [toAffine_of_z_ne_zeroRaw _ hz]
      have hx : (ofAffine (.some x y h)).normalizedX = x := by
        change x / oneFieldRep ^ 2 = x
        rw [oneFieldRep_eq_one]
        simp
      have hy : (ofAffine (.some x y h)).normalizedY = y := by
        change y / oneFieldRep ^ 3 = y
        rw [oneFieldRep_eq_one]
        simp
      congr 1

/-- Rust projective encodings are semantically equivalent precisely when they
denote the same Mathlib affine point. -/
def semanticSetoid : Setoid ProjectiveRep := Setoid.ker toAffine

/-- Projective Rust encodings modulo Jacobian/identity semantics. -/
abbrev SemanticQuotient := _root_.Quotient semanticSetoid

/-- Interpret a semantic quotient as a Mathlib affine point. -/
def quotientToAffine : SemanticQuotient → W.toAffine.Point :=
  Quotient.lift toAffine (fun _ _ h => h)

/-- Insert a Mathlib affine point into the semantic quotient. -/
def quotientOfAffine (P : W.toAffine.Point) : SemanticQuotient :=
  Quotient.mk semanticSetoid (ofAffine P)

theorem quotientToAffine_ofAffine (P : W.toAffine.Point) :
    quotientToAffine (quotientOfAffine P) = P :=
  toAffine_ofAffine P

theorem quotientOfAffine_toAffine (q : SemanticQuotient) :
    quotientOfAffine (quotientToAffine q) = q := by
  refine Quotient.inductionOn q ?_
  intro p
  apply Quotient.sound
  exact toAffine_ofAffine p.toAffine

/-- Quotienting canonical Rust Jacobian encodings by their semantics gives
exactly Mathlib's affine P-256 point type. -/
def quotientEquivAffine : SemanticQuotient ≃ W.toAffine.Point where
  toFun := quotientToAffine
  invFun := quotientOfAffine
  left_inv := quotientOfAffine_toAffine
  right_inv := quotientToAffine_ofAffine

/-- The same quotient is equivalent to Mathlib's Jacobian P-256 point type. -/
def quotientEquivJacobian : SemanticQuotient ≃ W.toJacobian.Point := by
  classical
  exact quotientEquivAffine.trans
    (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W.toJacobian).symm.toEquiv

/-- The Mathlib group law transported to the semantic quotient.  This is kept
as a named helper rather than an instance: the operational module installs an
`AddCommGroup` whose `Add` field is induced by translated Rust addition. -/
@[reducible] noncomputable def transportedAddCommGroup : AddCommGroup SemanticQuotient :=
  quotientEquivJacobian.addCommGroup

/-- The Rust identity sentinel is not itself a Mathlib Jacobian curve point.
This theorem prevents accidentally eliding the sentinel branch. -/
theorem identity_coords_not_jacobianEquation :
    ¬W.toJacobian.Equation ![zeroFieldRep, oneFieldRep, zeroFieldRep] := by
  intro h
  have hz : (![zeroFieldRep, oneFieldRep, zeroFieldRep] : Fin 3 → Rep) 2 = 0 := by
    simp [zeroFieldRep_eq_zero]
  have hxy := (WeierstrassCurve.Jacobian.equation_of_Z_eq_zero
    (W' := W.toJacobian) hz).mp h
  simp [zeroFieldRep_eq_zero, oneFieldRep_eq_one] at hxy

end ProjectiveRep

/-! ## Axiom audit -/

#print axioms AffineRep.equivMathlib
#print axioms AffineRep.verification_identity_exact
#print axioms AffineRep.verification_generator_exact
#print axioms ProjectiveRep.quotientEquivAffine
#print axioms ProjectiveRep.quotientEquivJacobian
#print axioms ProjectiveRep.transportedAddCommGroup
#print axioms ProjectiveRep.identity_coords_not_jacobianEquation

end


end Secp256r1.CurveRepresentations
