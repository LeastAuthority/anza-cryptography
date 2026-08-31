import Secp256r1.CurveRepresentations

/-!
# Rust-induced addition on the projective semantic quotient

This module separates the operational obligation about the translated Rust
routine from the generic quotient construction.  In particular, the source
addition below is obtained by running
`group.verification_add` on representatives.  It is not transported from the
Mathlib group law.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.CurveOperationalQuotient

open P256Curve CurveRepresentations
open CurveRepresentations.ProjectiveRep

noncomputable section

-- Mathlib's affine point group law asks for a decision procedure on the
-- coefficient carrier.  This is used only to state/prove the semantic
-- specification; the quotient operation below still executes translated
-- Rust addition on representatives.
local instance : DecidableEq CanonicalField.Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev RQuotient := CurveRepresentations.ProjectiveRep.SemanticQuotient
abbrev MPoint := W.toAffine.Point
abbrev JPoint := W.toJacobian.Point

/-- Execute translated Rust addition and extract its raw output.  The identity
fallback makes this definition total; `GeneratedAddSpec.run` proves both
failure branches unreachable on well-formed representatives. -/
def generatedAddRaw (p q : RPoint) : group.ProjectivePoint :=
  match group.verification_add p.1 q.1 with
  | .ok out => out
  | .fail _ => ProjectiveRep.identity.1
  | .div => ProjectiveRep.identity.1

/-- The operational theorem needed to lift translated Rust addition.

It records termination, preservation of the canonical/projective invariant,
and equality with Mathlib addition after applying the explicit sentinel-aware
semantics.  Crucially, all three fields refer to the fixed evaluator-based
definition `generatedAddRaw`, not an existentially chosen implementation. -/
structure GeneratedAddSpec : Prop where
  run : ∀ p q : RPoint,
    group.verification_add p.1 q.1 = ok (generatedAddRaw p q)
  wellFormed : ∀ p q : RPoint,
    CurveRepresentations.ProjectiveWellFormed (generatedAddRaw p q)
  semantics : ∀ p q : RPoint,
    (show RPoint from ⟨generatedAddRaw p q, wellFormed p q⟩).toAffine =
      p.toAffine + q.toAffine

namespace GeneratedAddSpec

/-- The representative returned by the translated Rust addition routine. -/
def repAdd (h : GeneratedAddSpec) (p q : RPoint) : RPoint :=
  ⟨generatedAddRaw p q, h.wellFormed p q⟩

theorem repAdd_raw (h : GeneratedAddSpec) (p q : RPoint) :
    (h.repAdd p q).1 = generatedAddRaw p q :=
  rfl

theorem repAdd_run (h : GeneratedAddSpec) (p q : RPoint) :
    group.verification_add p.1 q.1 = ok (h.repAdd p q).1 :=
  h.run p q

theorem repAdd_semantics (h : GeneratedAddSpec) (p q : RPoint) :
    (h.repAdd p q).toAffine = p.toAffine + q.toAffine :=
  h.semantics p q

/-- Addition on semantic quotient classes obtained by executing translated
Rust addition on representatives. -/
def quotientAdd (h : GeneratedAddSpec) (a b : RQuotient) : RQuotient :=
  Quotient.liftOn₂ a b
    (fun p q => Quotient.mk semanticSetoid (h.repAdd p q))
    (by
      intro p q p' q' hp hq
      apply Quotient.sound
      show (h.repAdd p q).toAffine = (h.repAdd p' q').toAffine
      rw [h.repAdd_semantics, h.repAdd_semantics, hp, hq])

theorem quotientAdd_mk (h : GeneratedAddSpec) (p q : RPoint) :
    h.quotientAdd (Quotient.mk semanticSetoid p)
      (Quotient.mk semanticSetoid q) =
        Quotient.mk semanticSetoid (h.repAdd p q) :=
  rfl

theorem quotientToAffine_add (h : GeneratedAddSpec) (a b : RQuotient) :
    quotientToAffine (h.quotientAdd a b) =
      quotientToAffine a + quotientToAffine b := by
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  exact h.repAdd_semantics p q

/-- The `Add` structure whose operation is definitionally the lifted generated
Rust routine. -/
@[reducible] def add (h : GeneratedAddSpec) : Add RQuotient :=
  ⟨h.quotientAdd⟩

/-- The remaining elementary operations are transported only after fixing
Rust-induced addition.  This helper constructs the group laws by injectivity
of the semantic map; its `Add.add` field is `h.quotientAdd`. -/
@[reducible] def addCommGroup (h : GeneratedAddSpec) : AddCommGroup RQuotient := by
  letI : Add RQuotient := h.add
  letI : Zero RQuotient := ⟨quotientOfAffine 0⟩
  letI : Neg RQuotient :=
    ⟨fun a => quotientOfAffine (-quotientToAffine a)⟩
  letI : Sub RQuotient :=
    ⟨fun a b => quotientOfAffine (quotientToAffine a - quotientToAffine b)⟩
  letI : SMul ℕ RQuotient :=
    ⟨fun n a => quotientOfAffine (n • quotientToAffine a)⟩
  letI : SMul ℤ RQuotient :=
    ⟨fun n a => quotientOfAffine (n • quotientToAffine a)⟩
  apply Function.Injective.addCommGroup quotientToAffine
    quotientEquivAffine.injective
  · exact quotientToAffine_ofAffine 0
  · exact h.quotientToAffine_add
  · intro a
    exact quotientToAffine_ofAffine (-quotientToAffine a)
  · intro a b
    exact quotientToAffine_ofAffine (quotientToAffine a - quotientToAffine b)
  · intro a n
    exact quotientToAffine_ofAffine (n • quotientToAffine a)
  · intro a n
    exact quotientToAffine_ofAffine (n • quotientToAffine a)

/-- Installing the full group structure does not replace the operation proved
correct above: its addition is definitionally the quotient lift of the result
returned by translated Rust addition. -/
theorem addCommGroup_add_eq (h : GeneratedAddSpec) (a b : RQuotient) :
    letI := h.addCommGroup
    a + b = h.quotientAdd a b :=
  rfl

/-- In particular, addition of two representative classes is the class of
the representative produced by `group.verification_add`. -/
theorem addCommGroup_add_mk (h : GeneratedAddSpec) (p q : RPoint) :
    letI := h.addCommGroup
    (Quotient.mk semanticSetoid p : RQuotient) +
        Quotient.mk semanticSetoid q =
      Quotient.mk semanticSetoid (h.repAdd p q) :=
  rfl

/-- With the Rust-induced `Add` installed, semantic interpretation is an
additive equivalence to Mathlib affine points. -/
def addEquivAffine (h : GeneratedAddSpec) :
    letI := h.addCommGroup
    RQuotient ≃+ MPoint := by
  letI := h.addCommGroup
  exact
    { quotientEquivAffine with
      map_add' := h.quotientToAffine_add }

/-- The corresponding additive equivalence to Mathlib's Jacobian point type. -/
def addEquivJacobian (h : GeneratedAddSpec) :
    letI := h.addCommGroup
    RQuotient ≃+ JPoint := by
  letI := h.addCommGroup
  exact (h.addEquivAffine).trans
    (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W.toJacobian).symm

end GeneratedAddSpec

end


end Secp256r1.CurveOperationalQuotient
