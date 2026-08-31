import Secp256r1.P256Curve

/-!
# Point-group equivalence under Montgomery decoding

`P256Curve.W` is the P-256 curve over canonical four-limb Montgomery
representatives, whereas `P256Curve.standardWF` is the usual curve over
`ZMod P`.  This module lifts the proved field ring equivalence to additive
equivalences of Mathlib's affine and Jacobian point groups.
-/

namespace Secp256r1.CurveBaseChangeEquiv

open FieldQuotient CanonicalField P256Curve

noncomputable section

set_option maxHeartbeats 800000

local instance : DecidableEq Rep := Classical.decEq _

-- Let Mathlib's point-map construction see Montgomery decoding as the
-- structure map from `Rep` to `F`.
local instance : Algebra Rep F := decodeRingEquiv.toRingHom.toAlgebra

/-- Coordinatewise Montgomery decoding, as Mathlib's additive point map. -/
noncomputable def pointMapToMapped :
    W.toAffine.Point →+
      (W.map decodeRingEquiv.toRingHom).toAffine.Point := by
  let f : Rep →ₐ[Rep] F := Algebra.ofId Rep F
  simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_id] using
    (WeierstrassCurve.Affine.Point.map (W' := W) f)

theorem pointMapToMapped_injective :
    Function.Injective pointMapToMapped := by
  let f : Rep →ₐ[Rep] F := Algebra.ofId Rep F
  simpa only [pointMapToMapped, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_id] using
      (WeierstrassCurve.Affine.Point.map_injective (W' := W) f)

theorem pointMapToMapped_surjective :
    Function.Surjective pointMapToMapped := by
  intro Q
  cases Q with
  | zero =>
      exact ⟨0, map_zero pointMapToMapped⟩
  | some x y h =>
      let xr : Rep := decodeRingEquiv.symm x
      let yr : Rep := decodeRingEquiv.symm y
      have hsource : W.toAffine.Nonsingular xr yr :=
        (WeierstrassCurve.Affine.map_nonsingular (W := W)
          (f := decodeRingEquiv.toRingHom) xr yr
          decodeRingEquiv.injective).mp (by simpa [xr, yr] using h)
      refine ⟨WeierstrassCurve.Affine.Point.some xr yr hsource, ?_⟩
      change WeierstrassCurve.Affine.Point.some
          (decodeRingEquiv xr) (decodeRingEquiv yr) _ =
        WeierstrassCurve.Affine.Point.some x y h
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨decodeRingEquiv.apply_symm_apply x,
        decodeRingEquiv.apply_symm_apply y⟩

/-- Montgomery decoding is an additive equivalence from points over the
canonical representation field to points over the coefficientwise-mapped
curve. -/
noncomputable def pointAddEquivMapped :
    W.toAffine.Point ≃+
      (W.map decodeRingEquiv.toRingHom).toAffine.Point :=
  AddEquiv.ofBijective pointMapToMapped
    ⟨pointMapToMapped_injective, pointMapToMapped_surjective⟩

/-- Replace the mapped coefficient tuple by the propositionally equal
standard P-256 tuple. -/
noncomputable def mappedPointAddEquivStandard :
    (W.map decodeRingEquiv.toRingHom).toAffine.Point ≃+
      standardWF.toAffine.Point :=
  AddEquiv.cast W_map_decodeRingEquiv

/-- The explicit additive isomorphism from Mathlib P-256 points over the
canonical Rust field carrier to standard P-256 points over `ZMod P`. -/
noncomputable def affinePointAddEquivStandard :
    W.toAffine.Point ≃+ standardWF.toAffine.Point :=
  pointAddEquivMapped.trans mappedPointAddEquivStandard

/-- The corresponding additive equivalence of Mathlib Jacobian point
groups. -/
noncomputable def jacobianPointAddEquivStandard :
    W.toJacobian.Point ≃+ standardWF.toJacobian.Point := by
  exact
    (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W.toJacobian).trans
      (affinePointAddEquivStandard.trans
        (WeierstrassCurve.Jacobian.Point.toAffineAddEquiv
          standardWF.toJacobian).symm)

/-! ## Axiom audit -/

#print axioms affinePointAddEquivStandard
#print axioms jacobianPointAddEquivStandard

end

end Secp256r1.CurveBaseChangeEquiv
