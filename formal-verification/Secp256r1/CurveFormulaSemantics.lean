import Secp256r1.CurveGeneratedFormulaSpec
import Secp256r1.CurveOperationalQuotient

set_option maxHeartbeats 800000
set_option maxRecDepth 65536

/-!
# Semantic correctness of the P-256 Jacobian formulae

This module connects the concrete coordinate expressions used by Rust to
Mathlib's point law.  It stays below the Aeneas execution layer: all inputs
and outputs here are canonical field representatives.
-/

namespace Secp256r1.CurveFormulaSemantics

open FieldQuotient CanonicalField P256Curve CurveFormulaSpec CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveGeneratedFormulaSpec
open scoped WeierstrassCurve.Jacobian

noncomputable section

local instance : DecidableEq Rep := Classical.decEq _

local notation3 "x" => (0 : Fin 3)
local notation3 "y" => (1 : Fin 3)
local notation3 "z" => (2 : Fin 3)

abbrev RPoint := CurveRepresentations.ProjectiveRep

/-- A non-sentinel well-formed Rust triple is a nonsingular Mathlib Jacobian
representative.  Ellipticity upgrades its affine equation proof to
nonsingularity. -/
theorem nonsingular_coords (p : RPoint) (hz : p.1.z ≠ zeroRaw) :
    W.toJacobian.Nonsingular p.coords := by
  have hz' : p.z ≠ 0 := p.z_ne_zero_of_ne_zeroRaw hz
  apply (WeierstrassCurve.Jacobian.nonsingular_of_Z_ne_zero hz').2
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  exact (WeierstrassCurve.Jacobian.equation_of_Z_ne_zero
    (W := W.toJacobian) (P := p.coords) hz').mp
      (p.jacobianEquation_of_ne_zeroRaw hz)

/-- The explicit sentinel-aware semantics agrees with Mathlib's raw Jacobian
normalization on every well-formed Rust representative. -/
theorem toAffine_eq_mathlib_toAffine (p : RPoint) :
    p.toAffine = WeierstrassCurve.Jacobian.Point.toAffine W.toJacobian p.coords := by
  by_cases hz : p.1.z = zeroRaw
  · rw [p.toAffine_of_z_eq_zeroRaw hz,
      WeierstrassCurve.Jacobian.Point.toAffine_of_Z_eq_zero]
    change p.z = 0
    have hpz : p.z = zeroFieldRep := Subtype.ext hz
    exact hpz.trans zeroFieldRep_eq_zero
  · have hz' : p.z ≠ 0 := p.z_ne_zero_of_ne_zeroRaw hz
    rw [p.toAffine_of_z_ne_zeroRaw hz,
      WeierstrassCurve.Jacobian.Point.toAffine_of_Z_ne_zero
        (nonsingular_coords p hz) hz']
    rfl

theorem z_eq_zero_iff_raw (p : RPoint) : p.z = 0 ↔ p.1.z = zeroRaw := by
  constructor
  · intro hz
    have hzRep : p.z = zeroFieldRep := hz.trans zeroFieldRep_eq_zero.symm
    exact congrArg Subtype.val hzRep
  · intro hz
    have hzRep : p.z = zeroFieldRep := Subtype.ext hz
    exact hzRep.trans zeroFieldRep_eq_zero

theorem raw_z_ne_zeroRaw (p : RPoint) (hz : p.z ≠ 0) :
    p.1.z ≠ zeroRaw :=
  fun h => hz ((z_eq_zero_iff_raw p).2 h)

/-- Package three nonzero-`Z` canonical coordinates as a well-formed Rust
projective representative. -/
def pointOfXYZ (X Y Z : Rep) (hZ : Z ≠ 0)
    (hC : W.toJacobian.Equation ![X, Y, Z]) : RPoint :=
  ⟨group.ProjectivePoint.mk X.1 Y.1 Z.1, by
    refine ⟨X.2, Y.2, Z.2, Or.inr ⟨?_, ?_⟩⟩
    · intro hzRaw
      apply hZ
      have hzRep : Z = zeroFieldRep := Subtype.ext hzRaw
      exact hzRep.trans zeroFieldRep_eq_zero
    · change W.toJacobian.Equation ![X, Y, Z]
      exact hC⟩

/-- Package a nonzero-`Z` canonical coordinate triple as a well-formed Rust
projective representative. -/
def pointOfCoords (C : Fin 3 → Rep) (hCz : C z ≠ 0)
    (hC : W.toJacobian.Equation C) : RPoint :=
  pointOfXYZ (C x) (C y) (C z) hCz (by
    have hv : ![C x, C y, C z] = C := by
      funext i
      fin_cases i <;> rfl
    exact hv.symm ▸ hC)

@[simp] theorem pointOfCoords_coords (C : Fin 3 → Rep) (hCz hC) :
    (pointOfCoords C hCz hC).coords = C := by
  funext i
  fin_cases i <;> apply Subtype.ext <;> rfl

theorem pointOfCoords_toAffine (C : Fin 3 → Rep) (hCz hC) :
    (pointOfCoords C hCz hC).toAffine =
      WeierstrassCurve.Jacobian.Point.toAffine W.toJacobian C := by
  rw [toAffine_eq_mathlib_toAffine, pointOfCoords_coords]

/-! ## Doubling model -/

theorem rustDoubleCoords_z_ne_zero (p : RPoint)
    (hz : p.1.z ≠ zeroRaw) (hy : p.y ≠ 0) :
    rustDoubleCoords p.coords z ≠ 0 := by
  have hpz : p.z ≠ 0 := p.z_ne_zero_of_ne_zeroRaw hz
  have hformula : rustDoubleCoords p.coords z = 2 * p.y * p.z := by
    simp [rustDoubleCoords, ProjectiveRep.coords]
    ring
  rw [hformula]
  have htwo : (2 : Rep) ≠ 0 := by
    intro h
    have hd := congrArg decodeRep h
    have hd' : (2 : F) = 0 := by simpa using hd
    have hv := congrArg ZMod.val hd'
    rw [ZMod.val_ofNat_of_lt (n := P) (a := 2) (by norm_num [P]),
      ZMod.val_zero] at hv
    norm_num at hv
  exact mul_ne_zero (mul_ne_zero htwo hy) hpz

theorem rustDoubleCoords_equation (p : RPoint)
    (hz : p.1.z ≠ zeroRaw) :
    W.toJacobian.Equation (rustDoubleCoords p.coords) := by
  have hns := WeierstrassCurve.Jacobian.nonsingular_add
    (nonsingular_coords p hz) (nonsingular_coords p hz)
  rw [WeierstrassCurve.Jacobian.add_self,
    ← rustDoubleCoords_eq_dblXYZ] at hns
  exact hns.1

/-- The canonical non-exceptional Rust doubling result. -/
def doubledPoint (p : RPoint) (hz : p.1.z ≠ zeroRaw) (hy : p.y ≠ 0) :
    RPoint :=
  pointOfCoords (rustDoubleCoords p.coords)
    (rustDoubleCoords_z_ne_zero p hz hy)
    (rustDoubleCoords_equation p hz)

theorem doubledPoint_toAffine (p : RPoint)
    (hz : p.1.z ≠ zeroRaw) (hy : p.y ≠ 0) :
    (doubledPoint p hz hy).toAffine = p.toAffine + p.toAffine := by
  rw [doubledPoint, pointOfCoords_toAffine,
    rustDoubleCoords_eq_dblXYZ, ← WeierstrassCurve.Jacobian.add_self,
    WeierstrassCurve.Jacobian.Point.toAffine_add
      (nonsingular_coords p hz) (nonsingular_coords p hz),
    ← toAffine_eq_mathlib_toAffine]

theorem double_is_identity_toAffine (p : RPoint)
    (hz : p.1.z ≠ zeroRaw) (hy : p.y = 0) :
    ProjectiveRep.identity.toAffine = p.toAffine + p.toAffine := by
  have hns := nonsingular_coords p hz
  have hsum := WeierstrassCurve.Jacobian.Point.toAffine_add hns hns
  have hzDbl : (W.toJacobian.add p.coords p.coords) z = 0 := by
    rw [WeierstrassCurve.Jacobian.add_self,
      ← rustDoubleCoords_eq_dblXYZ]
    simp [rustDoubleCoords, ProjectiveRep.coords, hy]
  rw [WeierstrassCurve.Jacobian.Point.toAffine_of_Z_eq_zero hzDbl,
    ← toAffine_eq_mathlib_toAffine] at hsum
  exact ProjectiveRep.toAffine_identity.trans hsum

/-- The exact branch structure of translated Rust doubling, expressed over
canonical representatives. -/
def modelDouble (p : RPoint) : RPoint :=
  if hz : p.z = 0 then
    ProjectiveRep.identity
  else if hy : p.y = 0 then
    ProjectiveRep.identity
  else
    doubledPoint p (raw_z_ne_zeroRaw p hz) hy

theorem modelDouble_toAffine (p : RPoint) :
    (modelDouble p).toAffine = p.toAffine + p.toAffine := by
  unfold modelDouble
  split
  next hz =>
    rw [ProjectiveRep.toAffine_identity,
      p.toAffine_of_z_eq_zeroRaw ((z_eq_zero_iff_raw p).1 hz), zero_add]
  next hz =>
    split
    next hy => exact double_is_identity_toAffine p (raw_z_ne_zeroRaw p hz) hy
    next hy => exact doubledPoint_toAffine p (raw_z_ne_zeroRaw p hz) hy

/-! ## Full addition model -/

abbrev u1 (p q : RPoint) : Rep := addU1 p q
abbrev u2 (p q : RPoint) : Rep := addU2 p q
abbrev s1 (p q : RPoint) : Rep := addS1 p q
abbrev s2 (p q : RPoint) : Rep := addS2 p q

theorem s1_eq_weightedY (p q : RPoint) :
    s1 p q = p.y * q.z ^ 3 := by
  simp [s1, addS1]
  ring

theorem s2_eq_weightedY (p q : RPoint) :
    s2 p q = q.y * p.z ^ 3 := by
  simp [s2, addS2]
  ring

theorem rustAddScale_ne_zero (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw) :
    -2 * p.z * q.z ≠ 0 := by
  have htwo : (-2 : Rep) ≠ 0 := by
    intro h
    have hd := congrArg decodeRep h
    have hd' : (-2 : F) = 0 := by simpa using hd
    have hd2 : (2 : F) = 0 := neg_eq_zero.mp hd'
    have hv := congrArg ZMod.val hd2
    rw [ZMod.val_ofNat_of_lt (n := P) (a := 2) (by norm_num [P]),
      ZMod.val_zero] at hv
    norm_num at hv
  exact mul_ne_zero
    (mul_ne_zero htwo (p.z_ne_zero_of_ne_zeroRaw hpz))
    (q.z_ne_zero_of_ne_zeroRaw hqz)

theorem rustAddCoords_z_ne_zero (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q ≠ u2 p q) :
    rustAddCoords p.coords q.coords z ≠ 0 := by
  have hu' : p.coords x * q.coords z ^ 2 ≠
      q.coords x * p.coords z ^ 2 := by
    change p.x * q.z ^ 2 ≠ q.x * p.z ^ 2
    exact hu
  rw [rustAddCoords_eq_smul_addXYZ p.coords q.coords
      (p.jacobianEquation_of_ne_zeroRaw hpz)
      (q.jacobianEquation_of_ne_zeroRaw hqz),
    WeierstrassCurve.Jacobian.smul_fin3]
  exact mul_ne_zero (rustAddScale_ne_zero p q hpz hqz)
    (WeierstrassCurve.Jacobian.addZ_ne_zero_of_X_ne hu')

theorem rustAddCoords_equation (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q ≠ u2 p q) :
    W.toJacobian.Equation (rustAddCoords p.coords q.coords) := by
  have hu' : p.coords x * q.coords z ^ 2 ≠
      q.coords x * p.coords z ^ 2 := by
    change p.x * q.z ^ 2 ≠ q.x * p.z ^ 2
    exact hu
  have hnot := WeierstrassCurve.Jacobian.not_equiv_of_X_ne hu'
  have hns := WeierstrassCurve.Jacobian.nonsingular_add
    (nonsingular_coords p hpz) (nonsingular_coords q hqz)
  rw [WeierstrassCurve.Jacobian.add_of_not_equiv hnot] at hns
  have hscaled := (WeierstrassCurve.Jacobian.nonsingular_smul
    (W' := W.toJacobian) (W.toJacobian.addXYZ p.coords q.coords)
    (rustAddScale_ne_zero p q hpz hqz).isUnit).2 hns
  have hscaled' : W.toJacobian.Nonsingular
      ((-2 * p.coords z * q.coords z) •
        W.toJacobian.addXYZ p.coords q.coords) := by
    simpa only [ProjectiveRep.coords] using hscaled
  rw [← rustAddCoords_eq_smul_addXYZ p.coords q.coords
      (p.jacobianEquation_of_ne_zeroRaw hpz)
      (q.jacobianEquation_of_ne_zeroRaw hqz)] at hscaled'
  exact hscaled'.1

/-- The canonical result in the non-exceptional (`U₁ ≠ U₂`) addition
branch. -/
def addedPoint (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q ≠ u2 p q) : RPoint :=
  pointOfCoords (rustAddCoords p.coords q.coords)
    (rustAddCoords_z_ne_zero p q hpz hqz hu)
    (rustAddCoords_equation p q hpz hqz hu)

theorem addedPoint_toAffine (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q ≠ u2 p q) :
    (addedPoint p q hpz hqz hu).toAffine = p.toAffine + q.toAffine := by
  have hu' : p.coords x * q.coords z ^ 2 ≠
      q.coords x * p.coords z ^ 2 := by
    change p.x * q.z ^ 2 ≠ q.x * p.z ^ 2
    exact hu
  have hnot := WeierstrassCurve.Jacobian.not_equiv_of_X_ne hu'
  rw [addedPoint, pointOfCoords_toAffine,
    rustAddCoords_eq_smul_addXYZ p.coords q.coords
      (p.jacobianEquation_of_ne_zeroRaw hpz)
      (q.jacobianEquation_of_ne_zeroRaw hqz)]
  have hscale : -2 * p.coords z * q.coords z ≠ 0 := by
    simpa only [ProjectiveRep.coords] using
      rustAddScale_ne_zero p q hpz hqz
  rw [WeierstrassCurve.Jacobian.Point.toAffine_smul _ hscale.isUnit,
    ← WeierstrassCurve.Jacobian.add_of_not_equiv hnot,
    WeierstrassCurve.Jacobian.Point.toAffine_add
      (nonsingular_coords p hpz) (nonsingular_coords q hqz),
    ← toAffine_eq_mathlib_toAffine p,
    ← toAffine_eq_mathlib_toAffine q]

theorem equal_u_s_toAffine (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q = u2 p q) (hs : s1 p q = s2 p q) :
    (modelDouble p).toAffine = p.toAffine + q.toAffine := by
  have hu' : p.coords x * q.coords z ^ 2 =
      q.coords x * p.coords z ^ 2 := by
    change p.x * q.z ^ 2 = q.x * p.z ^ 2
    exact hu
  have hequiv : p.coords ≈ q.coords :=
    WeierstrassCurve.Jacobian.equiv_of_X_eq_of_Y_eq
      (p.z_ne_zero_of_ne_zeroRaw hpz)
      (q.z_ne_zero_of_ne_zeroRaw hqz) hu' (by
        change p.y * q.z ^ 3 = q.y * p.z ^ 3
        rw [← s1_eq_weightedY, ← s2_eq_weightedY]
        exact hs)
  have hpq : p.toAffine = q.toAffine := by
    rw [toAffine_eq_mathlib_toAffine, toAffine_eq_mathlib_toAffine]
    exact WeierstrassCurve.Jacobian.Point.toAffine_of_equiv hequiv
  rw [modelDouble_toAffine, hpq]

theorem unequal_s_toAffine (p q : RPoint)
    (hpz : p.1.z ≠ zeroRaw) (hqz : q.1.z ≠ zeroRaw)
    (hu : u1 p q = u2 p q) (hs : s1 p q ≠ s2 p q) :
    ProjectiveRep.identity.toAffine = p.toAffine + q.toAffine := by
  have hs' : p.coords y * q.coords z ^ 3 ≠
      q.coords y * p.coords z ^ 3 := by
    change p.y * q.z ^ 3 ≠ q.y * p.z ^ 3
    rw [← s1_eq_weightedY, ← s2_eq_weightedY]
    exact hs
  have hu' : p.coords x * q.coords z ^ 2 =
      q.coords x * p.coords z ^ 2 := by
    change p.x * q.z ^ 2 = q.x * p.z ^ 2
    exact hu
  have hadd := WeierstrassCurve.Jacobian.add_of_Y_ne
    (p.jacobianEquation_of_ne_zeroRaw hpz)
    (q.jacobianEquation_of_ne_zeroRaw hqz)
    (p.z_ne_zero_of_ne_zeroRaw hpz)
    (q.z_ne_zero_of_ne_zeroRaw hqz) hu' hs'
  have hzadd : (W.toJacobian.add p.coords q.coords) z = 0 := by
    rw [hadd, WeierstrassCurve.Jacobian.smul_fin3]
    simp
  have hsum := WeierstrassCurve.Jacobian.Point.toAffine_add
    (nonsingular_coords p hpz) (nonsingular_coords q hqz)
  rw [WeierstrassCurve.Jacobian.Point.toAffine_of_Z_eq_zero hzadd,
    ← toAffine_eq_mathlib_toAffine p,
    ← toAffine_eq_mathlib_toAffine q] at hsum
  exact ProjectiveRep.toAffine_identity.trans hsum

/-- The exact branch structure of translated full projective addition over
canonical representatives. -/
def modelAdd (p q : RPoint) : RPoint :=
  if hpz : p.z = 0 then
    q
  else if hqz : q.z = 0 then
    p
  else if hu : u1 p q = u2 p q then
    if _hs : s1 p q = s2 p q then modelDouble p
    else ProjectiveRep.identity
  else
    addedPoint p q (raw_z_ne_zeroRaw p hpz) (raw_z_ne_zeroRaw q hqz) hu

theorem modelAdd_toAffine (p q : RPoint) :
    (modelAdd p q).toAffine = p.toAffine + q.toAffine := by
  unfold modelAdd
  split
  next hpz =>
    rw [p.toAffine_of_z_eq_zeroRaw ((z_eq_zero_iff_raw p).1 hpz), zero_add]
  next hpz =>
    split
    next hqz =>
      rw [q.toAffine_of_z_eq_zeroRaw ((z_eq_zero_iff_raw q).1 hqz), add_zero]
    next hqz =>
      split
      next hu =>
        split
        next hs =>
          exact equal_u_s_toAffine p q (raw_z_ne_zeroRaw p hpz)
            (raw_z_ne_zeroRaw q hqz) hu hs
        next hs =>
          exact unequal_s_toAffine p q (raw_z_ne_zeroRaw p hpz)
            (raw_z_ne_zeroRaw q hqz) hu hs
      next hu =>
        exact addedPoint_toAffine p q (raw_z_ne_zeroRaw p hpz)
          (raw_z_ne_zeroRaw q hqz) hu

end

end Secp256r1.CurveFormulaSemantics
