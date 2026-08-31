import Secp256r1.CurveRepresentations

/-!
# Algebraic specifications of the translated P-256 Jacobian formulae

This module isolates the field-level formulae used by the translated Rust
implementation.  It deliberately contains no operational/Aeneas reasoning;
that boundary is handled separately by proving that the generated evaluator
returns these coordinates.
-/

namespace Secp256r1.CurveFormulaSpec

open CanonicalField P256Curve
open scoped WeierstrassCurve.Jacobian

noncomputable section

local notation3 "x" => (0 : Fin 3)
local notation3 "y" => (1 : Fin 3)
local notation3 "z" => (2 : Fin 3)

/-- The optimized `a = -3` doubling formula used in `group.rs`. -/
def rustDoubleCoords (P : Fin 3 → Rep) : Fin 3 → Rep :=
  let xx := P x ^ 2
  let yy := P y ^ 2
  let yyyy := yy ^ 2
  let zz := P z ^ 2
  let s := 2 * ((P x + yy) ^ 2 - xx - yyyy)
  let m := 3 * (xx - zz ^ 2)
  let X := m ^ 2 - 2 * s
  let Y := m * (s - X) - 8 * yyyy
  let Z := (P y + P z) ^ 2 - yy - zz
  ![X, Y, Z]

/-- On P-256, Rust's optimized doubling coordinates are exactly Mathlib's
Jacobian doubling coordinates (not merely projectively equivalent). -/
theorem rustDoubleCoords_eq_dblXYZ (P : Fin 3 → Rep) :
    rustDoubleCoords P = W.toJacobian.dblXYZ P := by
  funext i
  fin_cases i <;>
    simp [rustDoubleCoords, WeierstrassCurve.Jacobian.dblXYZ,
      WeierstrassCurve.Jacobian.dblX, WeierstrassCurve.Jacobian.dblY,
      WeierstrassCurve.Jacobian.negDblY,
      WeierstrassCurve.Jacobian.dblZ, WeierstrassCurve.Jacobian.dblU_eq,
      WeierstrassCurve.Jacobian.negY, P256Curve.W] <;>
    ring

/-- The non-exceptional full Jacobian addition formula used in `group.rs`.
Its precondition (`u1 ≠ u2`) is imposed by the correctness theorem, not by
this total coordinate expression. -/
def rustAddCoords (P Q : Fin 3 → Rep) : Fin 3 → Rep :=
  let z1z1 := P z ^ 2
  let z2z2 := Q z ^ 2
  let u1 := P x * z2z2
  let u2 := Q x * z1z1
  let s1 := P y * Q z * z2z2
  let s2 := Q y * P z * z1z1
  let h := u2 - u1
  let i := (2 * h) ^ 2
  let j := h * i
  let r := 2 * (s2 - s1)
  let v := u1 * i
  let X := r ^ 2 - j - 2 * v
  let Y := r * (v - X) - 2 * s1 * j
  let Z := ((P z + Q z) ^ 2 - z1z1 - z2z2) * h
  ![X, Y, Z]

/-- Rust's non-exceptional addition `Z` coordinate is the Mathlib coordinate
scaled by `-2 * Z₁ * Z₂`.  This coordinate identity is purely algebraic. -/
theorem rustAddCoords_z (P Q : Fin 3 → Rep) :
    rustAddCoords P Q z =
      (-2 * P z * Q z) * WeierstrassCurve.Jacobian.addZ P Q := by
  simp [rustAddCoords, WeierstrassCurve.Jacobian.addZ]
  ring

/-- The corresponding `X` coordinate identity.  The two curve-equation
premises are exactly what Mathlib's reduced `addX` polynomial requires. -/
theorem rustAddCoords_x (P Q : Fin 3 → Rep)
    (hP : W.toJacobian.Equation P) (hQ : W.toJacobian.Equation Q) :
    rustAddCoords P Q x =
      (-2 * P z * Q z) ^ 2 * W.toJacobian.addX P Q := by
  have hx := WeierstrassCurve.Jacobian.addX_eq'
    (W' := W.toJacobian) hP hQ
  simp [W, WeierstrassCurve.Jacobian.addZ] at hx
  simp [rustAddCoords, W]
  linear_combination -4 * hx

/-- The corresponding `Y` coordinate identity. -/
theorem rustAddCoords_y (P Q : Fin 3 → Rep)
    (hP : W.toJacobian.Equation P) (hQ : W.toJacobian.Equation Q) :
    rustAddCoords P Q y =
      (-2 * P z * Q z) ^ 3 * W.toJacobian.addY P Q := by
  have hy := WeierstrassCurve.Jacobian.negAddY_eq'
    (W' := W.toJacobian) P Q
  have hx := WeierstrassCurve.Jacobian.addX_eq'
    (W' := W.toJacobian) hP hQ
  simp [W, WeierstrassCurve.Jacobian.addZ] at hx hy
  simp [rustAddCoords, W, WeierstrassCurve.Jacobian.addY,
    WeierstrassCurve.Jacobian.negY,
    WeierstrassCurve.Jacobian.addZ]
  linear_combination -8 * hy +
    8 * (Q y * P z ^ 3 - P y * Q z ^ 3) * hx

set_option maxRecDepth 8192 in
/-- On curve representatives, Rust's non-exceptional full-add output is
Mathlib's Jacobian `addXYZ` output under the weighted scaling
`u = -2 * Z₁ * Z₂`.  In the branch where both inputs have nonzero `Z`, this
factor is nonzero (P-256 has odd characteristic), so the two triples represent
the same Mathlib Jacobian point. -/
theorem rustAddCoords_eq_smul_addXYZ (P Q : Fin 3 → Rep)
    (hP : W.toJacobian.Equation P) (hQ : W.toJacobian.Equation Q) :
    rustAddCoords P Q =
      (-2 * P z * Q z) • W.toJacobian.addXYZ P Q := by
  rw [WeierstrassCurve.Jacobian.smul_fin3,
    WeierstrassCurve.Jacobian.addXYZ]
  funext i
  fin_cases i
  · change rustAddCoords P Q x =
      (-2 * P z * Q z) ^ 2 * W.toJacobian.addX P Q
    exact rustAddCoords_x P Q hP hQ
  · change rustAddCoords P Q y =
      (-2 * P z * Q z) ^ 3 * W.toJacobian.addY P Q
    exact rustAddCoords_y P Q hP hQ
  · change rustAddCoords P Q z =
      (-2 * P z * Q z) * WeierstrassCurve.Jacobian.addZ P Q
    exact rustAddCoords_z P Q

end

end Secp256r1.CurveFormulaSpec
