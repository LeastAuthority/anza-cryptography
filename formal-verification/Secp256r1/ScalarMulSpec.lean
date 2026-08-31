import Secp256r1.ScalarEncoding
import Secp256r1.CurveImplementationProof

/-!
# Operational correctness of variable-base scalar multiplication

This module refines the Aeneas translation of
`ProjectivePoint::mul_scalar_vartime`.  The Rust entry point accepts an
unreduced big-endian 32-byte integer, so its unconditional mathematical
meaning is natural-number repeated addition, rather than scalar-field
multiplication modulo the P-256 group order.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Secp256r1.ScalarMulSpec

open CanonicalField CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveImplementationProof CurveOperationalQuotient
open ScalarEncoding

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

local instance : DecidableEq Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev APoint := CurveRepresentations.AffineRep

/-! ## The table of the first sixteen multiples -/

/-- A raw translated projective point denotes `n` times `base`. -/
def RawMultiple (base : RPoint) (n : Nat)
    (raw : group.ProjectivePoint) : Prop :=
  ∃ h : ProjectiveWellFormed raw,
    (show RPoint from ⟨raw, h⟩).toAffine = n • base.toAffine

/-- Every entry of a raw table is a valid projective encoding. -/
def RawTableWellFormed (table : Array group.ProjectivePoint 16#usize) : Prop :=
  ∀ (j : Nat) (hj : j < table.val.length),
    ProjectiveWellFormed table.val[j]

/-- Invariant of the generated table-building loop. -/
def TableInv (base : RPoint)
    (state : Array group.ProjectivePoint 16#usize × Std.Usize) : Prop :=
  let (table, i) := state
  2 ≤ i.val ∧ i.val ≤ 16 ∧ RawTableWellFormed table ∧
    ∀ (j : Nat) (hjTable : j < table.val.length), j < i.val →
      RawMultiple base j table.val[j]

def TablePost (base : RPoint)
    (table : Array group.ProjectivePoint 16#usize) : Prop :=
  RawTableWellFormed table ∧
    ∀ (j : Nat) (hjTable : j < table.val.length),
      RawMultiple base j table.val[j]

private theorem direct_add_exact (p q : RPoint) :
    group.ProjectivePoint.Insts.CoreOpsArithAddProjectivePointProjectivePoint.add
      p.1 q.1 = ok (generatedAddSpec.repAdd p q).1 := by
  simpa only [group.verification_add] using generatedAddExact p q

private theorem table_body_spec (base : RPoint)
    (table : Array group.ProjectivePoint 16#usize) (i : Std.Usize)
    (hinv : TableInv base (table, i)) :
    group.ProjectivePoint.mul_scalar_vartime_loop0.body base.1 table i
      ⦃ flow =>
        match flow with
        | .done out => TablePost base out
        | .cont next => TableInv base next ∧
            16 - next.2.val < 16 - i.val ⦄ := by
  simp only [TableInv] at hinv
  rcases hinv with ⟨hi2, hi16, hwf, hmultiple⟩
  unfold group.ProjectivePoint.mul_scalar_vartime_loop0.body
  split
  · rename_i hi
    step as ⟨iPrev, hiPrev⟩
    step as ⟨pp, hpp⟩
    have hiLt : i.val < 16 := by simpa using hi
    have hPrevLt : i.val - 1 < i.val := by omega
    have hPrevBound : i.val - 1 < table.val.length := by
      simpa [table.property] using (show i.val - 1 < 16 by omega)
    have hppRaw : pp = table.val[i.val - 1] := by simpa [hiPrev] using hpp
    obtain ⟨hppWf, hppSem⟩ :=
      hmultiple (i.val - 1) hPrevBound hPrevLt
    let prev : RPoint := ⟨table.val[i.val - 1], hppWf⟩
    have hadd := direct_add_exact prev base
    simp only [prev] at hadd
    rw [hppRaw, hadd]
    step as ⟨table', htable'⟩
    step as ⟨i', hi'⟩
    constructor
    · simp only [TableInv]
      have hiVal : i'.val = i.val + 1 := by simpa using hi'
      subst table'
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i.val
        · subst j
          simp only [Array.set_val_eq]
          rw [List.getElem_set_self]
          exact (generatedAddSpec.repAdd prev base).2
        · simp only [Array.set_val_eq]
          rw [List.getElem_set_ne (by omega)]
          have hj16 : j < 16 := by simpa using hj
          exact hwf j (by simpa [table.property] using hj16)
      · intro j hjTable
        by_cases hji : j = i.val
        · subst j
          intro _
          simp only [Array.set_val_eq]
          rw [List.getElem_set_self]
          refine ⟨(generatedAddSpec.repAdd prev base).2, ?_⟩
          rw [generatedAddSpec.repAdd_semantics, hppSem]
          have hiDecomp : i.val = (i.val - 1) + 1 := by omega
          rw [hiDecomp, add_nsmul, one_nsmul]
          rw [show i.val - 1 + 1 - 1 = i.val - 1 by omega]
        · intro hjNew
          simp only [Array.set_val_eq]
          rw [List.getElem_set_ne (by omega)]
          have hj16 : j < 16 := by simpa using hjTable
          exact hmultiple j (by simpa [table.property] using hj16) (by omega)
    · omega
  · rename_i hi
    have hiNotLt : ¬ i.val < 16 := by simpa using hi
    have hiEq : i.val = 16 := by omega
    simp only [TablePost]
    refine ⟨hwf, ?_⟩
    intro j hj
    apply hmultiple j hj
    have hj16 : j < 16 := by simpa [table.property] using hj
    omega

theorem table_loop_spec (base : RPoint)
    (table : Array group.ProjectivePoint 16#usize) (i : Std.Usize)
    (hinv : TableInv base (table, i)) :
    group.ProjectivePoint.mul_scalar_vartime_loop0 base.1 table i
      ⦃ out => TablePost base out ⦄ := by
  unfold group.ProjectivePoint.mul_scalar_vartime_loop0
  apply loop.spec_decr_nat
    (fun state : Array group.ProjectivePoint 16#usize × Std.Usize =>
      16 - state.2.val)
    (TableInv base) (TablePost base)
  · intro state hstate
    rcases state with ⟨table, i⟩
    apply WP.spec_mono (table_body_spec base table i hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

/-- The exact raw table after Rust initializes slots zero and one. -/
def initialTable (base : RPoint) :
    Array group.ProjectivePoint 16#usize :=
  (Array.repeat 16#usize group.ProjectivePoint.IDENTITY).set 1#usize base.1

private theorem initialTable_zero (base : RPoint) :
    (initialTable base).val[0] = ProjectiveRep.identity.1 := by
  simp [initialTable, Array.repeat, generated_projective_identity,
    ProjectiveRep.identity]

private theorem initialTable_one (base : RPoint) :
    (initialTable base).val[1] = base.1 := by
  simp [initialTable, Array.repeat]

private theorem initialTable_get (base : RPoint) (j : Nat)
    (hj : j < (initialTable base).val.length) :
    (initialTable base).val[j] =
      if j = 1 then base.1 else ProjectiveRep.identity.1 := by
  have hj16 : j < 16 := by simpa [initialTable] using hj
  interval_cases j <;>
    simp [initialTable, Array.repeat, generated_projective_identity,
      ProjectiveRep.identity]

theorem initialTable_inv (base : RPoint) :
    TableInv base (initialTable base, 2#usize) := by
  simp only [TableInv]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro j hj
    rw [initialTable_get base j hj]
    split
    · exact base.2
    · exact ProjectiveRep.identity.2
  · intro j hjTable hj2
    norm_num at hj2
    have hjCases : j = 0 ∨ j = 1 := by omega
    rcases hjCases with rfl | rfl
    · rw [initialTable_zero]
      refine ⟨ProjectiveRep.identity.2, ?_⟩
      simp [ProjectiveRep.toAffine_identity]
    · rw [initialTable_one]
      refine ⟨base.2, ?_⟩
      simp

/-- The generated table loop terminates with valid representatives of all
first sixteen natural multiples of the input point. -/
theorem generated_table_spec (base : RPoint) :
    (do
      let table := Array.repeat 16#usize group.ProjectivePoint.IDENTITY
      let table ← Array.update table 1#usize base.1
      group.ProjectivePoint.mul_scalar_vartime_loop0 base.1 table 2#usize)
      ⦃ out => TablePost base out ⦄ := by
  step as ⟨table, htable⟩
  have htableInit : table = initialTable base := by
    simpa [initialTable] using htable
  subst table
  exact table_loop_spec base (initialTable base) 2#usize
    (initialTable_inv base)

/-- Package a raw table whose entries satisfy the projective invariant. -/
def packageTable (table : Array group.ProjectivePoint 16#usize)
    (hwf : RawTableWellFormed table) : Array RPoint 16#usize :=
  ⟨List.ofFn (fun j : Fin table.val.length =>
      ⟨table.val[j], hwf j j.isLt⟩), by
    rw [List.length_ofFn]
    exact table.property⟩

theorem packageTable_get (table : Array group.ProjectivePoint 16#usize)
    (hwf : RawTableWellFormed table) (j : Nat)
    (hj : j < table.val.length) :
    (packageTable table hwf).val[j]'(by simpa [packageTable] using hj) =
      (⟨table.val[j], hwf j hj⟩ : RPoint) := by
  simp only [packageTable, List.getElem_ofFn]
  apply Subtype.ext
  rfl

theorem packageTable_semantics (base : RPoint)
    (table : Array group.ProjectivePoint 16#usize)
    (hpost : TablePost base table) (j : Nat)
    (hj : j < table.val.length) :
    ((packageTable table hpost.1).val[j]'(by
      simpa [packageTable] using hj)).toAffine = j • base.toAffine := by
  rw [packageTable_get table hpost.1 j hj]
  exact (hpost.2 j hj).2

/-! ## Four translated doublings -/

private theorem direct_double_exact (p : RPoint) :
    group.ProjectivePoint.double p.1 =
      ok (CurveFormulaSemantics.modelDouble p).1 := by
  simpa only [group.verification_double] using (generatedDoubleExact p).1

private theorem modelDouble_semantics (p : RPoint) :
    (CurveFormulaSemantics.modelDouble p).toAffine = 2 • p.toAffine := by
  rw [(generatedDoubleExact p).2, two_nsmul]

/-- Mathematical representative reached by four consecutive generated
doublings. -/
def doubleFourModel (p : RPoint) : RPoint :=
  CurveFormulaSemantics.modelDouble
    (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble
        (CurveFormulaSemantics.modelDouble p)))

theorem double_four_exact (p : RPoint) :
    (do
      let p1 ← group.ProjectivePoint.double p.1
      let p2 ← group.ProjectivePoint.double p1
      let p3 ← group.ProjectivePoint.double p2
      group.ProjectivePoint.double p3) = ok (doubleFourModel p).1 := by
  rw [direct_double_exact p]
  simp only [bind_tc_ok]
  rw [direct_double_exact (CurveFormulaSemantics.modelDouble p)]
  simp only [bind_tc_ok]
  rw [direct_double_exact (CurveFormulaSemantics.modelDouble
    (CurveFormulaSemantics.modelDouble p))]
  simp only [bind_tc_ok]
  exact direct_double_exact (CurveFormulaSemantics.modelDouble
    (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble p)))

theorem doubleFourModel_semantics (p : RPoint) :
    (doubleFourModel p).toAffine = 16 • p.toAffine := by
  simp only [doubleFourModel, modelDouble_semantics]
  rw [show (16 : Nat) = 2 * (2 * (2 * 2)) by norm_num]
  simp only [mul_nsmul]

end

end Secp256r1.ScalarMulSpec
