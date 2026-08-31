import Secp256r1.ScalarMulSpec
import Secp256r1.CurveMixedAddSpec

/-!
# Refinement of the translated scalar byte loop

The translated loop consumes a 32-byte, big-endian natural number two
nibbles at a time.  This file proves the loop itself, assuming its affine
lookup table contains the first sixteen multiples of the chosen base point.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Secp256r1.ScalarByteLoopSpec

open CanonicalField CurveRepresentations
open CurveRepresentations.ProjectiveRep
open CurveImplementationProof CurveMixedAddSpec ScalarEncoding ScalarMulSpec

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

local instance : DecidableEq Rep := Classical.decEq _

abbrev RPoint := CurveRepresentations.ProjectiveRep
abbrev APoint := CurveRepresentations.AffineRep

/-- The affine lookup table contains the canonical encoding of `j * base`
at every (necessarily 0--15) index `j`. -/
def AffineTableSpec (base : RPoint)
    (table : Array group.AffinePoint 16#usize) : Prop :=
  ∀ (j : Nat) (hj : j < table.val.length),
    ∃ h : AffineWellFormed table.val[j],
      (show APoint from ⟨table.val[j], h⟩).toMathlib =
        j • base.toAffine

/-- Loop invariant: `byteIndex` bytes have been consumed and the raw
accumulator denotes their big-endian prefix times the base point. -/
def ByteInv (scalar : ScalarBytes) (base : RPoint)
    (state : group.ProjectivePoint × Std.Usize) : Prop :=
  let (out, byteIndex) := state
  byteIndex.val ≤ 32 ∧
    ∃ hout : ProjectiveWellFormed out,
      (show RPoint from ⟨out, hout⟩).toAffine =
        prefixNat scalar byteIndex.val • base.toAffine

/-- At loop exit all 32 bytes have been consumed. -/
def BytePost (scalar : ScalarBytes) (base : RPoint)
    (out : group.ProjectivePoint) : Prop :=
  ∃ hout : ProjectiveWellFormed out,
    (show RPoint from ⟨out, hout⟩).toAffine =
      scalarNat scalar • base.toAffine

private theorem add_mixed_run (p : RPoint) (a : APoint) :
    ∃ out, ∃ hout : ProjectiveWellFormed out,
      group.ProjectivePoint.add_mixed p.1 a.1 = ok out ∧
      (show RPoint from ⟨out, hout⟩).toAffine =
        p.toAffine + a.toMathlib := by
  simpa only [group.verification_add_mixed] using
    (verification_add_mixed_correct generatedSquareExact p a)

private theorem double_run (p : RPoint) :
    group.ProjectivePoint.double p.1 =
      ok (CurveFormulaSemantics.modelDouble p).1 := by
  simpa only [group.verification_double] using (generatedDoubleExact p).1

/-- One successful byte iteration preserves the exact natural-number
accumulator invariant and strictly decreases the remaining-byte measure. -/
theorem byte_body_spec (scalar : ScalarBytes) (base : RPoint)
    (table : Array group.AffinePoint 16#usize)
    (htable : AffineTableSpec base table)
    (out : group.ProjectivePoint) (byteIndex : Std.Usize)
    (hinv : ByteInv scalar base (out, byteIndex)) :
    group.ProjectivePoint.mul_scalar_vartime_loop1.body
        scalar table out byteIndex ⦃ flow =>
      match flow with
      | .done final => BytePost scalar base final
      | .cont next => ByteInv scalar base next ∧
          32 - next.2.val < 32 - byteIndex.val ⦄ := by
  simp only [ByteInv] at hinv
  rcases hinv with ⟨hindex, houtwf, houtsem⟩
  let p : RPoint := ⟨out, houtwf⟩
  unfold group.ProjectivePoint.mul_scalar_vartime_loop1.body
  split
  · rename_i hlt
    have hi32 : byteIndex.val < 32 := by simpa using hlt
    have hiscalar : byteIndex.val < scalar.val.length := by
      simpa using hi32
    obtain ⟨byte, hbyteRun, hbyte⟩ :=
      WP.spec_imp_exists (Array.index_usize_spec scalar byteIndex hiscalar)
    rw [hbyteRun]
    simp only [bind_tc_ok]
    rw [show out = p.1 by rfl, double_run p]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble p)]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble p))]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble
        (CurveFormulaSemantics.modelDouble p)))]
    simp only [bind_tc_ok]
    obtain ⟨high, hhighRun, hhigh⟩ :=
      WP.spec_imp_exists (shiftRight_four_spec byte)
    rw [hhighRun]
    simp only [bind_tc_ok, lift]
    have hhighIndex : (UScalar.cast .Usize high).val = highNibble byte := by
      rw [castUsize_val, hhigh]
    have hhighBound : (UScalar.cast .Usize high).val < table.val.length := by
      rw [hhighIndex]
      simpa [table.property] using highNibble_lt byte
    obtain ⟨apHigh, hapHighRun, hapHigh⟩ := WP.spec_imp_exists
      (Array.index_usize_spec table (UScalar.cast .Usize high) hhighBound)
    rw [hapHighRun]
    simp only [bind_tc_ok]
    obtain ⟨hapHighWf, hapHighSem⟩ :=
      htable (highNibble byte) (by
        simpa [hhighIndex] using hhighBound)
    have hapHighRaw : apHigh = table.val[highNibble byte] := by
      simpa [hhighIndex] using hapHigh
    let aHigh : APoint := ⟨table.val[highNibble byte], hapHighWf⟩
    obtain ⟨afterHigh, hafterHighWf, hafterHighRun, hafterHighSem⟩ :=
      add_mixed_run (doubleFourModel p) aHigh
    have hafterHighRun' :
        group.ProjectivePoint.add_mixed (doubleFourModel p).1 apHigh =
          ok afterHigh := by
      simpa [aHigh, hapHighRaw, doubleFourModel] using hafterHighRun
    unfold doubleFourModel at hafterHighRun'
    rw [hafterHighRun']
    simp only [bind_tc_ok]
    let pHigh : RPoint := ⟨afterHigh, hafterHighWf⟩
    rw [show afterHigh = pHigh.1 by rfl, double_run pHigh]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble pHigh)]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble pHigh))]
    simp only [bind_tc_ok]
    rw [double_run (CurveFormulaSemantics.modelDouble
      (CurveFormulaSemantics.modelDouble
        (CurveFormulaSemantics.modelDouble pHigh)))]
    simp only [bind_tc_ok]
    have hlowIndex : (UScalar.cast .Usize (byte &&& 15#u8)).val =
        lowNibble byte := by
      rw [castUsize_val, and_fifteen_val]
    have hlowBound :
        (UScalar.cast .Usize (byte &&& 15#u8)).val < table.val.length := by
      rw [hlowIndex]
      simpa [table.property] using lowNibble_lt byte
    obtain ⟨apLow, hapLowRun, hapLow⟩ := WP.spec_imp_exists
      (Array.index_usize_spec table
        (UScalar.cast .Usize (byte &&& 15#u8)) hlowBound)
    rw [hapLowRun]
    simp only [bind_tc_ok]
    obtain ⟨hapLowWf, hapLowSem⟩ :=
      htable (lowNibble byte) (by simpa [hlowIndex] using hlowBound)
    have hapLowRaw : apLow = table.val[lowNibble byte] := by
      simpa [hlowIndex] using hapLow
    let aLow : APoint := ⟨table.val[lowNibble byte], hapLowWf⟩
    obtain ⟨final, hfinalWf, hfinalRun, hfinalSem⟩ :=
      add_mixed_run (doubleFourModel pHigh) aLow
    have hfinalRun' :
        group.ProjectivePoint.add_mixed (doubleFourModel pHigh).1 apLow =
          ok final := by
      simpa [aLow, hapLowRaw, doubleFourModel] using hfinalRun
    unfold doubleFourModel at hfinalRun'
    rw [hfinalRun']
    simp only [bind_tc_ok]
    obtain ⟨nextIndex, hnextRun, hnext⟩ := WP.spec_imp_exists
      (UScalar.add_spec (x := byteIndex) (y := 1#usize) (by
        scalar_tac))
    have hnextVal : nextIndex.val = byteIndex.val + 1 := by
      norm_num at hnext ⊢
      exact hnext
    rw [hnextRun]
    simp only [bind_tc_ok]
    constructor
    · simp only [ByteInv]
      refine ⟨by omega, hfinalWf, ?_⟩
      rw [hfinalSem, doubleFourModel_semantics pHigh, hafterHighSem,
        doubleFourModel_semantics p, houtsem, hapHighSem, hapLowSem]
      rw [hnextVal, hbyte]
      rw [prefixNat_succ scalar byteIndex.val hi32]
      rw [byte_step_eq_nibble_steps]
      simp only [mul_nsmul, add_nsmul]
      rw [nsmul_add]
      repeat' rw [← mul_nsmul]
      congr 2 <;> congr 1 <;> omega
    · change 32 - nextIndex.val < 32 - byteIndex.val
      rw [hnextVal]
      omega
  · rename_i hlt
    have hnotlt : ¬ byteIndex.val < 32 := by simpa using hlt
    have hieq : byteIndex.val = 32 := by omega
    simp only [BytePost]
    refine ⟨houtwf, ?_⟩
    rw [houtsem, hieq, prefixNat_final]

/-- The actual generated byte loop terminates, preserves well-formedness,
and denotes multiplication by the complete big-endian scalar. -/
theorem byte_loop_spec (scalar : ScalarBytes) (base : RPoint)
    (table : Array group.AffinePoint 16#usize)
    (htable : AffineTableSpec base table)
    (out : group.ProjectivePoint) (byteIndex : Std.Usize)
    (hinv : ByteInv scalar base (out, byteIndex)) :
    group.ProjectivePoint.mul_scalar_vartime_loop1 scalar table out byteIndex
      ⦃ final => BytePost scalar base final ⦄ := by
  unfold group.ProjectivePoint.mul_scalar_vartime_loop1
  apply loop.spec_decr_nat
    (fun state : group.ProjectivePoint × Std.Usize => 32 - state.2.val)
    (ByteInv scalar base) (BytePost scalar base)
  · intro state hstate
    rcases state with ⟨out, byteIndex⟩
    apply WP.spec_mono (byte_body_spec scalar base table htable
      out byteIndex hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

/-- Convenient unpacked form of `byte_loop_spec`: a packaged, well-formed
starting point that denotes the already-consumed prefix yields a packaged,
well-formed result denoting the complete scalar. -/
theorem byte_loop_from_prefix (scalar : ScalarBytes) (base start : RPoint)
    (table : Array group.AffinePoint 16#usize)
    (htable : AffineTableSpec base table)
    (byteIndex : Std.Usize) (hindex : byteIndex.val ≤ 32)
    (hstart : start.toAffine =
      prefixNat scalar byteIndex.val • base.toAffine) :
    group.ProjectivePoint.mul_scalar_vartime_loop1
        scalar table start.1 byteIndex
      ⦃ final => ∃ hfinal : ProjectiveWellFormed final,
        (show RPoint from ⟨final, hfinal⟩).toAffine =
          scalarNat scalar • base.toAffine ⦄ := by
  exact byte_loop_spec scalar base table htable start.1 byteIndex
    ⟨hindex, start.2, hstart⟩

#print axioms byte_loop_spec
#print axioms byte_loop_from_prefix

end

end Secp256r1.ScalarByteLoopSpec
