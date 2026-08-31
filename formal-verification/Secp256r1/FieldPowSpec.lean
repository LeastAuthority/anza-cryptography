import Secp256r1.PointSerializationApi.CompressedFuns
import Secp256r1.CurveFieldPrimitiveSpec
import Secp256r1.SquareSpec
import Secp256r1.ScalarEncoding
import Secp256r1.FieldSqrtMath

/-!
# Exact translated field exponentiation

The compressed-point parser uses the actual Rust square-and-multiply loop.
This file proves that its two generated `while` loops compute exponentiation
by the unsigned big-endian 32-byte exponent.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Secp256r1.FieldPowSpec

open CanonicalField CurveFieldPrimitiveSpec ScalarEncoding

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

abbrev Bytes := Array Std.U8 32#usize

/-- Exponent accumulated after all bits strictly above `bit` in the current
byte have been consumed.  `bit` is the number of bits still to consume. -/
def bitAccumulator (accExp : Nat) (byte : Std.U8) (bit : Nat) : Nat :=
  2 ^ (8 - bit) * accExp + byte.val / 2 ^ bit

theorem byte_lt_256 (byte : Std.U8) : byte.val < 256 := by
  exact byte.hBounds

theorem bitAccumulator_start (accExp : Nat) (byte : Std.U8) :
  bitAccumulator accExp byte 8 = accExp := by
  simp [bitAccumulator]
  exact byte_lt_256 byte

theorem bitAccumulator_finish (accExp : Nat) (byte : Std.U8) :
    bitAccumulator accExp byte 0 = 256 * accExp + byte.val := by
  simp [bitAccumulator]

/-- One high-to-low bit step is a binary Horner step. -/
theorem bitAccumulator_step (accExp : Nat) (byte : Std.U8) (bit : Nat)
    (hpos : 0 < bit) (hle : bit ≤ 8) :
    2 * bitAccumulator accExp byte bit +
        (byte.val / 2 ^ (bit - 1)) % 2 =
      bitAccumulator accExp byte (bit - 1) := by
  have hb := byte_lt_256 byte
  interval_cases bit <;> norm_num [bitAccumulator] at * <;> omega

/-- Value of the generated shift-and-mask expression for the next bit. -/
theorem shift_and_one_spec (byte : Std.U8) (bit : Std.Usize)
    (hbit : bit.val < 8) :
    (do
      let shifted ← byte >>> bit
      lift (shifted &&& 1#u8))
      ⦃ out => out.val = (byte.val / 2 ^ bit.val) % 2 ⦄ := by
  apply WP.spec_bind (Std.U8.ShiftRight_spec byte bit hbit)
  intro shifted hshift
  simp only [lift, WP.spec_ok]
  simp only [UScalar.val_and]
  rw [hshift.1, Nat.shiftRight_eq_div_pow]
  change (byte.val / 2 ^ bit.val) &&& 1 =
    (byte.val / 2 ^ bit.val) % 2
  simpa using
    (Nat.and_two_pow_sub_one_eq_mod (byte.val / 2 ^ bit.val) 1)

/-- Inner-loop invariant, expressed on the raw generated state. -/
def InnerInv (base : Rep) (byte : Std.U8) (accExp : Nat)
    (state : field.FieldElement × Std.Usize) : Prop :=
  let (raw, bit) := state
  bit.val ≤ 8 ∧
    ∃ value : Rep,
      raw = value.1 ∧ value = base ^ bitAccumulator accExp byte bit.val

def InnerPost (base : Rep) (byte : Std.U8) (accExp : Nat)
    (raw : field.FieldElement) : Prop :=
  ∃ value : Rep,
    raw = value.1 ∧ value = base ^ (256 * accExp + byte.val)

/-- One iteration of the generated inner bit loop preserves its exponent
meaning and decreases the number of remaining bits. -/
theorem inner_body_spec (base : Rep) (byte : Std.U8) (accExp : Nat)
    (raw : field.FieldElement) (bit : Std.Usize)
    (hinv : InnerInv base byte accExp (raw, bit)) :
    field.FieldElement.pow_loop0_loop0.body base.1 byte raw bit
      ⦃ flow =>
        match flow with
        | .done final => InnerPost base byte accExp final
        | .cont next => InnerInv base byte accExp next ∧
            next.2.val < bit.val ⦄ := by
  simp only [InnerInv] at hinv
  rcases hinv with ⟨hbit8, value, hraw, hvalue⟩
  rw [hraw]
  unfold field.FieldElement.pow_loop0_loop0.body
  split
  · rename_i hgt
    have hpos : 0 < bit.val := by simpa using hgt
    obtain ⟨bit1, hbitRun, hbit1⟩ := WP.spec_imp_exists
      (UScalar.sub_spec (x := bit) (y := 1#usize) (by norm_num; omega))
    have hbit1val : bit1.val = bit.val - 1 := hbit1.1
    rw [hbitRun]
    simp only [bind_tc_ok]
    rw [SquareRefinement.field_square_eq_rep value]
    simp only [bind_tc_ok]
    have hbit1lt8 : bit1.val < 8 := by omega
    obtain ⟨shifted, hshiftRun, hshift⟩ := WP.spec_imp_exists
      (Std.U8.ShiftRight_spec byte bit1 hbit1lt8)
    rw [hshiftRun]
    simp only [bind_tc_ok, lift]
    have hflag : (shifted &&& 1#u8).val =
        (byte.val / 2 ^ bit1.val) % 2 := by
      rw [UScalar.val_and, hshift.1, Nat.shiftRight_eq_div_pow]
      change (byte.val / 2 ^ bit1.val) &&& 1 =
        (byte.val / 2 ^ bit1.val) % 2
      simpa using
        (Nat.and_two_pow_sub_one_eq_mod (byte.val / 2 ^ bit1.val) 1)
    split
    · rename_i hflagOne
      rw [mul_exact (value * value) base]
      simp only [bind_tc_ok, WP.spec_ok]
      constructor
      · simp only [InnerInv]
        refine ⟨by omega, (value * value) * base, rfl, ?_⟩
        rw [hvalue]
        calc
          (base ^ bitAccumulator accExp byte bit.val *
                base ^ bitAccumulator accExp byte bit.val) * base =
              base ^ (2 * bitAccumulator accExp byte bit.val + 1) := by
                rw [← pow_add]
                rw [show bitAccumulator accExp byte bit.val +
                    bitAccumulator accExp byte bit.val =
                    2 * bitAccumulator accExp byte bit.val by omega]
                rw [pow_add]
                simp
          _ = base ^ bitAccumulator accExp byte bit1.val := by
            congr 1
            rw [hbit1val]
            have hone : (byte.val / 2 ^ (bit.val - 1)) % 2 = 1 := by
              rw [← hbit1val, ← hflag]
              exact congrArg UScalar.val hflagOne
            have hstep :=
              bitAccumulator_step accExp byte bit.val hpos hbit8
            omega
      · omega
    · rename_i hflagNotOne
      simp only [WP.spec_ok]
      constructor
      · simp only [InnerInv]
        refine ⟨by omega, value * value, rfl, ?_⟩
        rw [hvalue]
        calc
          base ^ bitAccumulator accExp byte bit.val *
                base ^ bitAccumulator accExp byte bit.val =
              base ^ (2 * bitAccumulator accExp byte bit.val) := by
                rw [← pow_add]
                congr 1
                omega
          _ = base ^ bitAccumulator accExp byte bit1.val := by
            congr 1
            rw [hbit1val]
            have hflagLt : (shifted &&& 1#u8).val < 2 := by
              rw [hflag]
              exact Nat.mod_lt _ (by omega)
            have hzero : (shifted &&& 1#u8).val = 0 := by
              have : (shifted &&& 1#u8).val ≠ 1 := by
                intro h
                apply hflagNotOne
                apply UScalar.eq_of_val_eq
                simpa using h
              omega
            have hzero' :
                (byte.val / 2 ^ (bit.val - 1)) % 2 = 0 := by
              rw [← hbit1val, ← hflag, hzero]
            have hstep :=
              bitAccumulator_step accExp byte bit.val hpos hbit8
            omega
      · omega
  · rename_i hnotgt
    have hzero : bit.val = 0 := by
      have : ¬0 < bit.val := by simpa using hnotgt
      omega
    simp only [WP.spec_ok, InnerPost]
    refine ⟨value, rfl, ?_⟩
    rw [hvalue, hzero, bitAccumulator_finish]

/-- The complete generated inner loop consumes the remaining bits and
produces one base-256 Horner step in the exponent. -/
theorem inner_loop_spec (base : Rep) (byte : Std.U8) (accExp : Nat)
    (raw : field.FieldElement) (bit : Std.Usize)
    (hinv : InnerInv base byte accExp (raw, bit)) :
    field.FieldElement.pow_loop0_loop0 base.1 raw byte bit
      ⦃ final => InnerPost base byte accExp final ⦄ := by
  unfold field.FieldElement.pow_loop0_loop0
  apply loop.spec_decr_nat
    (fun state : field.FieldElement × Std.Usize => state.2.val)
    (InnerInv base byte accExp) (InnerPost base byte accExp)
  · intro state hstate
    rcases state with ⟨stateRaw, stateBit⟩
    apply WP.spec_mono
      (inner_body_spec base byte accExp stateRaw stateBit hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

theorem inner_loop_exact (base : Rep) (byte : Std.U8) (accExp : Nat) :
    field.FieldElement.pow_loop0_loop0 base.1
        (base ^ accExp).1 byte 8#usize =
      ok ((base ^ (256 * accExp + byte.val)).1) := by
  have hinv :
      InnerInv base byte accExp ((base ^ accExp).1, 8#usize) := by
    simp only [InnerInv]
    refine ⟨by norm_num, base ^ accExp, rfl, ?_⟩
    change base ^ accExp = base ^ bitAccumulator accExp byte 8
    rw [bitAccumulator_start]
  obtain ⟨raw, hrun, value, hraw, hvalue⟩ := WP.spec_imp_exists
    (inner_loop_spec base byte accExp (base ^ accExp).1 8#usize hinv)
  rw [hrun, hraw, hvalue]

def OuterInv (base : Rep) (exponent : Bytes)
    (state : field.FieldElement × Std.Usize) : Prop :=
  let (raw, byteIndex) := state
  byteIndex.val ≤ 32 ∧
    ∃ value : Rep,
      raw = value.1 ∧ value = base ^ prefixNat exponent byteIndex.val

def OuterPost (base : Rep) (exponent : Bytes)
    (raw : field.FieldElement) : Prop :=
  ∃ value : Rep,
    raw = value.1 ∧ value = base ^ scalarNat exponent

theorem outer_body_spec (base : Rep) (exponent : Bytes)
    (raw : field.FieldElement) (byteIndex : Std.Usize)
    (hinv : OuterInv base exponent (raw, byteIndex)) :
    field.FieldElement.pow_loop0.body base.1 exponent raw byteIndex
      ⦃ flow =>
        match flow with
        | .done final => OuterPost base exponent final
        | .cont next => OuterInv base exponent next ∧
            32 - next.2.val < 32 - byteIndex.val ⦄ := by
  simp only [OuterInv] at hinv
  rcases hinv with ⟨hindex, value, hraw, hvalue⟩
  rw [hraw]
  unfold field.FieldElement.pow_loop0.body
  split
  · rename_i hlt
    have hi32 : byteIndex.val < 32 := by simpa using hlt
    have hiexp : byteIndex.val < exponent.val.length := by
      simpa using hi32
    obtain ⟨byte, hbyteRun, hbyte⟩ := WP.spec_imp_exists
      (Array.index_usize_spec exponent byteIndex hiexp)
    rw [hbyteRun]
    simp only [bind_tc_ok]
    rw [hvalue, inner_loop_exact base byte
      (prefixNat exponent byteIndex.val)]
    simp only [bind_tc_ok]
    obtain ⟨nextIndex, hnextRun, hnext⟩ := WP.spec_imp_exists
      (UScalar.add_spec (x := byteIndex) (y := 1#usize) (by scalar_tac))
    have hnextVal : nextIndex.val = byteIndex.val + 1 := by
      norm_num at hnext ⊢
      exact hnext
    rw [hnextRun]
    simp only [bind_tc_ok, WP.spec_ok]
    constructor
    · simp only [OuterInv]
      refine ⟨by omega,
        base ^ (256 * prefixNat exponent byteIndex.val + byte.val),
        rfl, ?_⟩
      rw [hnextVal, prefixNat_succ exponent byteIndex.val hi32, hbyte]
    · rw [hnextVal]
      omega
  · rename_i hnotlt
    have hieq : byteIndex.val = 32 := by
      have : ¬ byteIndex.val < 32 := by simpa using hnotlt
      omega
    simp only [WP.spec_ok, OuterPost]
    refine ⟨value, rfl, ?_⟩
    rw [hvalue, hieq, prefixNat_final]

theorem outer_loop_spec (base : Rep) (exponent : Bytes)
    (raw : field.FieldElement) (byteIndex : Std.Usize)
    (hinv : OuterInv base exponent (raw, byteIndex)) :
    field.FieldElement.pow_loop0 base.1 exponent raw byteIndex
      ⦃ final => OuterPost base exponent final ⦄ := by
  unfold field.FieldElement.pow_loop0
  apply loop.spec_decr_nat
    (fun state : field.FieldElement × Std.Usize => 32 - state.2.val)
    (OuterInv base exponent) (OuterPost base exponent)
  · intro state hstate
    rcases state with ⟨stateRaw, stateIndex⟩
    apply WP.spec_mono
      (outer_body_spec base exponent stateRaw stateIndex hstate)
    intro flow hflow
    cases flow <;> exact hflow
  · exact hinv

theorem oneRaw_eq_rep_one :
    field.FieldElement.ONE = (1 : Rep).1 := by
  change RustRefinesFieldTarget.oneRep.1 = (1 : Rep).1
  exact congrArg Subtype.val RustRefinesFieldTarget.oneRep_eq_one

/-- The actual generated Rust evaluator computes field exponentiation by the
unsigned big-endian value of all 32 exponent bytes. -/
theorem pow_exact (base : Rep) (exponent : Bytes) :
    field.FieldElement.pow base.1 exponent =
      ok ((base ^ scalarNat exponent).1) := by
  unfold field.FieldElement.pow
  have hinv : OuterInv base exponent
      (field.FieldElement.ONE, 0#usize) := by
    simp only [OuterInv]
    refine ⟨by norm_num, 1, oneRaw_eq_rep_one, ?_⟩
    simp [prefixNat_zero]
  obtain ⟨raw, hrun, value, hraw, hvalue⟩ := WP.spec_imp_exists
    (outer_loop_spec base exponent field.FieldElement.ONE 0#usize hinv)
  rw [hrun, hraw, hvalue]

/-- The generated constant is exactly `(p + 1) / 4` in big-endian form. -/
theorem sqrtExponent_bytes :
    scalarNat field.P_PLUS_ONE_DIV_4 = FieldSqrtMath.SqrtExponent := by
  norm_num [scalarNat, field.P_PLUS_ONE_DIV_4,
    FieldSqrtMath.SqrtExponent, FieldQuotient.P, Array.make]

@[simp] theorem decodeRep_pow (x : Rep) (n : Nat) :
    decodeRep (x ^ n) = decodeRep x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

theorem sqrt_candidate_square (y : Rep) :
    (((y * y) ^ FieldSqrtMath.SqrtExponent) *
        ((y * y) ^ FieldSqrtMath.SqrtExponent)) = y * y := by
  apply decodeRep_injective
  simp only [decodeRep_mul, decodeRep_pow]
  simpa [pow_two] using
    FieldSqrtMath.sqrtExponent_candidate_square (decodeRep y)

theorem sqrt_candidate_eq_or_eq_neg (y : Rep) :
    (y * y) ^ FieldSqrtMath.SqrtExponent = y ∨
      (y * y) ^ FieldSqrtMath.SqrtExponent = -y := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  simpa [pow_two] using sqrt_candidate_square y

/-- On a known square, the actual generated square-root evaluator returns its
square-and-multiply candidate (which is one of the two roots). -/
theorem sqrt_square_exact (y : Rep) :
    field.FieldElement.sqrt (y * y).1 =
      ok (some (((y * y) ^ FieldSqrtMath.SqrtExponent).1)) := by
  unfold field.FieldElement.sqrt
  rw [pow_exact, sqrtExponent_bytes]
  simp only [bind_tc_ok]
  rw [SquareRefinement.field_square_eq_rep]
  simp only [bind_tc_ok]
  rw [CurveFieldPrimitiveSpec.eq_exact]
  simp [sqrt_candidate_square y]

#print axioms pow_exact
#print axioms sqrt_square_exact
#print axioms sqrt_candidate_eq_or_eq_neg

end Secp256r1.FieldPowSpec
