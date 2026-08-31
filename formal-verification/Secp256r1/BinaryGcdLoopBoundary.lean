import Secp256r1.InvertSpec
import Secp256r1.InvertPrimitiveSpecs
import Secp256r1.AddSubNegSpec
import Secp256r1.MulSpec

/-!
The exact loop-proof boundary for translated binary extended GCD.

The two inner contracts state the invariant and the termination fact exposed by
the two generated halving loops.  The outer contract states precisely the
postcondition needed by `invert_canonical`; it is intended to be proved with
`loop.spec_decr_nat`, using the two inner contracts in its body proof.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Secp256r1.BinaryGcdLoopBoundary

open FieldQuotient CanonicalField InvertRepObligation

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Limbs := Array Std.U64 4#usize

def N (a : Limbs) : Nat := InvertRepObligation.limbsNat a
def V (a : Limbs) : F := (N a : F)

def standardOne : Limbs :=
  Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

theorem N_eq_limbs4Nat (a : Limbs) :
    N a = MulRefinement.limbs4Nat a := by
  unfold N InvertRepObligation.limbsNat
  rw [MulRefinement.rawNat_eq_limbs4]

theorem N_standardOne : N standardOne = 1 := by
  rw [N_eq_limbs4Nat]
  norm_num [standardOne, MulRefinement.limbs4Nat, MulRefinement.B, Array.make]

theorem array_eq_standardOne_iff (a : Limbs) :
    a = standardOne ↔ N a = 1 := by
  constructor
  · intro h
    rw [h, N_standardOne]
  · intro h
    have hraw :
        ({ limbs := a } : RawFieldElement) =
          ({ limbs := standardOne } : RawFieldElement) := by
      apply CanonicalField.rawNat_injective
      change N a = N standardOne
      rw [h, N_standardOne]
    exact congrArg field.FieldElement.limbs hraw

@[step] theorem is_one_limbs_spec (a : Limbs) :
    field.is_one_limbs a ⦃ flag => (flag = true ↔ N a = 1) ⦄ := by
  unfold field.is_one_limbs
  change
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a standardOne
      ⦃ flag => flag = true ↔ N a = 1 ⦄
  apply WP.spec_mono (UnrolledOpsProof.array_u64_eq_spec a standardOne)
  intro flag hflag
  exact hflag.trans (array_eq_standardOne_iff a)

/-- Invariant of either halving loop: `u = value*x (mod P)`, with the
coefficient canonical and the positive gcd component nonzero. -/
def HalvingInvariant (value u x : Limbs) : Prop :=
  0 < N u ∧ N x < P ∧ V u = V value * V x

/-- Exact contract to prove for the first translated inner loop.  Its natural
termination measure is `N u`; on a continuation it becomes `N u / 2`. -/
def FirstHalvingLoopObligation : Prop :=
  ∀ value u x, HalvingInvariant value u x →
    field.invert_canonical_loop0_loop0 u x ⦃ out =>
      HalvingInvariant value out.1 out.2 ∧ ¬ Even (N out.1) ⦄

/-- Exact contract to prove for the second translated inner loop. -/
def SecondHalvingLoopObligation : Prop :=
  ∀ value v x, HalvingInvariant value v x →
    field.invert_canonical_loop0_loop1 v x ⦃ out =>
      HalvingInvariant value out.1 out.2 ∧ ¬ Even (N out.1) ⦄

/-- The invariant carried by the outer loop before its terminal projection.
The omitted `v` in the generated return triple is accounted for by the second
implication: if `u` is not one, the loop could only have exited at `v = 1`. -/
def OuterLoopPost (value : Limbs) (out : Limbs × Limbs × Limbs) : Prop :=
  N out.2.1 < P ∧
  N out.2.2 < P ∧
  (N out.1 = 1 → V out.2.1 = (V value)⁻¹) ∧
  (N out.1 ≠ 1 → V out.2.2 = (V value)⁻¹)

/-- Exact contract to prove for the translated outer loop.  Its natural
measure is `N u + N v`.  A body proof uses positivity, coprimality,
`u=value*x1`, `v=value*x2`, and the two inner-loop obligations above. -/
def OuterLoopObligation : Prop :=
  ∀ value, 0 < N value → N value < P →
    field.invert_canonical_loop0 value field.MODULUS standardOne
      (Array.repeat 4#usize 0#u64) ⦃ out => OuterLoopPost value out ⦄

structure ThreeLoopObligations : Prop where
  first : FirstHalvingLoopObligation
  second : SecondHalvingLoopObligation
  outer : OuterLoopObligation

/-- The generated non-loop tail of `invert_canonical` is now discharged: an
outer-loop proof directly yields the exact `BinaryGcdObligation`. -/
theorem outer_loop_implies_binary_gcd
    (houter : OuterLoopObligation) : BinaryGcdObligation := by
  intro value hpositive hcanonical
  have hloop := houter value hpositive hcanonical
  dsimp [standardOne] at hloop
  unfold field.invert_canonical
  apply WP.spec_bind hloop
  intro out hout
  rcases out with ⟨u, x1, x2⟩
  apply WP.spec_bind (is_one_limbs_spec u)
  intro flag hflag
  cases flag <;> simp_all [OuterLoopPost, V, N]

theorem three_loops_imply_binary_gcd
    (h : ThreeLoopObligations) : BinaryGcdObligation :=
  outer_loop_implies_binary_gcd h.outer

#print axioms is_one_limbs_spec
#print axioms outer_loop_implies_binary_gcd
#print axioms three_loops_imply_binary_gcd

end Secp256r1.BinaryGcdLoopBoundary
