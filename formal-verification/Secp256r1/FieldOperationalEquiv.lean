import Secp256r1.ImplementationProof

/-!
# A field whose operations execute the translated Rust entry points

`CanonicalField.Rep` already carries a Mathlib field transported from
`ZMod P`.  This module wraps that carrier in a new type and defines its core
operations by matching on the actual Aeneas-generated verification functions.
The failure branches use a fixed zero fallback.  The unconditional
`ImplementationProof.rustRefinesField` theorem proves that those branches are
unreachable on canonical inputs and transfers the field laws.
-/

open Aeneas Aeneas.Std Result

namespace Secp256r1.FieldOperationalEquiv

open FieldQuotient CanonicalField

noncomputable section

/-- A distinct carrier whose stored value is a canonical Rust
`FieldElement`. -/
@[ext]
structure OperationalRep where
  rep : Rep

/-- Forget the operational wrapper. -/
def equivRep : OperationalRep ≃ Rep where
  toFun := OperationalRep.rep
  invFun := OperationalRep.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

theorem rep_injective : Function.Injective OperationalRep.rep :=
  equivRep.injective

/-- Extract a successful generated field result.  Failure and divergence use
the fixed raw zero fallback; refinement proves they are unreachable below. -/
def rawOfResult : Result RawFieldElement → RawFieldElement
  | ok out => out
  | fail _ | div => field.FieldElement.ZERO

/-- Extract Rust inversion's `Some` result.  Its `None`, failure, and
divergence branches all implement Mathlib's total inverse at zero. -/
def rawOfInvertResult : Result (Option RawFieldElement) → RawFieldElement
  | ok (some out) => out
  | ok none | fail _ | div => field.FieldElement.ZERO

theorem rawZero_canonical : IsCanonical field.FieldElement.ZERO := by
  rw [IsCanonical, FieldQuotient.rawNat_ZERO]
  norm_num [P]

/-! ## Core operations, defined by generated execution -/

def operationalZeroRep : Rep :=
  ⟨rawOfResult field.verification_zero, by
    rw [ImplementationProof.rustRefinesField.zero]
    exact (0 : Rep).2⟩

def operationalOneRep : Rep :=
  ⟨rawOfResult field.verification_one, by
    rw [ImplementationProof.rustRefinesField.one]
    exact (1 : Rep).2⟩

def operationalAddRep (x y : Rep) : Rep :=
  ⟨rawOfResult (field.verification_add x.1 y.1), by
    rw [ImplementationProof.rustRefinesField.add x y]
    exact (x + y).2⟩

def operationalSubRep (x y : Rep) : Rep :=
  ⟨rawOfResult (field.verification_sub x.1 y.1), by
    rw [ImplementationProof.rustRefinesField.sub x y]
    exact (x - y).2⟩

def operationalMulRep (x y : Rep) : Rep :=
  ⟨rawOfResult (field.verification_mul x.1 y.1), by
    rw [ImplementationProof.rustRefinesField.mul x y]
    exact (x * y).2⟩

def operationalNegRep (x : Rep) : Rep :=
  ⟨rawOfResult (field.verification_neg x.1), by
    rw [ImplementationProof.rustRefinesField.neg x]
    exact (-x).2⟩

def operationalInvRep (x : Rep) : Rep :=
  ⟨rawOfInvertResult (field.verification_invert x.1), by
    by_cases hx : x = 0
    · subst x
      rw [ImplementationProof.rustRefinesField.invert_zero]
      exact rawZero_canonical
    · rw [ImplementationProof.rustRefinesField.invert_nonzero x hx]
      exact (x⁻¹).2⟩

theorem operationalZeroRep_eq : operationalZeroRep = 0 := by
  apply Subtype.ext
  change rawOfResult field.verification_zero = (0 : Rep).1
  rw [ImplementationProof.rustRefinesField.zero]
  rfl

theorem operationalOneRep_eq : operationalOneRep = 1 := by
  apply Subtype.ext
  change rawOfResult field.verification_one = (1 : Rep).1
  rw [ImplementationProof.rustRefinesField.one]
  rfl

theorem operationalAddRep_eq (x y : Rep) : operationalAddRep x y = x + y := by
  apply Subtype.ext
  change rawOfResult (field.verification_add x.1 y.1) = (x + y).1
  rw [ImplementationProof.rustRefinesField.add x y]
  rfl

theorem operationalSubRep_eq (x y : Rep) : operationalSubRep x y = x - y := by
  apply Subtype.ext
  change rawOfResult (field.verification_sub x.1 y.1) = (x - y).1
  rw [ImplementationProof.rustRefinesField.sub x y]
  rfl

theorem operationalMulRep_eq (x y : Rep) : operationalMulRep x y = x * y := by
  apply Subtype.ext
  change rawOfResult (field.verification_mul x.1 y.1) = (x * y).1
  rw [ImplementationProof.rustRefinesField.mul x y]
  rfl

theorem operationalNegRep_eq (x : Rep) : operationalNegRep x = -x := by
  apply Subtype.ext
  change rawOfResult (field.verification_neg x.1) = (-x).1
  rw [ImplementationProof.rustRefinesField.neg x]
  rfl

theorem operationalInvRep_eq (x : Rep) : operationalInvRep x = x⁻¹ := by
  by_cases hx : x = 0
  · subst x
    rw [inv_zero]
    apply decodeRep_injective
    change decodeRaw (rawOfInvertResult
      (field.verification_invert (0 : Rep).1)) = decodeRep 0
    rw [ImplementationProof.rustRefinesField.invert_zero]
    change decodeRaw field.FieldElement.ZERO = decodeRep 0
    rw [FieldQuotient.decodeRaw_ZERO, decodeRep_zero]
  · apply Subtype.ext
    change rawOfInvertResult (field.verification_invert x.1) = (x⁻¹).1
    rw [ImplementationProof.rustRefinesField.invert_nonzero x hx]
    rfl

noncomputable instance instZero : Zero OperationalRep :=
  ⟨⟨operationalZeroRep⟩⟩

noncomputable instance instOne : One OperationalRep :=
  ⟨⟨operationalOneRep⟩⟩

noncomputable instance instAdd : Add OperationalRep :=
  ⟨fun x y => ⟨operationalAddRep x.rep y.rep⟩⟩

noncomputable instance instSub : Sub OperationalRep :=
  ⟨fun x y => ⟨operationalSubRep x.rep y.rep⟩⟩

noncomputable instance instMul : Mul OperationalRep :=
  ⟨fun x y => ⟨operationalMulRep x.rep y.rep⟩⟩

noncomputable instance instNeg : Neg OperationalRep :=
  ⟨fun x => ⟨operationalNegRep x.rep⟩⟩

noncomputable instance instInv : Inv OperationalRep :=
  ⟨fun x => ⟨operationalInvRep x.rep⟩⟩

@[simp] theorem rep_zero : (0 : OperationalRep).rep = 0 :=
  operationalZeroRep_eq

@[simp] theorem rep_one : (1 : OperationalRep).rep = 1 :=
  operationalOneRep_eq

@[simp] theorem rep_add (x y : OperationalRep) : (x + y).rep = x.rep + y.rep :=
  operationalAddRep_eq x.rep y.rep

@[simp] theorem rep_sub (x y : OperationalRep) : (x - y).rep = x.rep - y.rep :=
  operationalSubRep_eq x.rep y.rep

@[simp] theorem rep_mul (x y : OperationalRep) : (x * y).rep = x.rep * y.rep :=
  operationalMulRep_eq x.rep y.rep

@[simp] theorem rep_neg (x : OperationalRep) : (-x).rep = -x.rep :=
  operationalNegRep_eq x.rep

@[simp] theorem rep_inv (x : OperationalRep) : x⁻¹.rep = x.rep⁻¹ :=
  operationalInvRep_eq x.rep

/-! Secondary operations are transported through the wrapper.  The seven
core operations above remain the fixed match-on-generated-evaluator
definitions. -/

noncomputable instance instDiv : Div OperationalRep := equivRep.div
noncomputable instance instNatSMul : SMul ℕ OperationalRep := Equiv.smul ℕ equivRep
noncomputable instance instIntSMul : SMul ℤ OperationalRep := Equiv.smul ℤ equivRep
noncomputable instance instNNRatSMul : SMul ℚ≥0 OperationalRep := Equiv.smul ℚ≥0 equivRep
noncomputable instance instRatSMul : SMul ℚ OperationalRep := Equiv.smul ℚ equivRep
noncomputable instance instNatPow : Pow OperationalRep ℕ := Equiv.pow ℕ equivRep
noncomputable instance instIntPow : Pow OperationalRep ℤ := Equiv.pow ℤ equivRep

noncomputable instance instNatCast : NatCast OperationalRep :=
  ⟨fun n => ⟨(n : Rep)⟩⟩

noncomputable instance instIntCast : IntCast OperationalRep :=
  ⟨fun n => ⟨(n : Rep)⟩⟩

noncomputable instance instNNRatCast : NNRatCast OperationalRep := equivRep.nnratCast
noncomputable instance instRatCast : RatCast OperationalRep := equivRep.ratCast

@[simp] theorem rep_div (x y : OperationalRep) : (x / y).rep = x.rep / y.rep := rfl
@[simp] theorem rep_nsmul (n : ℕ) (x : OperationalRep) : (n • x).rep = n • x.rep := rfl
@[simp] theorem rep_zsmul (n : ℤ) (x : OperationalRep) : (n • x).rep = n • x.rep := rfl
@[simp] theorem rep_nnqsmul (q : ℚ≥0) (x : OperationalRep) : (q • x).rep = q • x.rep := rfl
@[simp] theorem rep_qsmul (q : ℚ) (x : OperationalRep) : (q • x).rep = q • x.rep := rfl
@[simp] theorem rep_npow (x : OperationalRep) (n : ℕ) : (x ^ n).rep = x.rep ^ n := rfl
@[simp] theorem rep_zpow (x : OperationalRep) (n : ℤ) : (x ^ n).rep = x.rep ^ n := rfl
@[simp] theorem rep_natCast (n : ℕ) : ((n : OperationalRep).rep) = (n : Rep) := rfl
@[simp] theorem rep_intCast (n : ℤ) : ((n : OperationalRep).rep) = (n : Rep) := rfl
@[simp] theorem rep_nnratCast (q : ℚ≥0) : ((q : OperationalRep).rep) = (q : Rep) := rfl
@[simp] theorem rep_ratCast (q : ℚ) : ((q : OperationalRep).rep) = (q : Rep) := rfl

/-- The field laws are transferred injectively from `Rep`, using the exact
operation equations proved from generated execution. -/
noncomputable instance instField : Field OperationalRep :=
  Function.Injective.field OperationalRep.rep rep_injective
    rep_zero rep_one rep_add rep_mul rep_neg rep_sub rep_inv rep_div
    rep_nsmul rep_zsmul rep_nnqsmul rep_qsmul rep_npow rep_zpow
    rep_natCast rep_intCast rep_nnratCast rep_ratCast

noncomputable instance instFintype : Fintype OperationalRep :=
  Fintype.ofEquiv Rep equivRep.symm

instance instFinite : Finite OperationalRep :=
  Finite.of_equiv Rep equivRep.symm

/-! ## Explicit equivalences -/

/-- Forgetting the wrapper is a ring equivalence; its operations are the
generated operational definitions above. -/
noncomputable def toRepRingEquiv : OperationalRep ≃+* Rep where
  toEquiv := equivRep
  map_add' := rep_add
  map_mul' := rep_mul

/-- Canonical Montgomery decoding as a ring equivalence. -/
noncomputable def repDecodeRingEquiv : Rep ≃+* F where
  toEquiv := CanonicalField.equivZMod
  map_add' := decodeRep_add
  map_mul' := decodeRep_mul

/-- The operational Rust carrier is explicitly ring-equivalent to Mathlib's
prime field `ZMod P`. -/
noncomputable def decodeRingEquiv : OperationalRep ≃+* F :=
  toRepRingEquiv.trans repDecodeRingEquiv

@[simp] theorem decodeRingEquiv_apply (x : OperationalRep) :
    decodeRingEquiv x = decodeRep x.rep := rfl

/-! ## Generated execution equations for the new operations -/

theorem verification_zero_eq_operational :
    field.verification_zero = ok (0 : OperationalRep).rep.1 := by
  simpa only [rep_zero] using ImplementationProof.rustRefinesField.zero

theorem verification_one_eq_operational :
    field.verification_one = ok (1 : OperationalRep).rep.1 := by
  simpa only [rep_one] using ImplementationProof.rustRefinesField.one

theorem verification_add_eq_operational (x y : OperationalRep) :
    field.verification_add x.rep.1 y.rep.1 = ok (x + y).rep.1 := by
  simpa only [rep_add] using ImplementationProof.rustRefinesField.add x.rep y.rep

theorem verification_sub_eq_operational (x y : OperationalRep) :
    field.verification_sub x.rep.1 y.rep.1 = ok (x - y).rep.1 := by
  simpa only [rep_sub] using ImplementationProof.rustRefinesField.sub x.rep y.rep

theorem verification_mul_eq_operational (x y : OperationalRep) :
    field.verification_mul x.rep.1 y.rep.1 = ok (x * y).rep.1 := by
  simpa only [rep_mul] using ImplementationProof.rustRefinesField.mul x.rep y.rep

theorem verification_neg_eq_operational (x : OperationalRep) :
    field.verification_neg x.rep.1 = ok (-x).rep.1 := by
  simpa only [rep_neg] using ImplementationProof.rustRefinesField.neg x.rep

theorem verification_invert_zero_eq_operational :
    field.verification_invert (0 : OperationalRep).rep.1 = ok none := by
  simpa only [rep_zero] using ImplementationProof.rustRefinesField.invert_zero

theorem verification_invert_nonzero_eq_operational
    (x : OperationalRep) (hx : x ≠ 0) :
    field.verification_invert x.rep.1 = ok (some x⁻¹.rep.1) := by
  have hxRep : x.rep ≠ 0 := by
    intro h
    apply hx
    apply rep_injective
    simpa only [rep_zero] using h
  simpa only [rep_inv] using
    ImplementationProof.rustRefinesField.invert_nonzero x.rep hxRep

theorem card_eq_modulus : Fintype.card OperationalRep = P := by
  rw [Fintype.card_congr equivRep, CanonicalField.card_eq_modulus]

/-! ## Axiom audit -/

#print axioms instField
#print axioms decodeRingEquiv
#print axioms verification_add_eq_operational
#print axioms verification_invert_nonzero_eq_operational
#print axioms card_eq_modulus

end


end Secp256r1.FieldOperationalEquiv
