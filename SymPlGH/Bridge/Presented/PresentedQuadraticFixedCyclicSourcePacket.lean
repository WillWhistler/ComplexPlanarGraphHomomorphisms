module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicRadicalFlagSource
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedGroupPacketCompositor

/-!
# Generic fixed-cyclic source packet

The affine-quadratic network source supplies three of the four
inputs of the fixed-group evaluator physically: the scalar at the
Smith offset, the radical cardinality, and the radical-character
flag. On infeasible support these fields are zero, zero, and false.
On a root-table rejection the count is zero and the flag is false.

The remaining primary-state family is an explicit source-paid
parameter. Its quotient/orthogonal-primary interpretation is still a
semantic obligation for a complete generic evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedCyclicSourcePacket := natBitEncoding
abbrev NLL_presentedQuadraticFixedCyclicSourcePacket := listBitEncoding (listBitEncoding N_presentedQuadraticFixedCyclicSourcePacket)

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (root : P.K)

/-- Totalize the paid Smith-offset scalar with zero on infeasibility. -/
noncomputable def fixedCyclicQuadraticScalarProgram :
    Program (FixedCyclicQuadraticNetworkWord P) P.K
      (fixedCyclicQuadraticNetworkEncoding P)
      P.bitEncoding := by
  let source := fixedCyclicQuadraticSmithOffsetProgram P modulus
    hpositive
  let select : Program (CosetWord × P.K) P.K
      (prodBitEncoding cosetEncoding P.bitEncoding)
      P.bitEncoding :=
    projectSecond cosetEncoding P.bitEncoding
  exact (optionGetD P.bitEncoding 0).comp
    ((mapOptionProgram select ((0, ([], [])), 0)).comp source)

omit [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K] in
/-- The scalar program computes the scalar from the Smith offset. -/
@[simp] theorem fixedCyclicQuadraticScalarProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticScalarProgram P modulus
      hpositive).run input =
      (((fixedCyclicQuadraticSmithOffsetProgram P modulus
        hpositive).run input).map Prod.snd).getD 0 := by
  change
    (optionGetD P.bitEncoding 0).run
      ((mapOptionProgram
        (projectSecond cosetEncoding P.bitEncoding)
        ((0, ([], [])), 0)).run
          ((fixedCyclicQuadraticSmithOffsetProgram
            P modulus hpositive).run input)) = _
  rw [optionGetD_run, mapOptionProgram_run]
  cases (fixedCyclicQuadraticSmithOffsetProgram P modulus
    hpositive).run input <;> rfl

/-- Totalize both optional layers of the paid radical-card printer. -/
noncomputable def fixedCyclicQuadraticTotalRadicalCardProgram :
    Program (FixedCyclicQuadraticNetworkWord P) ℕ
      (fixedCyclicQuadraticNetworkEncoding P) N_presentedQuadraticFixedCyclicSourcePacket :=
  (optionGetD N_presentedQuadraticFixedCyclicSourcePacket 0).comp
    ((optionGetD (optionBitEncoding N_presentedQuadraticFixedCyclicSourcePacket) none).comp
      (fixedCyclicQuadraticRadicalCardProgram
        P modulus hpositive root))

omit [DecidableEq P.K] in
/-- The total radical cardinality program computes the radical size. -/
@[simp] theorem fixedCyclicQuadraticTotalRadicalCardProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticTotalRadicalCardProgram P modulus
      hpositive root).run input =
      (((fixedCyclicQuadraticRadicalCardProgram P modulus
        hpositive root).run input).getD none).getD 0 := by
  rfl

/-- Totalize the paid radical-character flag with false on either
infeasibility or root rejection. -/
noncomputable def fixedCyclicQuadraticTotalRadicalFlagProgram :
    Program (FixedCyclicQuadraticNetworkWord P) Bool
      (fixedCyclicQuadraticNetworkEncoding P)
      boolBitEncoding :=
  (optionGetD boolBitEncoding false).comp
    ((optionGetD (optionBitEncoding boolBitEncoding) none).comp
      (fixedCyclicQuadraticRadicalFlagProgram
        P modulus hpositive root))

omit [DecidableEq P.K] in
/-- The total radical flag program computes the radical flag. -/
@[simp] theorem fixedCyclicQuadraticTotalRadicalFlagProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticTotalRadicalFlagProgram P modulus
      hpositive root).run input =
      (((fixedCyclicQuadraticRadicalFlagProgram P modulus
        hpositive root).run input).getD none).getD false := by
  rfl

/-- Assemble the genuine source-paid scalar and radical printers with
a separately paid primary-state family. The latter is the one field
not compiled from the generic source. -/
noncomputable def fixedCyclicQuadraticPartialPacket
    (primaryState : (p : modulus.primeFactors) →
      Program (FixedCyclicQuadraticNetworkWord P)
        (List (List ℕ) × List P.K)
        (fixedCyclicQuadraticNetworkEncoding P)
        (prodBitEncoding NLL_presentedQuadraticFixedCyclicSourcePacket (listBitEncoding P.bitEncoding))) :
    FixedGroupQuadraticPacket P
      (FixedCyclicQuadraticNetworkWord P)
      (fixedCyclicQuadraticNetworkEncoding P) modulus where
  scalar := fixedCyclicQuadraticScalarProgram P modulus
    hpositive
  radicalCard := fixedCyclicQuadraticTotalRadicalCardProgram
    P modulus hpositive root
  radicalTrivial := fixedCyclicQuadraticTotalRadicalFlagProgram
    P modulus hpositive root
  primaryState := primaryState

/-- Without support, the partial packet has scalar zero, radical cardinality zero, and a nontrivial
    radical flag. -/
theorem fixedCyclicQuadraticPartialPacket_noSupport
    (primaryState : (p : modulus.primeFactors) →
      Program (FixedCyclicQuadraticNetworkWord P)
        (List (List ℕ) × List P.K)
        (fixedCyclicQuadraticNetworkEncoding P)
        (prodBitEncoding NLL_presentedQuadraticFixedCyclicSourcePacket (listBitEncoding P.bitEncoding)))
    (input : FixedCyclicQuadraticNetworkWord P)
    (hnone : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = none) :
    ((fixedCyclicQuadraticPartialPacket P modulus hpositive
      root primaryState).scalar.run input = 0) ∧
    ((fixedCyclicQuadraticPartialPacket P modulus hpositive
      root primaryState).radicalCard.run input = 0) ∧
    ((fixedCyclicQuadraticPartialPacket P modulus hpositive
      root primaryState).radicalTrivial.run input = false) := by
  have hsmith : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 = none := by
    simpa only [fixedCyclicQuadraticSupportProgram_run]
      using hnone
  have hoffset : (fixedCyclicQuadraticSmithOffsetProgram
      P modulus hpositive).run input = none := by
    rw [fixedCyclicQuadraticSmithOffsetProgram_run,
      hsmith]
    rfl
  have hnumeric : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input = none := by
    rw [fixedCyclicQuadraticSmithNumericGramProgram_run,
      hsmith]
    rfl
  constructor
  · change (fixedCyclicQuadraticScalarProgram P modulus
      hpositive).run input = 0
    rw [fixedCyclicQuadraticScalarProgram_run, hoffset]
    rfl
  constructor
  · change (fixedCyclicQuadraticTotalRadicalCardProgram
      P modulus hpositive root).run input = 0
    rw [fixedCyclicQuadraticTotalRadicalCardProgram_run,
      fixedCyclicQuadraticRadicalCardProgram_run, hnumeric]
    rfl
  · change (fixedCyclicQuadraticTotalRadicalFlagProgram
      P modulus hpositive root).run input = false
    rw [fixedCyclicQuadraticTotalRadicalFlagProgram_run,
      fixedCyclicQuadraticRadicalFlagProgram_run, hnumeric]
    rfl

omit [DecidableEq P.K] in
/-- The paid scalar field is the source scalar times the actual
quadratic phase at the Smith-printed affine offset. -/
theorem fixedCyclicQuadraticPartialPacket_scalar_accepted
    (primaryState : (p : modulus.primeFactors) →
      Program (FixedCyclicQuadraticNetworkWord P)
        (List (List ℕ) × List P.K)
        (fixedCyclicQuadraticNetworkEncoding P)
        (prodBitEncoding NLL_presentedQuadraticFixedCyclicSourcePacket (listBitEncoding P.bitEncoding)))
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset) :
    (fixedCyclicQuadraticPartialPacket P modulus hpositive
      root primaryState).scalar.run input =
        input.2.1 *
          (P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2) := by
  change (fixedCyclicQuadraticScalarProgram P modulus
    hpositive).run input = _
  rw [fixedCyclicQuadraticScalarProgram_run,
    fixedCyclicQuadraticSmithOffsetProgram_run]
  rw [fixedCyclicQuadraticSupportProgram_run] at hsolve
  rw [hsolve]
  rfl

/-- Infeasibility is an exact zero branch of the generic packet
compositor, independent of any primary-state interpretation. -/
theorem fixedCyclicQuadraticPartialPacket_noSupport_value
    (primaryState : (p : modulus.primeFactors) →
      Program (FixedCyclicQuadraticNetworkWord P)
        (List (List ℕ) × List P.K)
        (fixedCyclicQuadraticNetworkEncoding P)
        (prodBitEncoding NLL_presentedQuadraticFixedCyclicSourcePacket (listBitEncoding P.bitEncoding)))
    (primeRoot : (p : modulus.primeFactors) → P.K)
    (bounds : (p : modulus.primeFactors) → List (ℕ × ℕ))
    (input : FixedCyclicQuadraticNetworkWord P)
    (hnone : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = none) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticPartialPacket P modulus
        hpositive root primaryState) primeRoot bounds).run
        input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  have hflag :=
    (fixedCyclicQuadraticPartialPacket_noSupport
      P modulus hpositive root primaryState input hnone).2.2
  rw [fixedGroupQuadraticValueProgram_zero_of_nontrivial
    P (fixedCyclicQuadraticNetworkEncoding P) modulus
    (fixedCyclicQuadraticPartialPacket P modulus
      hpositive root primaryState) primeRoot bounds
    input hflag]
  exact (fixedCyclicQuadraticNetworkValue_zero_of_no_support
    P modulus hpositive input hnone).symm

end SymPlGH.Bridge
