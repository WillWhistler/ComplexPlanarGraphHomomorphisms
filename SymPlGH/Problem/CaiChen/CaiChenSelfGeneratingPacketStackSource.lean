module

public import SymPlGH.Problem.CaiChen.CaiChenSelfGeneratingPacketStackCapped
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid public program for a self-generating packet stack

The public input is the checked CSP and a requested suffix level.
The program prints an original-source unary cap and at most that
many unit markers, starts from the empty packet stack, runs the
fixed capped step, and returns the physical packet stack. The
step remains the explicit construction resource.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev SourceStackState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  CheckedRawCSP L × OriginalMarginalPacketStack P L

noncomputable abbrev sourceStackStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)

/-- One fixed standard-TM2 program from the checked original CSP
and a runtime requested level to a physical packet stack. Its cap
is generated from the original source word, and the marker printer
cannot emit more markers than that unary cap. -/
noncomputable def selfGeneratingPacketStackSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program (SourceStackState P L)
      (OriginalMarginalPacketStack P L)
      (sourceStackStateEncoding P L)
      (originalMarginalPacketStackEncoding P L))
    (reset : SourceStackState P L)
    (constant exponent : ℕ) :
    Program (CheckedRawCSP L × ℕ)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalPacketStackEncoding P L) := by
  let CSP := checkedRawCSPBitEncoding L
  let Level := natBitEncoding
  let Stack := originalMarginalPacketStackEncoding P L
  let State := sourceStackStateEncoding P L
  let In := prodBitEncoding CSP Level
  let input : Program _ (CheckedRawCSP L) In CSP :=
    projectFirst CSP Level
  let level : Program _ ℕ In Level :=
    projectSecond CSP Level
  let empty : Program _ (OriginalMarginalPacketStack P L)
      In Stack := SymPlGH.Complexity.Structured.constant In Stack []
  let state := input.fanout empty
  let cap : Program _ ℕ In unaryNatBitEncoding :=
    (physicalMonomialBudget CSP constant exponent).comp input
  let unit : Program _ Unit In unitBitEncoding :=
    SymPlGH.Complexity.Structured.constant In unitBitEncoding ()
  let markers :=
    (boundedReplicateValue unitBitEncoding).comp
      (unit.fanout (level.fanout cap))
  let capped :=
    (selfGeneratingPacketStackCappedFold P L next reset).comp
      ((cap.fanout state).fanout markers)
  let outputState :=
    (projectSecond unaryNatBitEncoding State).comp capped
  exact (projectSecond CSP Stack).comp outputState

/-- The source program runs the capped stack fold with cap `constant * (S + 1) ^ exponent` from the
    empty stack for `min level cap` steps and returns the stack, where `S` is the encoded size of
    the input. -/
@[simp] theorem selfGeneratingPacketStackSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program (SourceStackState P L)
      (OriginalMarginalPacketStack P L)
      (sourceStackStateEncoding P L)
      (originalMarginalPacketStackEncoding P L))
    (reset : SourceStackState P L)
    (constant exponent : ℕ)
    (input : CheckedRawCSP L) (level : ℕ) :
    (selfGeneratingPacketStackSourceProgram P L next reset
      constant exponent).run (input, level) =
    ((selfGeneratingPacketStackCappedFold P L next reset).run
      ((constant *
        ((checkedRawCSPBitEncoding L).size input + 1) ^
          exponent, (input, [])),
        List.replicate
          (min level
            (constant *
              ((checkedRawCSPBitEncoding L).size input + 1) ^
                exponent)) ())).2.2 := by
  change ((selfGeneratingPacketStackCappedFold P L next reset).run
    (((physicalMonomialBudget (checkedRawCSPBitEncoding L)
      constant exponent).run input, (input, [])),
      (boundedReplicateValue unitBitEncoding).run
        ((), (level,
          (physicalMonomialBudget (checkedRawCSPBitEncoding L)
            constant exponent).run input)))).2.2 = _
  rw [physicalMonomialBudget_run,
    boundedReplicateValue_run]

/-- The entire source-paid state cap is bounded by one fixed
monomial in the original checked CSP word length. -/
theorem selfGeneratingPacketStackStateBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun sourceBits =>
        selfGeneratingPacketStackStateBudget P L sourceBits)
      (fun sourceBits => sourceBits) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  unfold selfGeneratingPacketStackStateBudget
  exact (((PolynomiallyBoundedBy.const 2).mul hsource).add
    (PolynomiallyBoundedBy.const 1)).add
      (uniformSourcePaidPacketStackBitBudget_poly P L)

end SymPlGH.Problem.CaiChen
