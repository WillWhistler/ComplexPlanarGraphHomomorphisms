module

public import SymPlGH.Paper.Section15FullFormsAuditExpansionDatum

/-!
# Lemma 15.7 at every period

**Lemma 15.7 (the expansion)**, for a cyclic presentation of every two-power entry period `2^s`, `s ≥ 0`, in its own
field with the root `√n`: the value of every plane instance is `√n^{|E|}` times the value of a closed plane expression
over one finite set of tensors (the datum of the expansion, `cyclicDatum`, with the normalised edge `C̃ = C/√n` on its
edge coupons, and the copying calculus of each side), and a polynomial-time program prints that expression from the
instance (`lemma_15_7_full_every_period`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryPeriod

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp}

/-- **Lemma 15.7 at every entry period.** -/
theorem lemma_15_7_full_at {period : ℕ} [NeZero period] (C : FramedCyclicPresentation D period) :
    C.field.complexEmbedding C.root = (Real.sqrt (p : ℝ) : ℂ) ∧
    (plainFrame C).root = C.root ∧ (cyclicTable C).invRoot = C.root⁻¹ ∧ (cyclicTable C).Laws C.root ∧
    ∃ expr : InstanceAt (plainFrame C) → List (PieceAt (plainFrame C)),
      (∀ x, instanceValueAt (plainFrame C) x =
        (plainFrame C).root ^ instanceEdgesAt (plainFrame C) x * juxtValueAt (plainFrame C) (expr x)) ∧
      ∃ program : Program (InstanceAt (plainFrame C)) (List (ℕ × List ExprToken)) (instanceBitsAt (plainFrame C))
          printedBitsAt,
        ∀ x, program.run x = (expr x).map (pieceTokensAt (plainFrame C)) :=
  ⟨C.readRoot, rfl, rfl, cyclicTable_laws C, instancePiecesAt (plainFrame C),
    instanceValue_eq_juxtValueAt (plainFrame C),
    expansionProgramAt (plainFrame C) (plainPrinter C), expansionProgram_runAt (plainFrame C) (plainPrinter C)
      (plainPrinter_run C)⟩

/-- **Lemma 15.7 (the expansion)**, for a cyclic presentation of every two-power entry period `2^s`, `s ≥ 0`, read in
its field with `√n` its root: the edge coupons of the datum of the expansion carry `C̃ = C/√n` (the laws of its
expansion table, with inverse root `1/√n`), and there are an expression of every plane instance, a juxtaposition of
closed plane expressions over the datum and over the copying calculus of each side, whose value times `√n^{|E|}` is
the value of the instance, and a polynomial-time program printing it from the instance. -/
theorem lemma_15_7_full_every_period {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) :
    C.field.complexEmbedding C.root = (Real.sqrt (p : ℝ) : ℂ) ∧
    (plainFrame C).root = C.root ∧ (cyclicTable C).invRoot = C.root⁻¹ ∧ (cyclicTable C).Laws C.root ∧
    ∃ expr : InstanceAt (plainFrame C) → List (PieceAt (plainFrame C)),
      (∀ x, instanceValueAt (plainFrame C) x =
        (plainFrame C).root ^ instanceEdgesAt (plainFrame C) x * juxtValueAt (plainFrame C) (expr x)) ∧
      ∃ program : Program (InstanceAt (plainFrame C)) (List (ℕ × List ExprToken)) (instanceBitsAt (plainFrame C))
          printedBitsAt,
        ∀ x, program.run x = (expr x).map (pieceTokensAt (plainFrame C)) :=
  lemma_15_7_full_at C

/-- **Lemma 15.7 (the expansion).** The printed statement: `SymPlGH.Paper.OddWeightEveryPeriod.lemma_15_7_full_every_period`. -/
alias _root_.SymPlGH.Paper.OddWeightEveryInstance.expansion_everyInstance := SymPlGH.Paper.OddWeightEveryPeriod.lemma_15_7_full_every_period

end SymPlGH.Paper.OddWeightEveryPeriod
