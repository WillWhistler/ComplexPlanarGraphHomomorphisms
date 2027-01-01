module

public import SymPlGH.Hardness.Ordinary.DiscSeed
public import SymPlGH.Hardness.Ordinary.OuterCrossAtom
public import SymPlGH.Hardness.Ordinary.MomentFormClosed
public import SymPlGH.Hardness.Ordinary.RecordInputsClosed
public import SymPlGH.Hardness.Ordinary.CompilerAssemble
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.Chart.KroneckerFrame
public import SymPlGH.Hardness.Ordinary.Chart.Separation
public import SymPlGH.Hardness.Ordinary.Channel.TopLevel
public import SymPlGH.Hardness.Sorted.CyclesExtractFactor
public import SymPlGH.Hardness.Sorted.CutBinariesProof
public import SymPlGH.Paper.Section32NestedPrintedExact

/-!
# Necessity on ordinary sheets

with,
and Theorems 35.1, 36.5 and 37.6 A nonhard ordinary sheet has
finite raw type (`ordinaryNecessity`). The proof assembles:

* the crossing atom of width two (`crossAtomStatement`) and with it the
  crossed tests of the nested blocks (`crossedTestsStatement`, Lemma 32.7);
* the separated chart, Theorem 35.1 (`separatedChartTheorem`), from the
  factor form (Lemmas 34.3, 34.4, 32.8 and 35.3), the top channel level (Theorem 33.4, with the
  matchgate extraction of Lemma 27.12 and the cut binaries) and the separation
  of the middle blocks (Lemma 35.8);
* the supported form of the moments, Theorem 37.6
  (`Moments.momentFormTheorem_holds`);
* the record bank of the compiler, Lemma 38.5
  (`compilerRecordTheorem`), from the crossed test on the outer code.
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.GHStatement SymPlGH.Drawn SymPlGH.TwoSorted

/-- **The crossing atom of width two** (for Lemma 32.7): the four-cycle
`H, H̄, H, H̄` glued to the base/outer squares reads the crossing of the outer
strands on one class of the base strands. -/
theorem crossAtomStatement : Crossed.CrossAtomStatement :=
  fun _ hH hsym X a e wX wE sat incl _ Ts =>
    ⟨fun k => Outer.crossAtom k,
      fun ce M k reads y => Outer.crossAtom_value hH X ce hsym a e wX wE sat incl Ts M k reads y,
      fun k => Outer.crossAtom_linked k, fun k charge chg => Outer.crossAtom_tallied k charge chg⟩

/-- **The crossed tests of the nested blocks** (Lemma 32.7). -/
theorem crossedTestsStatement : Chart.CrossedTestsStatement :=
  Crossed.crossedTestsStatement_of o_code_test_statement crossAtomStatement

/-- **(Theorem 35.1)**: at a nonhard lift with normalized diagonal and order
at least two, the selected pump has a separated chart. -/
theorem separatedChartTheorem : SeparatedChartTheorem :=
  Chart.separatedChartTheorem_of_three
    (Chart.factorFormTheorem_of_crossed_exact SymPlGH.Paper.NestedPrinted.crossedTestsExact)
    (fun P L hdiag nh => Channel.exists_top_universalAt_exact SymPlGH.Paper.NestedPrinted.crossedTestsExact
      Sorted.Cycles.Extract.matchgateExtraction (fun _ C => Sorted.Cycles.cut_binaries C) P L hdiag nh)
    (fun D hdiag hX tors => Chart.separation_of D hdiag hX tors)

/-- **The record bank on the compiler data** (Lemma 38.5). -/
theorem compilerRecordTheorem : CompilerRecordTheorem :=
  compilerRecordTheorem_printed

/-- **Necessity on ordinary sheets** (Theorem 30.1): a nonhard ordinary sheet has finite raw type. -/
theorem ordinaryNecessity : ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
    ¬ IsTuringHard P → EdgeProblem.FRT (.ordinary P) :=
  ordinaryNecessity_of_records separatedChartTheorem Moments.momentFormTheorem_holds compilerRecordTheorem

end SymPlGH.Hardness.Ordinary
