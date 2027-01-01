module

public import SymPlGH.Paper.Section14RecordPlusPrintedExpansions
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsMain
public import SymPlGH.Paper.Section14RecordAssemblyFinalTable

/-!
# The expansion `D⁺` of the outcomes printed by a program at the matrix of the datum (Section 14.10; Lemma 14.37)

At the matrix of the datum the expansions of a record with a marker on every leg and with readers at the starts of
its runs are printed by the programs of the catalogue (`concreteCataloguePrograms`), of the kit (`datumKitPrograms`)
and of the letters of the datum (`datumLetterOfP`); the strings of the letters of the kit are printed by `datumWlP`.
The expansion `D⁺` of the closed record of every outcome of the run, with the decorated program of the walk with read
caps (`Record.plusP0R`), is then a program (`Section14Concrete.plusDecoOutcomeP_run`), and the expansion of the
outcomes is computed in polynomial time (`Section14Concrete.plusDecoProgramWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.UnitEquation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Record.Direct.CompileProg (PB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The expansion of a record with a marker on every leg at the matrix of the datum, as a program.** -/
def Section14Concrete.plusTaggedCP (S : Section14Concrete X Cp) :
    Program Record (CExpr S.pieces.plusData.R.signature) recordData compressBits :=
  plusTaggedP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)

/-- **The expansion `D⁺` of a record with readers at the starts of its runs at the matrix of the datum, as a
program.** -/
def Section14Concrete.plusRunsCP (S : Section14Concrete X Cp) :
    Program Record (CExpr S.pieces.plusData.R.signature) recordData compressBits :=
  plusRunsP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)

/-- The words of the programs of the outcomes are old at the matrix of the datum. -/
theorem Section14Concrete.oldWords_outcomes (S : Section14Concrete X Cp) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) → S.pieces.cat.OldWords r.program :=
  fun _ r _ _ => plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program

/-- **The program prints the expansion with a marker on every leg** of the closed record of every outcome of the
run. -/
theorem Section14Concrete.plusTaggedCP_run (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root)) :
    S.plusTaggedCP.run r = (Record.plusTagged S.pieces.cat S.pieces.K r).2 := by
  obtain ⟨hinv, hf, hl, hcov, hroot⟩ := S.pieces.outcome_printFacts S.tableValue hout
  exact plusTaggedP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) r hinv hf hl
    (S.oldWords_outcomes x r root hout) hcov hroot

/-- **The program prints the expansion `D⁺` with readers at the starts of the runs** of the closed record of every
outcome of the run. -/
theorem Section14Concrete.plusRunsCP_run (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root)) :
    S.plusRunsCP.run r =
      (Record.plusWith S.pieces.cat (Record.runStarts S.pieces.cat S.pieces.K r) S.pieces.K r).2 := by
  obtain ⟨hinv, hf, hl, hcov, hroot⟩ := S.pieces.outcome_printFacts S.tableValue hout
  exact plusRunsP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X) r hinv hf
    hl (S.oldWords_outcomes x r root hout) hcov hroot (concreteLetterOfP_run X)

/-- **The strings of the letters of the kit are printed by a program** at the matrix of the datum. -/
theorem Section14Concrete.flatLetterP_run (a : Letter) :
    (datumWlP X).run a = flatLetter (routeBlocks X).wl a :=
  datumWlP_run X a

/-- The flattened program of the catalogue at the matrix of the datum is that of the strings of the letters. -/
theorem Section14Concrete.flat_eq (S : Section14Concrete X Cp) (ws : WordProgram) :
    S.pieces.cat.flat ws = flatD (routeBlocks X).wl ws :=
  rfl

/-- **The expansion `D⁺` of the outcomes of the run with the decorated program of the walk with read caps at the
matrix of the datum, as a program** on the outcomes. -/
def Section14Concrete.plusDecoOutcomeP (S : Section14Concrete X Cp) :
    Program (Option (Record × ℕ)) (CExpr S.pieces.plusData.R.signature × DecoProgram)
      (optionBitEncoding (prodBitEncoding recordData natBitEncoding)) (prodBitEncoding compressBits decoProgramBits) :=
  S.pieces.plusDecoOutcomeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
    (datumWlP X)

/-- **The program prints the expansion `D⁺` of the closed record of every outcome of the run with the decorated
program of the walk with read caps** (`Record.plusP0R`) at the matrix of the datum. -/
theorem Section14Concrete.plusDecoOutcomeP_run (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root)) :
    S.plusDecoOutcomeP.run (some (r, root)) =
      ((Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2,
        Record.plusP0R S.pieces.cat (routeBlocks X).wl S.pieces.K r) :=
  S.pieces.plusDecoOutcomeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
    (datumWlP X) (routeBlocks X).wl (concreteLetterOfP_run X) (Section14Concrete.flatLetterP_run (X := X))
    S.flat_eq S.tableValue S.oldWords_outcomes hout

/-- **The expansion of the outcomes of the run with its decorated program is computed in polynomial time at the
matrix of the datum** (`PlusDecoProgramWith` at `Record.plus`). -/
theorem Section14Concrete.plusDecoProgramWith (S : Section14Concrete X Cp) :
    PlusDecoProgramWith D S.pieces.plusData Record.plus S.pieces.cat S.pieces.K S.pieces.run recordData :=
  ⟨S.plusDecoOutcomeP, fun _ _ _ hout => by rw [S.plusDecoOutcomeP_run hout]⟩

/-- **The expression of every input with the decorated program of the walk with read caps is computed in polynomial
time at the matrix of the datum**: at every input with an outcome `(r, root)` of the run, the expansion `D⁺` of `r`
with `Record.plusP0R`. -/
theorem Section14Concrete.exists_exprDecoP_plusP0R (S : Section14Concrete X Cp) :
    ∃ exprDecoP : Program (Input D) (CExpr S.pieces.plusData.R.signature × DecoProgram) (InputBits D)
        (prodBitEncoding compressBits decoProgramBits),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        exprDecoP.run x = ((Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2,
          Record.plusP0R S.pieces.cat (routeBlocks X).wl S.pieces.K r) :=
  S.pieces.exists_exprDecoP_plusP0R (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
    (datumLetterOfP X) (datumWlP X) (routeBlocks X).wl (concreteLetterOfP_run X)
    (Section14Concrete.flatLetterP_run (X := X)) S.flat_eq S.tableValue S.oldWords_outcomes

end SymPlGH.Paper.Section14Record
