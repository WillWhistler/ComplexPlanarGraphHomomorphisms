module

public import SymPlGH.Paper.Section14PlusFoldQueryPrograms
public import SymPlGH.Paper.Section14RecordPlusPrintedConcrete

/-!
# The program of the expansion of the record of the outcome (Lemma 14.36)

The word program of the expansion `D⁺` of the record of the outcome of the run (the flattened program of the record
with the leaves, the duals and the concatenations of the catalogue) is printed by a program on the inputs
(`plusDiscWsP`, `plusDiscWsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}


/-- **The word program of the expansion of the record of the outcome**, as a program on the inputs. -/
def plusDiscWsP (S : Section14Concrete X Cp) : Program (Input D) WordProgram (InputBits D) (listBitEncoding wordNodeBits) :=
  (plusWsRP (concreteCat X) (datumWlP X)).comp (plusRecP X S)

/-- **At every outcome the program prints the word program of the expansion of its record.** -/
theorem plusDiscWsP_run (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusDiscWsP X S).run x = (concreteCat X).plusProgram r.program := by
  rw [plusDiscWsP, Program.comp_run, plusRecP_run X S h]
  exact plusWsRP_run (concreteCat X) (routeBlocks X).wl (datumWlP X) r
    (Section14Concrete.flatLetterP_run (X := X)) (S.flat_eq r.program)

end SymPlGH.Paper.Section14Record
