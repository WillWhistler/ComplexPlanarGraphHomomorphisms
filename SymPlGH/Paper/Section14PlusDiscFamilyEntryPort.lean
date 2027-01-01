module

public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14PlusKeyPortBound
public import SymPlGH.Paper.Section14PlusCapPruned
public import SymPlGH.Paper.Section14PlusDiscFamilyDetTree

/-! The pruned disc family on the closed record of the run (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod


variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- Every port used by the program at an outcome is bounded uniformly in the input. -/
theorem discEntryPort_le (leaf : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)) → Bool)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {Δ} (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    (e) (he : e ∈ discPrunedFamily leaf Δ) : e.1.port.length ≤ plusPortBound X := by
  have hp := (p2_run_facts H h hΔ).2.2.2.1.ports e (mem_family_of_mem_discPruned leaf Δ e he)
  exact portWires_length_le X hp

/-- Decide the old-name test on both orientations of a letter. -/
def discOldLetterP : Program Letter Bool PB BB :=
  (memNatProgram 𝐂.oldNames).comp (projectFirst NB BB)

theorem discOldLetterP_run (a : Letter) :
    (discOldLetterP X).run a = decide (a.1 ∈ 𝐂.oldNames) := by
  rw [discOldLetterP, Program.comp_run, memNatProgram_run]
  rfl

end SymPlGH.Paper.Section14Record
