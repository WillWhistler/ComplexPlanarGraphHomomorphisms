module

public import SymPlGH.Paper.Section14PlusLabRunLeaves
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD
public import SymPlGH.Paper.Section14PlusDiscFamilyTurnHelp

/-!
# The letters of the runs off the colour wires at an outcome of the run (Section 14.10, Lemma 14.47)

At the closed record of an outcome of the run, no letter of the runs of the letters off the colour wires is a colour
letter (`labRun_colAt_run`, from `labRun_colAt_false`), and every such letter is a letter of a leaf of `D⁺`
(`labRun_leafLet_run`, from `Record.labRun_leafLet`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- **No letter of the runs of the letters off the colour wires is a colour letter** (Lemma 14.47), at the closed
record of an outcome of the run. -/
theorem labRun_colAt_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    ∀ y, Record.labRun 𝐂 𝐊 r y → colAt 𝐂 r.program (leavesFrom (Record.plusD 𝐂 𝐊 r) 0) y = false := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  exact labRun_colAt_false (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hinv.typed hplus.covered hlt ⟨hs, ht⟩ hcl
    hplus.runs (flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program)

/-- **Every letter of the runs of the letters off the colour wires is a letter of a leaf of `D⁺`** (Lemma 14.47), at
the closed record of an outcome of the run. -/
theorem labRun_leafLet_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    ∀ y, Record.labRun 𝐂 𝐊 r y → LeafLet ((𝐂).plusProgram r.program) (Record.plusD 𝐂 𝐊 r) 0 y := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  exact Record.labRun_leafLet (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hplus.covered hcl
    hplus.runs (flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program)

end SymPlGH.Paper.Section14Record
