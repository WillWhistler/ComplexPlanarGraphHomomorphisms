module

public import SymPlGH.Paper.Section14PlusOneStartLabel
public import SymPlGH.Paper.Section14PlusOneStartArc

/-!
# One label per run of the text, at its start (Lemma 14.36)

At a closed record of the run of Lemma 14.23 whose text closes, `PlusOneStart` holds at its text
(`plusOneStart_holds`): two readers joined by chains to carriers of one turn coordinate are one reader
(`plusOneStart_runs`), and the letter of every reader is reached by a chain from a letter of one dart
(`Record.oneStart_arc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

/-- **One label per run, at its start** (Lemma 14.36): at a closed record of the run whose text closes, `PlusOneStart`
holds at its text. -/
theorem plusOneStart_holds {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (hE : ∃ E ps, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) :
    PlusOneStart X (runWs X Cp r) (runText X Cp r) := by
  refine ⟨plusOneStart_runs X S h hE, fun x₀ v hv => ?_⟩
  obtain ⟨-, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  exact Record.oneStart_arc (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hplus.covered hv

end SymPlGH.Paper.Section14Record
