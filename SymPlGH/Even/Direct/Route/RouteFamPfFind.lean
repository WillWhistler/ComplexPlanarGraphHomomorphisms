module

public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.Route.RouteTurnLetters
public import SymPlGH.Even.Direct.Route.RouteKeyLabels

/-!
# The letter of every label of the decorated replay in the compressed program of the walk

Lemma 14.34: at a typed terminal state of the route with its owner labels and label
components, and at the straight-line program of the keys of the route (`routeKeyWord`), the compressed program of the
walk at an input finds, at the label of every letter node of the decorated replay, the name of that letter node
(`routeFamPf_findSome`, by `routeFindSome_compactProg` and `routeKeyWord_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The compressed program of the walk at an input finds, at the label of every letter node of the decorated
replay, the name of that letter node** (Lemma 14.34; the hypothesis `hfind`): the compressed program at the
straight-line program of the keys of the route (`routeFindSome_compactProg`, `routeKeyWord_ok`). -/
theorem routeFamPf_findSome {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : Ctx → TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ss : Ctx → List CEnd) (rd : Ctx → ℕ → ℕ → List (ℕ × ℕ)) (S : Ctx → KeySLP) (x : Ctx)
    (hT : TerminalState (routeTable X (routeTyping X)) (p x)) (hprobes : ∀ q ∈ (p x).probes, q.Within (p x).1.1.length)
    (typed : (p x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hS : S x = routeKeyWord X (p x)) :
    ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X (p x)).prog (respellState (p x)) →
      (routeFamPf X p hpos TP ss rd S x).findSome? (nodeLetterAt t.2) = some t.1.1 := by
  intro t ht
  unfold routeFamPf
  rw [hS]
  exact routeFindSome_compactProg X hT hprobes typed hlabels hLC (routeKeyWord_ok X hT hprobes typed hlabels) _ t ht

end Route

end CutGraph

end SymPlGH.Record.Direct
