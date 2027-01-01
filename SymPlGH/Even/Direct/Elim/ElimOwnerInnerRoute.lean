module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerVals
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.TerminalThreadIn

/-!
# The segments and the cuts of the owners of the route

Lemmas 14.34 and 14.37 (Lemma 14.34: the decorated letters of a word, one segment per letter).

At the respelled terminal state of the route every segment of a word of an owner is a letter node
(`segs_letterNode_route`), and every cut of a circle inside an owner is a cut of its cap word
(`circleCut_mem_cutsAt_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every cut of a circle inside an owner of the route is a cut of its cap word** (Lemma 14.34): the cuts
of the decorated replay of the route are the cuts of the circles inside the owners of the respelled state. -/
theorem circleCut_mem_cutsAt_route {p : MacroState} {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) :
    ∀ x ∈ Expr.circleCutsOf (respellState p).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) r,
      x.2 ∈ ((routeDeco X p).cutsAt (respellState p) x.1).map Prod.fst := by
  intro x hx
  have hc : x ∈ (routeRecipeDatum X p).cuts := by
    show x ∈ circleCuts _ _ _ (respellState p)
    refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
    simp only [nodeCircleCuts, hr]
    exact hx
  exact mem_derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) hc

/-- **Every segment of a word of an owner of the route is a letter node** (Lemma 14.37, `RecipeLaws.oneLetter`), at the
respelled terminal state under the hypotheses of `routeDeco_laws`. -/
theorem segs_letterNode_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ a ∈ r.addresses, ∀ σ ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a),
      ∃ t, ((routeDeco X p).prog (respellState p)).node σ.1 = .letter t :=
  fun _ ha => oneLetter_terminal (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC).segs _ _ _
    (routeTableSide X).NT hv hr ha

end Route

end SymPlGH.Record.Direct
