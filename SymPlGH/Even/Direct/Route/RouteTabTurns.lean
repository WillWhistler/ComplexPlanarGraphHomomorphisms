module

public import SymPlGH.Even.Direct.Route.RouteTabOK
public import SymPlGH.Even.Direct.Elim.ElimOwnerInv

/-!
# The oracle values of the nodes of the route reference one letter at a time

Lemma 14.37: every segment of a recipe word is one letter.

At the respelled terminal state of the route every segment of a recipe word of an owner is one letter and the target
of every transport has a segment, so the values of the tables of the owners and every oracle value of an owner
reference segments of one letter (`oneLetterRefs_routeTabVOf`, `oneLetterRefs_passTurns`); the coupon nodes have no
oracle value. So the values at the tables of the instrumented elimination of the decorated replay of the route have
references of at most one letter (`routeTabOK_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The values at the tables of the elimination of the route have references of at most one letter**
(Lemmas 14.34 and 14.37): at the respelled terminal state, under the hypotheses of `routeDeco_laws`. -/
theorem routeTabOK_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    TabOK ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) := by
  have laws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  refine routeTabOK_decoFinalW X hT hpos fun v hv t ht => ?_
  rcases hv1 : v.1 with l | recipe
  · simp [nodeTurnsOf, hv1] at ht
  · simp only [nodeTurnsOf, hv1] at ht
    refine oneLetterRefs_passTurns _ _ _ _ _ _ _ _ _ _ recipe 0 0 [] (fun a ha s hs => ?_)
      (fun c hc _ msIn msOut V hV => ?_) t ht
    · obtain ⟨u, hu⟩ := hone v hv recipe hv1 a ha s hs
      exact (len_letter hu).le
    · obtain ⟨-, ht2⟩ := recipeTriples_addresses recipe c hc
      refine oneLetterRefs_routeTabVOf _ hpos _ _ _ _ _ _ _ _ _ _ _ msIn msOut V
        (fun s hs => ?_) (fun htl => ?_) hV
      · obtain ⟨u, hu⟩ := hone v hv recipe hv1 c.2.2 ht2 s hs
        exact (len_letter hu).le
      · obtain ⟨Xs, μ, ν, -, hb⟩ := laws.transports v hv recipe hv1 c hc htl
        rw [hb]
        exact List.cons_ne_nil _ _

end Route

end SymPlGH.Record.Direct
