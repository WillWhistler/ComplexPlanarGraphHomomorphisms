module

public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The decoder legs of the owners of the route end on rail letters

Lemmas 14.34 and 14.37: the last output letter of the coupon of a decoder triple of an owner of
the respelled terminal state of the route is the reader letter of the last letter of its target word, a rail letter
(`routeDecoder_lastRail`), so it is summed (`routeOwner_decoderSummed`; the premise `hdec` of `routeOwner_flowS`).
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

/-- The suffix of a list after all but its last entry is its last entry. -/
theorem drop_length_dropLast_of_getLast? {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) :
    l.drop l.dropLast.length = [a] := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

/-- **The last output letter of the coupon of a decoder triple of an owner of the route is summed**
(Lemmas 14.34 and 14.37): it is the reader letter of the last letter of the target word of the triple, a rail letter. -/
theorem routeOwner_decoderSummed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, ∀ k r',
      (routeTableSide X).NT.occOf c.1 (((routeDeco X p).words (respellState p)).word
          ((routeDeco X p).raOf (respellState p) c.2.1))
        (((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) c.2.2)) = some k →
      decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) c.1
          ((routeDeco X p).raOf (respellState p) c.2.2) k = some r' →
        ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length,
          RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = true := by
  intro v hv r hr c hc k r' _ hb a ha
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨hd, c', y, hw, -, hlastOut⟩ := decoderLeg_spec hb
  have hd1 := drop_length_dropLast_of_getLast? hlastOut
  have ha' : a = (routeTableSide X).NT.readLetter y := by
    have h2 : a ∈ [(routeTableSide X).NT.readLetter y] := hd1 ▸ ha
    exact List.mem_singleton.mp h2
  subst ha'
  have hword := routeDeco_word X hv hr (recipeTriples_addresses r c hc).2
  rw [hword] at hw
  have hlast := routeDecoder_lastRail X typed' v hv r hr c hc hd
  have hy' : Expr.letterOf (respellState p).1.1 (c.2.2, ((respellState p).1.1.word c.2.2).length - 1) = y := by
    show ((respellState p).1.1.word c.2.2).getD _ (0, false) = y
    rw [hw]
    simp
  rw [hy'] at hlast
  exact decide_eq_true (routeRailIn X (routeTyping X) y hlast)

end Route

end SymPlGH.Record.Direct
