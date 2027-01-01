module

public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteStartsRead
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.RailCap

/-!
# The read caps of the owners at the decorated replay of the route

Lemma 14.37 (the rails are summed and never selected; the genuine cap of a
word of rails reads no slot, the cap of every other word is read).

A pure word that is no word of rails has no letter on the rails (`PureWord.off_of_railWord`). The caps of the owners
of the route are pure (`routeShapes`), and so are those of the respelled owners, so at the respelled terminal state a
cap of an owner whose word in the decorated replay of the route is no word of rails reads only letters, and duals of
letters, off the rails, which are not summed (`routeDecoCap_unsummed`): the clause of the caps of
`CExpr.ReadsUnsummed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

/-- **A pure word that is no word of rails has no letter on the rails.** -/
theorem PureWord.off_of_railWord {rail : Letter → Bool} {w : Word} (h : PureWord rail w)
    (hw : railWord rail w = false) : ∀ a ∈ w, rail a = false := by
  rcases h with h | h
  · cases w with
    | nil => exact fun a ha => absurd ha List.not_mem_nil
    | cons b w =>
        have hr : railWord rail (b :: w) = true := by
          simp only [railWord, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true]
          exact h
        rw [hr] at hw
        cases hw
  · exact h

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A read cap of an owner of the respelled terminal state of the route reads letters that are not summed**
(Lemma 14.37): in the decorated replay of the route the word of a cap of an owner is its word at the state, pure, so
when it is no word of rails its letters and their duals are off the rails. -/
theorem routeDecoCap_unsummed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r,
      railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p) w, false)) = false →
      ∀ a ∈ (WordNode.dualWord (portWordAt ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p) w, false)) ++
        portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) w, false)).map
          (routeCompileX X).letterOf,
        RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false := by
  intro v hv r hr w hw hrw a ha
  have hpure := RouteOwnerShapes.pureCaps_respell hs hT.wellFormed.recipes v hv r hr
  have hwa : w ∈ recipeAddrs (respellState p) := recipeAddrs_of_owner hv hr (Expr.capAddrs_sub r w hw)
  have hword : portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) w, false) =
      (respellState p).1.1.word w := by
    unfold portWordAt
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact words_derivedRa _ _ hwa
  rw [hword] at hrw ha
  have hoff := PureWord.off_of_railWord (Expr.pureCaps_iff.mp hpure w hw) hrw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  refine routeSm_lo_of_rail X (routeTyping X) b ?_
  rcases List.mem_append.mp hb with hb | hb
  · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    rw [routeRail_dual]
    exact hoff c hc
  · exact hoff b hb

end Route

end SymPlGH.Record.Direct
