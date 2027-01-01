module

public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.Cut.CutOriginsLetters

/-!
# The letters at the ends of the cut graph of the route off the rails

See Section 12.

At the respelled terminal state of the route the decorated letter at an end off the rails is off the rails
(`routeCut_endLetter_off`): at the end of an owner letter it is that letter; at a port position it is a letter of the
word of the ribbon of the port, or its dual, and the ribbons are words of old letters. With `routeCut_endLetter_rail`
an end of the cut graph is off the rails exactly when its decorated letter is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The decorated letter at an end of the cut graph of the route off the rails is off the rails** (Lemma 14.34): the
letter of an owner there, off the rails; or a letter of the word of the ribbon of a port, or its dual, old. -/
theorem routeCut_endLetter_off {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ e ∈ endsOf (routeRail X) (respellState p),
      routeRail X (endLetter (routeDeco X p) (respellState p) e).1 = false := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  intro e he
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hr, hx, hrail⟩ := mem_endsOf_own.mp he
      have hxa : x.1 ∈ r.addresses := by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        rw [(Expr.mem_posWord _ ).mp hxa |>.1]
        exact ha
      have hwa : x.1 ∈ recipeAddrs (respellState p) := recipeAddrs_of_owner (vertexAt_mem _ hv) hr hxa
      have hword : (((routeDeco X p).prog (respellState p)).word
          ((routeDeco X p).raOf (respellState p) x.1)).map Prod.fst = (respellState p).1.1.word x.1 := by
        rw [word_eraseDecorated]
        exact words_derivedRa _ _ hwa
      simp only [endLetter, decoWordAt, ↓reduceIte]
      rw [fst_getD_decoWord, hword]
      exact hrail
  | term v k i =>
      obtain ⟨hv, -, hk, hi, -⟩ := mem_endsOf_term.mp he
      set qp := portOf (respellState p) v k with hqp
      have hq : qp.1 ∈ (respellState p).1.ribbonNames :=
        hT'.wellFormed.ports _ (vertexAt_mem _ hv) _ (portOf_mem _ hk)
      set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
      have hw : (((routeDeco X p).prog (respellState p)).word (wrapperAddr (respellState p) qp.1)).map Prod.fst =
          macroWord (respellState p).1 qp.1 := by
        rw [word_eraseDecorated]
        change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr (respellState p))).word
          (wrapperAddr (respellState p) qp.1) = _
        rw [← word_eraseDecorated, word_compressDeco_derived dd _ (wrapperAddr_lt_derivedProg dd _ qp.1),
          word_extends (derivedProg_eq dd _) (wrapperAddr_lt _ qp.1)]
        exact ribbonLetters_of_history hT'.history hq
      have hold : ∀ a ∈ macroWord (respellState p).1 qp.1, routeRail X a = false := fun a ha =>
        routeRail_old X a (hT'.oldLetters _ hq a ha)
      have hoffb : ∀ b : Bool, ∀ a ∈ (decoWordAt ((routeDeco X p).prog (respellState p))
          (wrapperAddr (respellState p) qp.1) b).map Prod.fst, routeRail X a = false := by
        intro b a ha
        cases b with
        | true =>
            simp only [decoWordAt, ↓reduceIte] at ha
            rw [hw] at ha
            exact hold a ha
        | false =>
            rw [letters_decoWordAt_false] at ha
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
            rw [routeRail_dual]
            have hu' : u.1 ∈ (((routeDeco X p).prog (respellState p)).word (wrapperAddr (respellState p) qp.1)).map
                Prod.fst := List.mem_map_of_mem (by simpa [decoWordAt] using hu)
            rw [hw] at hu'
            exact hold _ hu'
      have hlen : i < (decoWordAt ((routeDeco X p).prog (respellState p)) (wrapperAddr (respellState p) qp.1)
          (!qp.2)).length := by
        have h1 : ((decoWordAt ((routeDeco X p).prog (respellState p)) (wrapperAddr (respellState p) qp.1)
            (!qp.2)).map Prod.fst).length = portLen (respellState p) qp := by
          cases qp.2
          · simp only [Bool.not_false, decoWordAt, ↓reduceIte]
            rw [hw]
            rfl
          · simp only [Bool.not_true]
            rw [letters_decoWordAt_false, List.length_reverse, List.length_map]
            simp only [decoWordAt, ↓reduceIte]
            rw [← List.length_map (f := Prod.fst), hw]
            rfl
        rw [List.length_map] at h1
        rw [h1]
        exact hi
      change routeRail X ((decoWordAt ((routeDeco X p).prog (respellState p)) (wrapperAddr (respellState p) qp.1)
        (!qp.2)).getD i ((0, false), (0, 0), [])).1 = false
      rw [List.getD_eq_getElem _ _ hlen]
      exact hoffb _ _ (List.mem_map_of_mem (List.getElem_mem hlen))

end Route

end CutGraph

end SymPlGH.Record.Direct
