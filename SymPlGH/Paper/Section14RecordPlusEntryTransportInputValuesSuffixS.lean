module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesSuffix
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesHit

/-!
# The letter-wise values of the input reference of a transport along chains with share steps (Section 14.10,
Lemma 14.47; proof of Lemma 14.23)

As `srcChains_inSuffix`, with chains of letters with share steps (`srcChainsS_inSuffix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Chains

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The letter-wise values of the input reference of a transport from three families of chains** (Lemma
14.47): the letters of `x` joined to the source letters `(o, k)` through the value of `a + 1` when `x` has not
one letter, the fresh letter of `Y` joined to `(o, 0)` through the value of `a + 1` when it has, and the fresh letter
of the current joined to `(o, |Y|)` through the value of `a + 3`. -/
theorem srcChainsS_inSuffix (wsI : WordProgram) (trL : ℕ) (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature)
    (y : List (Fin d)) {u o : ℕ} {s t : ℕ × Bool} {x x' : ℕ}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) (hs : wsI.getD s.1 .empty = .cat x x')
    (hx : x < P.length) (hPx : (P.word x).map Prod.fst = wsI.word x) (m : ℕ)
    (hY : (wsI.word x).length ≠ 1 → ∀ k (hk : k < (P.word x).length), ∃ x₀,
      (x₀, ((P.word x)[k]).2.1.1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, k)
        (listHom hτ.act hτ.mul (pv m * (pv (P.length + 5 * u + 1) * decoPairU hτ.act hτ.mul pv (P.word x)[k]))))
    (hY1 : (wsI.word x).length = 1 → ∃ x₀, (x₀, (lab u o 0).1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, 0)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 1))))
    (hM : ∃ x₀, (x₀, (lab u o (wsI.word x).length).1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, (wsI.word x).length)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 3)))) :
    SrcChainsS hτ code X ws passes (P ++ inSuffix wsI trL P.length lab c) pv sm letterCup tabTurns c y o (P.length + 5 * u + 4) m := by
  intro k hk
  have hW := word_inSuffix_cat_deco P lab c he hs hx
  have hPl : (P.word x).length = (wsI.word x).length := by rw [← hPx, List.length_map]
  have hl := length_inRefWord (ws := wsI) P (P.length + 5 * u) x x' (lab u o) hPx
  have hk' : k < (inRefWord P wsI (P.length + 5 * u) x x' (lab u o)).length := by
    have := hk; rw [hW] at this; exact this
  have hget : ((P ++ inSuffix wsI trL P.length lab c).word (P.length + 5 * u + 4))[k] =
      (inRefWord P wsI (P.length + 5 * u) x x' (lab u o))[k] := by
    simp only [hW]
  rw [hget]
  by_cases hkY : k < (wsI.word x).length
  · by_cases h1 : (wsI.word x).length = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      have e : (inRefWord P wsI (P.length + 5 * u) x x' (lab u o))[0]'hk' =
          ((wsI.word x).headD (0, false), lab u o 0, [P.length + 5 * u + 1]) := by
        simp [inRefWord, h1]
      rw [e]
      obtain ⟨x₀, hv, hc⟩ := hY1 h1
      refine ⟨x₀, hv, ?_⟩
      simpa [decoPairU] using hc
    · have hkP : k < (P.word x).length := by omega
      have e : (inRefWord P wsI (P.length + 5 * u) x x' (lab u o))[k]'hk' =
          DecoLetter.decorate (P.length + 5 * u + 1) (P.word x)[k] := by
        simp only [inRefWord, h1, ite_false]
        rw [List.getElem_append_left (by simpa using hkP)]
        simp
      rw [e]
      obtain ⟨x₀, hv, hc⟩ := hY h1 k hkP
      refine ⟨x₀, hv, ?_⟩
      simpa [decoPairU, DecoLetter.decorate] using hc
  · have hkM : k = (wsI.word x).length := by omega
    subst hkM
    have e : (inRefWord P wsI (P.length + 5 * u) x x' (lab u o))[(wsI.word x).length]'hk' =
        ((wsI.word x').headD (0, false), lab u o (wsI.word x).length, [P.length + 5 * u + 3]) := by
      unfold inRefWord
      by_cases h1 : (wsI.word x).length = 1
      · simp only [h1, ite_true]
        simp
      · simp only [h1, ite_false]
        rw [List.getElem_append_right (by simp [hPl])]
        simp [hPl]
    rw [e]
    obtain ⟨x₀, hv, hc⟩ := hM
    refine ⟨x₀, hv, ?_⟩
    simpa [decoPairU] using hc


/-- **The letter-wise values of the input reference of a transport, split at a one-letter travelling word**: when it
is a name (`nm`, the port of a flattened node) the fresh letter carries the label of the letter of `x` and its chain
follows the value of `a + 1`; otherwise (a fresh start of a run) the chain to `(o, 0)` follows the value of `a + 1`. -/
theorem srcChainsS_inSuffix_split (wsI : WordProgram) (trL : ℕ) (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature)
    (y : List (Fin d)) {u o : ℕ} {s t : ℕ × Bool} {x x' : ℕ}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) (hs : wsI.getD s.1 .empty = .cat x x')
    (hx : x < P.length) (hPx : (P.word x).map Prod.fst = wsI.word x) (m : ℕ) (nm : Prop)
    (hY : (wsI.word x).length ≠ 1 → ∀ k (hk : k < (P.word x).length), ∃ x₀,
      (x₀, ((P.word x)[k]).2.1.1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, k)
        (listHom hτ.act hτ.mul (pv m * (pv (P.length + 5 * u + 1) * decoPairU hτ.act hτ.mul pv (P.word x)[k]))))
    (hY1n : (wsI.word x).length = 1 → nm → ∀ hk : 0 < (P.word x).length,
      lab u o 0 = ((P.word x)[0]'hk).2.1 ∧ ∃ x₀, (x₀, ((P.word x)[0]'hk).2.1.1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, 0)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 1))))
    (hY1s : (wsI.word x).length = 1 → ¬nm → ∃ x₀, (x₀, (lab u o 0).1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, 0)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 1))))
    (hM : ∃ x₀, (x₀, (lab u o (wsI.word x).length).1) ∈ varLetters c 0 0 ∧
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x₀ (o, (wsI.word x).length)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 3)))) :
    SrcChainsS hτ code X ws passes (P ++ inSuffix wsI trL P.length lab c) pv sm letterCup tabTurns c y o (P.length + 5 * u + 4) m := by
  refine srcChainsS_inSuffix hτ code X ws passes pv sm letterCup tabTurns wsI trL P lab c y he hs hx hPx m hY ?_ hM
  intro h1
  by_cases hn : nm
  · have hPl : (P.word x).length = (wsI.word x).length := by rw [← hPx, List.length_map]
    obtain ⟨hl, x₀, hv, hc⟩ := hY1n h1 hn (by omega)
    exact ⟨x₀, by rw [hl]; exact hv, hc⟩
  · exact hY1s h1 hn

end Chains

end SymPlGH.Paper.Section14Record
