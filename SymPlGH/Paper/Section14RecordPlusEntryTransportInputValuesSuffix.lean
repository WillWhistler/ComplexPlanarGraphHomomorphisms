module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesFlow

/-!
# The letter-wise values of the input references of the transports (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

After a decorated program `P` the input nodes of a transport with the source node `.cat x y` at the word node `u` and
the leaf `o` stand at `a = |P| + 5 u` (`catBlock`). The input reference at `a + 4` reads, letter by letter
(`getElem_word_inSuffix_cat`): when the travelling word `Y` of `x` has one letter, a fresh letter labelled `lab u o 0`
under the decoration `a + 1`; otherwise every letter of the word of `x` under the decoration `a + 1`; then the fresh
letter of the current labelled `lab u o |Y|` under the decoration `a + 3`. So the letter-wise values of the reference
at the source letters (`SrcChains`) follow from three families of chains to the source letters: the letters of `x`
through the value of `a + 1` (`|Y| ≠ 1`), the fresh letter of `Y` through the value of `a + 1` (`|Y| = 1`), and the
fresh letter of the current through the value of `a + 3` (`srcChains_inSuffix`); the starts of the labels likewise
(`starts_inSuffix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Word

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {trL : ℕ}

/-- **The fresh letters and the decorated letters of the input reference of a transport.** -/
def inRefWord (P : DecoProgram) (ws : WordProgram) (a x y : ℕ) (lab : ℕ → ℕ × ℕ) : DecoWord :=
  (if (ws.word x).length = 1 then [((ws.word x).headD (0, false), lab 0, [a + 1])]
    else (P.word x).map (DecoLetter.decorate (a + 1))) ++
  [((ws.word y).headD (0, false), lab (ws.word x).length, [a + 3])]

/-- **The decorated word of the input reference of a transport.** -/
theorem word_inSuffix_cat_deco (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr S) {u o : ℕ}
    {s t : ℕ × Bool} {x y : ℕ} (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0)
    (hs : ws.getD s.1 .empty = .cat x y) (hx : x < P.length) :
    (P ++ inSuffix ws trL P.length lab c).word (P.length + 5 * u + 4) =
      inRefWord P ws (P.length + 5 * u) x y (lab u o) := by
  set Q := P ++ inSuffix ws trL P.length lab c
  have hn : ∀ j, j < 5 → Q.node (P.length + 5 * u + j) =
      (catBlock ws (P.length + 5 * u) x y (lab u o)).getD j .empty := by
    intro j hj
    unfold DecoProgram.node
    rw [List.getD_eq_getElem?_getD, getElem?_inSuffix_cat P lab c he hs j hj, ← List.getD_eq_getElem?_getD]
  have hw4 := DecoProgram.word_eq_node Q (P.length + 5 * u + 4)
  rw [hn 4 (by omega)] at hw4
  have hw1 := DecoProgram.word_eq_node Q (P.length + 5 * u + 1)
  rw [hn 1 (by omega)] at hw1
  have hw3 := DecoProgram.word_eq_node Q (P.length + 5 * u + 3)
  rw [hn 3 (by omega)] at hw3
  have hw2 := DecoProgram.word_eq_node Q (P.length + 5 * u + 2)
  rw [hn 2 (by omega)] at hw2
  have hn0 : Q.node (P.length + 5 * u) = (catBlock ws (P.length + 5 * u) x y (lab u o)).getD 0 .empty :=
    hn 0 (by omega)
  have hw0 := DecoProgram.word_eq_node Q (P.length + 5 * u)
  rw [hn0] at hw0
  have hxQ : Q.word x = P.word x := DecoProgram.word_append P _ hx
  unfold inRefWord
  by_cases h1 : (ws.word x).length = 1
  · simp only [catBlock, h1, ite_true, List.getD_cons_succ, List.getD_cons_zero,
      DecoNode.read] at hw4 hw1 hw2 hw3 hw0
    rw [hw4, if_pos (by omega), if_pos (by omega), hw1, if_pos (by omega), hw0, hw3,
      if_pos (by omega), hw2, if_pos h1]
    simp [DecoLetter.decorate, h1]
  · simp only [catBlock, h1, ite_false, List.getD_cons_succ, List.getD_cons_zero,
      DecoNode.read] at hw4 hw1 hw2 hw3
    rw [hw4, if_pos (by omega), if_pos (by omega), hw1, if_pos (by omega), hxQ, hw3, if_pos (by omega), hw2,
      if_neg h1]
    simp [DecoLetter.decorate]

/-- **The letters of the input reference of a transport**: the letters of `x`, then the first letter of `y`, when the
decorated program carries the word of `x`. -/
theorem map_fst_inRefWord (P : DecoProgram) (a x y : ℕ) (lab : ℕ → ℕ × ℕ)
    (hPx : (P.word x).map Prod.fst = ws.word x) :
    (inRefWord P ws a x y lab).map Prod.fst = ws.word x ++ [(ws.word y).headD (0, false)] := by
  unfold inRefWord
  by_cases h1 : (ws.word x).length = 1
  · obtain ⟨z, hz⟩ : ∃ z, ws.word x = [z] := by
      rcases hw : ws.word x with _ | ⟨z, _ | ⟨z', w⟩⟩
      · rw [hw] at h1; simp at h1
      · exact ⟨z, rfl⟩
      · rw [hw] at h1; simp at h1
    simp [h1, hz]
  · simp only [h1, ite_false, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rw [← hPx]
    rfl

theorem length_inRefWord (P : DecoProgram) (a x y : ℕ) (lab : ℕ → ℕ × ℕ)
    (hPx : (P.word x).map Prod.fst = ws.word x) :
    (inRefWord P ws a x y lab).length = (ws.word x).length + 1 := by
  have := congrArg List.length (map_fst_inRefWord P a x y lab hPx)
  simpa using this

end Word

section Chains

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The letter-wise values of the input reference of a transport from three families of chains** (Lemma
14.47): the letters of `x` joined to the source letters `(o, k)` through the value of `a + 1` when `x` has not
one letter, the fresh letter of `Y` joined to `(o, 0)` through the value of `a + 1` when it has, and the fresh letter
of the current joined to `(o, |Y|)` through the value of `a + 3`. -/
theorem srcChains_inSuffix (trL : ℕ) (P : DecoProgram) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature)
    (y : List (Fin d)) {u o : ℕ} {s t : ℕ × Bool} {x x' : ℕ}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom c 0 0) (hs : ws.getD s.1 .empty = .cat x x')
    (hx : x < P.length) (hPx : (P.word x).map Prod.fst = ws.word x) (m : ℕ)
    (hY : (ws.word x).length ≠ 1 → ∀ k (hk : k < (P.word x).length), ∃ x₀,
      (x₀, ((P.word x)[k]).2.1.1) ∈ varLetters c 0 0 ∧
      PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x₀ (o, k)
        (listHom hτ.act hτ.mul (pv m * (pv (P.length + 5 * u + 1) * decoPairU hτ.act hτ.mul pv (P.word x)[k]))))
    (hY1 : (ws.word x).length = 1 → ∃ x₀, (x₀, (lab u o 0).1) ∈ varLetters c 0 0 ∧
      PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x₀ (o, 0)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 1))))
    (hM : ∃ x₀, (x₀, (lab u o (ws.word x).length).1) ∈ varLetters c 0 0 ∧
      PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x₀ (o, (ws.word x).length)
        (listHom hτ.act hτ.mul (pv m * pv (P.length + 5 * u + 3)))) :
    SrcChains hτ code X ws passes (P ++ inSuffix ws trL P.length lab c) pv c y o (P.length + 5 * u + 4) m := by
  intro k hk
  have hW := word_inSuffix_cat_deco P lab c he hs hx
  have hPl : (P.word x).length = (ws.word x).length := by rw [← hPx, List.length_map]
  have hl := length_inRefWord (ws := ws) P (P.length + 5 * u) x x' (lab u o) hPx
  have hk' : k < (inRefWord P ws (P.length + 5 * u) x x' (lab u o)).length := by
    have := hk; rw [hW] at this; exact this
  have hget : ((P ++ inSuffix ws trL P.length lab c).word (P.length + 5 * u + 4))[k] =
      (inRefWord P ws (P.length + 5 * u) x x' (lab u o))[k] := by
    simp only [hW]
  rw [hget]
  by_cases hkY : k < (ws.word x).length
  · by_cases h1 : (ws.word x).length = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      have e : (inRefWord P ws (P.length + 5 * u) x x' (lab u o))[0]'hk' =
          ((ws.word x).headD (0, false), lab u o 0, [P.length + 5 * u + 1]) := by
        simp [inRefWord, h1]
      rw [e]
      obtain ⟨x₀, hv, hc⟩ := hY1 h1
      refine ⟨x₀, hv, ?_⟩
      simpa [decoPairU] using hc
    · have hkP : k < (P.word x).length := by omega
      have e : (inRefWord P ws (P.length + 5 * u) x x' (lab u o))[k]'hk' =
          DecoLetter.decorate (P.length + 5 * u + 1) (P.word x)[k] := by
        simp only [inRefWord, h1, ite_false]
        rw [List.getElem_append_left (by simpa using hkP)]
        simp
      rw [e]
      obtain ⟨x₀, hv, hc⟩ := hY h1 k hkP
      refine ⟨x₀, hv, ?_⟩
      simpa [decoPairU, DecoLetter.decorate] using hc
  · have hkM : k = (ws.word x).length := by omega
    subst hkM
    have e : (inRefWord P ws (P.length + 5 * u) x x' (lab u o))[(ws.word x).length]'hk' =
        ((ws.word x').headD (0, false), lab u o (ws.word x).length, [P.length + 5 * u + 3]) := by
      unfold inRefWord
      by_cases h1 : (ws.word x).length = 1
      · simp only [h1, ite_true]
        simp
      · simp only [h1, ite_false]
        rw [List.getElem_append_right (by simp [hPl])]
        simp [hPl]
    rw [e]
    obtain ⟨x₀, hv, hc⟩ := hM
    refine ⟨x₀, hv, ?_⟩
    simpa [decoPairU] using hc

end Chains

end SymPlGH.Paper.Section14Record
