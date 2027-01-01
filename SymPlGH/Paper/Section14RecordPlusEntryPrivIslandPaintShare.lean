module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintStrip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripFar

/-!
# The two letters of a strip table carrying one turn coordinate (Section 14.10, Lemma 14.47; proof of Lemma
14.23)

The letters of the target of a table carry the turn slots of the table, at one first turn coordinate
(`turnLetters_table_leaf`). At a strip of an island body placed on its words, the word of the target of the strip table
is as long as twice the word of `Y` and the word of the legs, the enlarged child reads the word of the legs, and the
letter `k` of `Y` and the letter `m - 1 - k` of `Yᵛ` of the target of the table carry one turn coordinate of
`privStripTurns`: with the letters of the two words not summed they are joined by a share step (`strip_share`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The letters of the target of a table carry its turn slots**, at one first turn coordinate. -/
theorem turnLetters_table_leaf : ∀ (c : CExpr R.signature) (tb o : ℕ) {p l : ℕ} {s t : ℕ × Bool},
    (p, CExpr.table l s t) ∈ leavesFrom c o → ∃ tb', ∀ q ∈ tabTurns l s t,
      ((p, (portWordAt ws s).length + q.1), tb' + q.2) ∈ turnLetters X ws letterCup tabTurns c tb o
  | .comp f g, tb, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨tb', h'⟩ := turnLetters_table_leaf f tb o h
        exact ⟨tb', fun q hq => by simp only [turnLetters]; exact List.mem_append_left _ (h' q hq)⟩
      · obtain ⟨tb', h'⟩ := turnLetters_table_leaf g _ _ h
        exact ⟨tb', fun q hq => by simp only [turnLetters]; exact List.mem_append_right _ (h' q hq)⟩
  | .tensor f g, tb, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨tb', h'⟩ := turnLetters_table_leaf f tb o h
        exact ⟨tb', fun q hq => by simp only [turnLetters]; exact List.mem_append_left _ (h' q hq)⟩
      · obtain ⟨tb', h'⟩ := turnLetters_table_leaf g _ _ h
        exact ⟨tb', fun q hq => by simp only [turnLetters]; exact List.mem_append_right _ (h' q hq)⟩
  | .table l' s' t', tb, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨tb, fun q hq => by simp only [turnLetters]; exact List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  | .occ _, _, _, _, _, _, _, h | .read _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, _, h | .cup _, _, _, _, _, _, _, h | .cap _, _, _, _, _, _, _, h => by
      simp [leavesFrom] at h

end Turns

section Share

theorem letTyped_of_posAtL {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type}
    [Group H] {X : CompressedExpansion R₀.signature} {ws : WordProgram} {outP : CExpr R₀.signature → H} {ρ : H}
    {c e : CExpr R₀.signature} {o i vb : ℕ} {ρe : H} (h : PosAtL outP ρ c e o i vb ρe) (hc : LetTyped X ws c) :
    LetTyped X ws e := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih.1
  | compR _ ih => exact ih.2.1
  | tens_l _ ih => exact ih.1
  | tens_r _ ih => exact ih.2

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {X : CompressedExpansion R.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {sm : Fin R.letters → Bool} {outP : CExpr R.signature → H}
  {I : IslandPorts R.signature} {stripL : ℕ → Bool}

/-- **The letter `k` of `Y` and the letter `m - 1 - k` of `Yᵛ` of the target of the table of a strip of an island
body share a turn coordinate** (Lemma 14.47): the island body placed on its words and typed, at the first leaf
`O` of an expression whose strip tables carry the slots of `privStripTurns` and read the letters of the two words
unsummed. -/
theorem strip_share {G : GTree} {body c : CExpr R.signature} (hbody : islandBody I G 0 = some body)
    (hDp : stripL I.labDp = false) (hDl : ∀ Z, stripL (I.labDl Z) = false) (hSl : ∀ Y, stripL (I.labSl Y) = true)
    (hplace : ∀ {k' : ℕ} {Y : Word} {c₀ : GTree}, StripIn G 0 k' Y c₀ →
      (portWordAt ws (I.wp (k' + 2))).length = 2 * (portWordAt ws (I.wp k')).length + (portWordAt ws I.leg).length)
    (htyp : LetTyped X ws body) {O : ℕ} (hglob : ∀ e ∈ leavesFrom body 0, (O + e.1, e.2) ∈ leavesFrom c 0)
    (hstrip : ∀ (p l : ℕ) (s t : ℕ × Bool), (p, CExpr.table l s t) ∈ leavesFrom c 0 → stripL l = true →
      tabTurns l s t = privStripTurns ws s t ∧ ∀ q (hq : q < (portWordAt ws t).length),
        (q < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∨
          ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length ≤ q) →
        sm (X.letterOf ((portWordAt ws t)[q]'hq)) = false)
    {ρT : H} :
    ∀ (Yw : Word) (k₁ : ℕ) (ec : CExpr R.signature) (os is vbs : ℕ) (ρs : H) (p : ℕ),
      TgtIn ws outP body ρT (stripNodeC I Yw k₁ ec) os is vbs ρs p →
      (portWordAt ws (I.wp (k₁ + 1))).length = (portWordAt ws (I.wp k₁)).length →
      ∀ k < (portWordAt ws (I.wp k₁)).length,
        (portWordAt ws (I.wp k₁)).length + (inLen ws ec + ((portWordAt ws (I.wp k₁)).length - 1 - k)) <
          (portWordAt ws (I.wp (k₁ + 2))).length ∧
        ShareJoins sm X ws letterCup tabTurns c (O + os, (portWordAt ws I.leg).length + k)
          (O + os, (portWordAt ws I.leg).length + ((portWordAt ws (I.wp k₁)).length +
            (inLen ws ec + ((portWordAt ws (I.wp k₁)).length - 1 - k)))) := by
  intro Yw k₁ ec os is vbs ρs p hT hYd k hk
  set m := (portWordAt ws (I.wp k₁)).length with hm
  have hpos := hT.posAtL
  have hlT : (os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom body 0 :=
    leavesFrom_posAt hpos.posAt _ (by simp [stripNodeC, leavesFrom])
  have hlI : (os + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom body 0 :=
    leavesFrom_posAt hpos.posAt _ (by simp [stripNodeC, leavesFrom, leafCount])
  obtain ⟨Y', k', c₀, ec', o₀, i₀, vb₀, p', -, hpos', -, ho, -, ht, hSI, -⟩ :=
    islandBody_stripLeaf I stripL hDp hDl ws G 0 body hbody 0 hlT (hSl Yw)
  rw [Nat.zero_add] at ho
  subst ho
  have hlI' : (os + 1, CExpr.identity (I.wp k')) ∈ leavesFrom body 0 :=
    leavesFrom_posAt hpos' _ (by simp [stripNodeC, leavesFrom, leafCount])
  have hw := leaf_unique hlI hlI'
  simp only [CExpr.identity.injEq] at hw
  have hpl := hplace hSI
  rw [← ht, ← hw] at hpl
  -- the enlarged child reads the word of the legs
  have hty := letTyped_of_posAtL hpos htyp
  have hio := congrArg List.length hty.2.2
  rw [length_inLettersC] at hio
  simp only [outLettersC, List.length_map, inLen] at hio
  have hin : inLen ws ec = (portWordAt ws I.leg).length := by omega
  refine ⟨by omega, ?_⟩
  -- the share step
  have hglT := hglob _ hlT
  obtain ⟨htab, hsm⟩ := hstrip _ _ _ _ hglT (hSl Yw)
  obtain ⟨tb, htb⟩ := turnLetters_table_leaf X ws letterCup tabTurns c 0 0 hglT
  have hms : ((portWordAt ws (I.wp (k₁ + 2))).length - (portWordAt ws I.leg).length) / 2 = m := by omega
  have hq1 : (k, k) ∈ tabTurns (I.labSl Yw) I.leg (I.wp (k₁ + 2)) := by
    rw [htab]
    unfold privStripTurns
    simp only [hms, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact Or.inl ⟨k, hk, rfl, rfl⟩
  have hq2 : (m + (portWordAt ws I.leg).length + (m - 1 - k), k) ∈ tabTurns (I.labSl Yw) I.leg (I.wp (k₁ + 2)) := by
    rw [htab]
    unfold privStripTurns
    simp only [hms, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact Or.inr (Or.inr (Or.inr ⟨m - 1 - k, by omega, rfl, by omega⟩))
  have hp1 : k < (portWordAt ws (I.wp (k₁ + 2))).length := by omega
  have hp2 : m + (portWordAt ws I.leg).length + (m - 1 - k) < (portWordAt ws (I.wp (k₁ + 2))).length := by omega
  have e1 : m + (inLen ws ec + (m - 1 - k)) = m + (portWordAt ws I.leg).length + (m - 1 - k) := by omega
  refine ⟨tb + k, htb _ hq1, ?_, runLetterU_table hglT hp1 (hsm k hp1 (Or.inl (by omega))), ?_⟩
  · rw [e1]; exact htb _ hq2
  · rw [e1]
    exact runLetterU_table hglT hp2 (hsm _ hp2 (Or.inr (by omega)))

end Share

end SymPlGH.Paper.Section14Record
