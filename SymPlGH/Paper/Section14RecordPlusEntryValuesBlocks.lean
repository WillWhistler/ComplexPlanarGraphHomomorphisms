module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# Chains of the letters of blocks (Section 14.10, Lemma 14.47; Lemma 14.37)

Every letter of an occurrence of a node in a port of a leaf has a typed letter (`leafEntry_of_occAt`). Two occurrences
`B`, `B'` of a node are joined with the bijection `Φ` (`BlockChainOK`) when every letter of `B` is joined to the letter
of `B'` at its place by a chain whose transport follows `Φ`. This is reflexive, symmetric and transitive, and it passes
to the occurrences of a child inside the occurrences of its parent (`BlockChainOK.subBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The letters of a child block are the letters of the parent at the places of the child.** -/
theorem blockLetter_subBlockV {i Q : ℕ} (dd : ℕ) (b : Bool) (B : OccBlock) {p : ℕ}
    (hp : p < (ws.word Q).length) (hd : dd + (ws.word Q).length ≤ (ws.word i).length) :
    blockLetter ws Q (subBlock (ws.word i).length dd (ws.word Q).length b B) p =
      blockLetter ws i B (dd + if b then (ws.word Q).length - 1 - p else p) := by
  obtain ⟨l, pt, off, rv⟩ := B
  simp only [blockLetter, subBlock, Prod.mk.injEq, true_and]
  cases rv <;> cases b <;> simp <;> omega

/-- **Every letter of an occurrence has a typed letter.** -/
theorem leafEntry_of_occAt (ρ : H) {c : CExpr R₀.signature} {Q : ℕ} {B : OccBlock} (hB : OccAt ws c Q B) {p : ℕ}
    (hp : p < (ws.word Q).length) : ∃ a, LeafEntry T inProgram outP X ws ρ c 0 (blockLetter ws Q B p) a := by
  obtain ⟨e, he, h1, bp, hbp, h2, hb⟩ := occAt_bound ws hB
  rw [leavesFrom_eq_leafInfo (outP := outP) ρ c 0] at he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  set i := (if B.rev then B.off + (ws.word Q).length - 1 - p else B.off + p) with hi
  have hil : i < (portWordAt ws bp.2).length := by rw [hi]; split <;> omega
  have hx : blockLetter ws Q B p = (e'.1, bp.1 + i) := by
    simp only at h1
    simp only [blockLetter, ← h1, ← h2, hi]
  rw [hx]
  clear_value i
  have hsrc : ∀ k, k < (runSrc ws e'.2.1 e'.1).length → (runSrc ws e'.2.1 e'.1)[k]?.map Prod.fst =
      some (e'.1, bp.1 + i) → ∃ a, LeafEntry T inProgram outP X ws ρ c 0 (e'.1, bp.1 + i) a := by
    intro k hk hkx
    have hk' : k < (T.word (inLettersC X ws e'.2.1) (permLift (inProgram e'.2.1) e'.2.2)).length := by
      rw [LiftedLetters.length_word, ← length_runSrc_inL (X := X) (ws := ws) e'.2.1 e'.1]; exact hk
    exact ⟨_, e', he', k, Or.inl ⟨hkx, List.getElem?_eq_getElem hk'⟩⟩
  have htgt : ∀ k, k < (runTgt ws e'.2.1 e'.1).length → (runTgt ws e'.2.1 e'.1)[k]?.map Prod.fst =
      some (e'.1, bp.1 + i) → ∃ a, LeafEntry T inProgram outP X ws ρ c 0 (e'.1, bp.1 + i) a := by
    intro k hk hkx
    have hk' : k < (T.word (outLettersC X ws e'.2.1) (permLift (outP e'.2.1) e'.2.2)).length := by
      rw [LiftedLetters.length_word, ← length_runTgt_outL (X := X) (ws := ws) e'.2.1 e'.1]; exact hk
    exact ⟨_, e', he', k, Or.inr ⟨hkx, List.getElem?_eq_getElem hk'⟩⟩
  obtain ⟨o, ℓ, ρo⟩ := e'
  cases ℓ with
  | identity q =>
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      simp only at hil
      exact hsrc i (by simp [runSrc, lettersAt]; exact hil)
        (by simp [runSrc, lettersAt, List.getElem?_range hil])
  | cup q =>
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      simp only at hil
      refine htgt i (by simp [runTgt, lettersAt]; omega) ?_
      simp only [runTgt]
      rw [List.getElem?_append_left (by simp [lettersAt]; exact hil)]
      simp [lettersAt, List.getElem?_range hil]
  | cap q =>
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      simp only at hil
      refine hsrc ((portWordAt ws q).length + i) (by simp [runSrc, lettersAt]; omega) ?_
      simp only [runSrc]
      rw [List.getElem?_append_right (by simp [lettersAt])]
      simp [lettersAt, List.getElem?_range hil]
  | table l s t =>
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl <;> simp only at hil
      · exact hsrc i (by simp [runSrc, lettersAt]; exact hil)
          (by simp [runSrc, lettersAt, List.getElem?_range hil])
      · exact htgt i (by simp [runTgt]; exact hil) (by simp [runTgt, List.getElem?_range hil])
  | occ _ => simp [leafPorts] at hbp
  | read _ => simp [leafPorts] at hbp
  | select _ => simp [leafPorts] at hbp
  | comp _ _ => simp [leafPorts] at hbp
  | tensor _ _ => simp [leafPorts] at hbp

variable (T inProgram outP X ws) in
/-- **Two occurrences of the node `Q` joined with the bijection `Φ`**: every letter of `B` is joined to the letter of
`B'` at its place by a chain whose transport follows `Φ`. -/
def BlockChainOK (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (Q : ℕ) (B B' : OccBlock)
    (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) : Prop :=
  ∀ p < (ws.word Q).length,
    PairChainOK T code act inProgram outP X ws passes ρ c y (blockLetter ws Q B p) (blockLetter ws Q B' p) Φ

theorem BlockChainOK.refl (ρ : H) {c : CExpr R₀.signature} (y : List (Fin d)) {Q : ℕ} {B : OccBlock}
    (hB : OccAt ws c Q B) : BlockChainOK T code act inProgram outP X ws passes ρ c y Q B B 1 := fun p hp =>
  let ⟨_, ha⟩ := leafEntry_of_occAt (T := T) (inProgram := inProgram) (outP := outP) (X := X) ρ hB hp
  PairChainOK.refl code act passes ρ c y ha

theorem BlockChainOK.symm {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)} {Q : ℕ} {B B' : OccBlock}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} (h : BlockChainOK T code act inProgram outP X ws passes ρ c y Q B B' Φ) :
    BlockChainOK T code act inProgram outP X ws passes ρ c y Q B' B Φ⁻¹ := fun p hp => (h p hp).symm

theorem BlockChainOK.trans (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)}
    {Q : ℕ} {B B' B'' : OccBlock} {Φ Ψ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : BlockChainOK T code act inProgram outP X ws passes ρ c y Q B B' Φ)
    (h' : BlockChainOK T code act inProgram outP X ws passes ρ c y Q B' B'' Ψ) :
    BlockChainOK T code act inProgram outP X ws passes ρ c y Q B B'' (Ψ * Φ) := fun p hp =>
  (h p hp).trans code act passes hin hout hσ hdualL hds (h' p hp)

/-- **Joined occurrences of a parent give joined occurrences of a child**, with the same bijection. -/
theorem BlockChainOK.subBlock {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)} {i Q dd : ℕ} {b : Bool}
    (hs : dd + (ws.word Q).length ≤ (ws.word i).length) {B B' : OccBlock} {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : BlockChainOK T code act inProgram outP X ws passes ρ c y i B B' Φ) :
    BlockChainOK T code act inProgram outP X ws passes ρ c y Q
      (subBlock (ws.word i).length dd (ws.word Q).length b B)
      (subBlock (ws.word i).length dd (ws.word Q).length b B') Φ := by
  intro p hp
  rw [blockLetter_subBlockV dd b B hp hs, blockLetter_subBlockV dd b B' hp hs]
  exact h _ (by split <;> omega)

end SymPlGH.Paper.Section14Record
