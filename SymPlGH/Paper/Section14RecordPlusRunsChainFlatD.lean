module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsChainPaths

/-!
# The blocks of the flattened program of the datum catalogue (Lemma 14.40, (R3); Lemma 14.47)

In the flattened program `flatD wl ws` every node is the empty node at the address `0` or a node of the block of a node
of `ws`. A child of a node is the address of a node (only under a decoration), the node itself (the right part of an
erased decoration), or an earlier node of the same block (`flatD_ref`): a concatenation block has its two
decorations under its concatenation, a dual block its decoration under its dual, and a spelling its letters under
their decorations, its decorations and its prefixes under the next concatenation. So a node of the flattened program
that is no address of a node is the child of exactly one slot (`flatD_ref_unique`), and the flattened program has the
shape `PlusCatalogue.FlatTops` (`flatTops_flatD`). The address `0` counts as the address of a node: it is the address
of every index beyond the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Blocks

variable (wl : ℕ → Word)

theorem blockStart_zero (ws : WordProgram) : flatBlockStart wl ws 0 = 1 := by
  simp [flatBlockStart, blocksLen]

theorem blockStart_ge (ws : WordProgram) {i : ℕ} (hi : ws.length ≤ i) :
    flatBlockStart wl ws i = (flatD wl ws).length := by
  rw [length_flatD]
  unfold flatBlockStart
  rw [List.take_of_length_le hi]

/-- **Every address after `0` lies in the block of a node.** -/
theorem block_decomp (ws : WordProgram) {X : ℕ} (h0 : 0 < X) (hX : X < (flatD wl ws).length) :
    ∃ i < ws.length, ∃ k < blockLen wl (ws.getD i .empty), X = flatBlockStart wl ws i + k := by
  classical
  have hex : ∃ i, X < flatBlockStart wl ws (i + 1) :=
    ⟨ws.length, by rw [blockStart_ge wl ws (by omega)]; exact hX⟩
  have hs := Nat.find_spec hex
  have hle : flatBlockStart wl ws (Nat.find hex) ≤ X := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, blockStart_zero]; omega
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  have hi : Nat.find hex < ws.length := by
    by_contra hc
    rw [blockStart_ge wl ws (by omega)] at hle
    omega
  refine ⟨Nat.find hex, hi, X - flatBlockStart wl ws (Nat.find hex), ?_, by omega⟩
  rw [blockStart_succ wl ws hi] at hs
  omega

/-- **The blocks are disjoint.** -/
theorem block_unique (ws : WordProgram) {i i' k k' : ℕ} (hi : i < ws.length) (hi' : i' < ws.length)
    (hk : k < blockLen wl (ws.getD i .empty)) (hk' : k' < blockLen wl (ws.getD i' .empty))
    (h : flatBlockStart wl ws i + k = flatBlockStart wl ws i' + k') : i = i' ∧ k = k' := by
  have s1 := blockStart_succ wl ws hi
  have s2 := blockStart_succ wl ws hi'
  rcases Nat.lt_trichotomy i i' with hl | rfl | hl
  · have := blockStart_mono wl ws (show i + 1 ≤ i' by omega); omega
  · exact ⟨rfl, by omega⟩
  · have := blockStart_mono wl ws (show i' + 1 ≤ i by omega); omega

theorem spellD_getD_zero (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ w : Word, (spellD L b w).getD 0 .empty = .empty
  | [] => rfl
  | x :: w => by
      simp only [spellD]
      rw [List.getD_append _ _ _ _ (by rw [length_spellD]; omega), spellD_getD_zero L b w]

theorem spellD_getD (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word) (m : ℕ), m < w.length →
    (spellD L b w).getD (3 * m + 2) .empty = .deco (b + 3 * m + 2) (b + 3 * m + 1) ∧
    (spellD L b w).getD (3 * m + 3) .empty = .cat (b + 3 * m + 2) (b + 3 * m) ∧
    ∃ p, (spellD L b w).getD (3 * m + 1) .empty = .letter p
  | [], m, hm => by simp at hm
  | x :: w, m, hm => by
      simp only [spellD]
      have hl := length_spellD L b w
      rcases Nat.lt_or_ge m w.length with h | h
      · obtain ⟨e1, e2, p, e3⟩ := spellD_getD L b w m h
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
          List.getD_append _ _ _ _ (by omega)]
        exact ⟨e1, e2, p, e3⟩
      · have hm' : m = w.length := by simp at hm; omega
        subst hm'
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega), hl]
        refine ⟨?_, ?_, (x, L w.length), ?_⟩
        · rw [show 3 * w.length + 2 - (3 * w.length + 1) = 1 by omega]; rfl
        · rw [show 3 * w.length + 3 - (3 * w.length + 1) = 2 by omega]; rfl
        · rw [show 3 * w.length + 1 - (3 * w.length + 1) = 0 by omega]; rfl

/-- **The references inside a block**: the node at the place `k'` of the block of a node `nd` refers by its slot `c`
to the place `k` of the same block. -/
def BlockRef : WordNode ℕ ℕ → ℕ → ℕ → ℕ → Prop
  | .cat _ _, k', c, k => k' = 2 ∧ c < 2 ∧ k = c
  | .dual _, k', c, k => k' = 1 ∧ c = 0 ∧ k = 0
  | .letter _ _, k', c, k =>
      (∃ m, k' = 3 * m + 2 ∧ c = 0 ∧ k = 3 * m + 1) ∨ (∃ m, k' = 3 * m + 3 ∧ c = 0 ∧ k = 3 * m + 2) ∨
        (∃ m, k' = 3 * m + 3 ∧ c = 1 ∧ k = 3 * m)
  | .empty, _, _, _ => False

theorem blockRef_inj {nd : WordNode ℕ ℕ} {k₁ c₁ k₂ c₂ k : ℕ} (h₁ : BlockRef nd k₁ c₁ k) (h₂ : BlockRef nd k₂ c₂ k) :
    k₁ = k₂ ∧ c₁ = c₂ := by
  cases nd with
  | cat _ _ => obtain ⟨a1, a2, a3⟩ := h₁; obtain ⟨b1, b2, b3⟩ := h₂; omega
  | dual _ => obtain ⟨a1, a2, a3⟩ := h₁; obtain ⟨b1, b2, b3⟩ := h₂; omega
  | letter _ _ =>
      rcases h₁ with ⟨m, a1, a2, a3⟩ | ⟨m, a1, a2, a3⟩ | ⟨m, a1, a2, a3⟩ <;>
      rcases h₂ with ⟨m', b1, b2, b3⟩ | ⟨m', b1, b2, b3⟩ | ⟨m', b1, b2, b3⟩ <;> omega
  | empty => exact absurd h₁ id

/-- **The children of the nodes of the flattened program**: the child of the slot `c` of a node `j` after it is the
address of a node, below an erased decoration (`j` reads it as `cat X j`), or a place of the same block before its
last one. -/
theorem flatD_ref (ws : WordProgram) {j c X : ℕ} (hj : j < (flatD wl ws).length)
    (h : childAt (flatD wl ws) j c = some X) (hXj : X < j) :
    ∃ i < ws.length, ∃ k' < blockLen wl (ws.getD i .empty), j = flatBlockStart wl ws i + k' ∧
      (((∃ l, X = flatAddrD wl ws l) ∧ (flatD wl ws).getD j .empty = .cat X j) ∨
        ∃ k, k + 1 < blockLen wl (ws.getD i .empty) ∧ X = flatBlockStart wl ws i + k ∧
          BlockRef (ws.getD i .empty) k' c k) := by
  have hj0 : 0 < j := by omega
  obtain ⟨i, hi, k', hk', rfl⟩ := block_decomp wl ws hj0 hj
  refine ⟨i, hi, k', hk', rfl, ?_⟩
  have hn := flatD_getD_block wl ws hi hk'
  unfold childAt at h
  rw [hn] at h
  have hA : ∀ l, (addrsFrom wl 1 ws).getD l 0 = flatAddrD wl ws l := fun l => rfl
  generalize hb : flatBlockStart wl ws i = b at h hXj hn ⊢
  cases hg : ws.getD i .empty with
  | empty =>
      rw [hg] at hk' h
      simp only [blockLen] at hk'
      obtain rfl : k' = 0 := by omega
      simp [blockD, DecoNode.eraseAt] at h
  | cat l r =>
      rw [hg] at hk' h
      simp only [blockLen] at hk'
      interval_cases k' <;> simp only [blockD, List.getD_cons_zero, List.getD_cons_succ, DecoNode.eraseAt] at h hn
      · rcases c with _ | _ | c
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inl ⟨⟨l, hA l⟩, by rw [hn, hg]; rfl⟩
        · simp at h; omega
        · simp at h
      · rcases c with _ | _ | c
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inl ⟨⟨r, hA r⟩, by rw [hn, hg]; rfl⟩
        · simp at h; omega
        · simp at h
      · rcases c with _ | _ | c
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inr ⟨0, by simp [blockLen], by omega, by simp [BlockRef]⟩
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inr ⟨1, by simp [blockLen], by omega, by simp [BlockRef]⟩
        · simp at h
  | dual j₀ =>
      rw [hg] at hk' h
      simp only [blockLen] at hk'
      interval_cases k' <;> simp only [blockD, List.getD_cons_zero, List.getD_cons_succ, DecoNode.eraseAt] at h hn
      · rcases c with _ | _ | c
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inl ⟨⟨j₀, hA j₀⟩, by rw [hn, hg]; rfl⟩
        · simp at h; omega
        · simp at h
      · rcases c with _ | c
        · simp only [Option.some.injEq] at h
          subst h
          exact Or.inr ⟨0, by simp [blockLen], by omega, by simp [BlockRef]⟩
        · simp at h
  | letter c₀ o₀ =>
      rw [hg] at hk' h
      simp only [blockLen] at hk'
      simp only [blockD] at h hn
      generalize hw : flatLetter wl (c₀, o₀) = w at h hn hk'
      generalize (fun j => (fun _ _ => ((0 : ℕ), (0 : ℕ))) i (w.length - 1 - j) : ℕ → ℕ × ℕ) = L at h hn
      rcases Nat.eq_zero_or_pos k' with hk0 | hk0
      · subst hk0
        rw [spellD_getD_zero] at h
        simp [DecoNode.eraseAt] at h
      obtain ⟨m, hm⟩ : ∃ m, k' = 3 * m + 1 ∨ k' = 3 * m + 2 ∨ k' = 3 * m + 3 :=
        ⟨(k' - 1) / 3, by omega⟩
      have hmw : m < w.length := by omega
      obtain ⟨e2, e3, p, e1⟩ := spellD_getD L b w m hmw
      rcases hm with rfl | rfl | rfl
      · rw [e1] at h; simp [DecoNode.eraseAt] at h
      · rw [e2] at h
        rcases c with _ | _ | c
        · simp only [DecoNode.eraseAt, Option.some.injEq] at h
          subst h
          refine Or.inr ⟨3 * m + 1, by simp only [blockLen, hw]; omega, by omega, Or.inl ⟨m, rfl, rfl, rfl⟩⟩
        · simp [DecoNode.eraseAt] at h; omega
        · simp [DecoNode.eraseAt] at h
      · rw [e3] at h
        rcases c with _ | _ | c
        · simp only [DecoNode.eraseAt, Option.some.injEq] at h
          subst h
          refine Or.inr ⟨3 * m + 2, by simp only [blockLen, hw]; omega, by omega, Or.inr (Or.inl ⟨m, rfl, rfl, rfl⟩)⟩
        · simp only [DecoNode.eraseAt, Option.some.injEq] at h
          subst h
          refine Or.inr ⟨3 * m, by simp only [blockLen, hw]; omega, by omega, Or.inr (Or.inr ⟨m, rfl, rfl, rfl⟩)⟩
        · simp [DecoNode.eraseAt] at h

/-- **A node that is no address of a node is the child of at most one slot.** -/
theorem flatD_ref_unique (ws : WordProgram) {X : ℕ} (htop : ∀ l, flatAddrD wl ws l ≠ X) {j c j' c' : ℕ}
    (hj : j < (flatD wl ws).length) (hj' : j' < (flatD wl ws).length)
    (h : childAt (flatD wl ws) j c = some X) (h' : childAt (flatD wl ws) j' c' = some X) (hXj : X < j)
    (hXj' : X < j') : j = j' ∧ c = c' := by
  obtain ⟨i, hi, k₁, hk₁, rfl, ⟨⟨l, hl⟩, -⟩ | ⟨k, hk, rfl, hr⟩⟩ := flatD_ref wl ws hj h hXj
  · exact (htop l hl.symm).elim
  obtain ⟨i', hi', k₂, hk₂, rfl, ⟨⟨l, hl⟩, -⟩ | ⟨k₀, hk₀, he, hr'⟩⟩ := flatD_ref wl ws hj' h' hXj'
  · exact (htop l hl.symm).elim
  obtain ⟨rfl, rfl⟩ := block_unique wl ws (k := k) (k' := k₀) hi hi' (by omega) (by omega) he
  obtain ⟨rfl, rfl⟩ := blockRef_inj hr hr'
  exact ⟨rfl, rfl⟩

theorem flatD_getD_zero (ws : WordProgram) : (flatD wl ws).getD 0 .empty = .empty := by
  simp [flatD, eraseDecorated, decoFlat, DecoNode.eraseAt]

theorem flatD_word_zero (ws : WordProgram) : (flatD wl ws).word 0 = [] := by
  rw [word_eq_readBefore, flatD_getD_zero]; rfl

theorem flatAddrD_of_ge (ws : WordProgram) {i : ℕ} (hi : ws.length ≤ i) : flatAddrD wl ws i = 0 := by
  unfold flatAddrD
  rw [List.getD_eq_default _ _ (by rw [length_addrsFrom]; exact hi)]

theorem flatAddrD_lt_length (ws : WordProgram) (i : ℕ) : flatAddrD wl ws i < (flatD wl ws).length := by
  rcases Nat.lt_or_ge i ws.length with hi | hi
  · exact flatAddrD_lt_flatD wl ws hi
  · rw [flatAddrD_of_ge wl ws hi, length_flatD]; omega

/-- **A letter of a spelling lies only under its decoration.** -/
theorem flatD_ref_letter (ws : WordProgram) {j c X : ℕ} (hj : j < (flatD wl ws).length)
    (h : childAt (flatD wl ws) j c = some X) (hXj : X < j)
    (hlet : ∃ c₁ b₁, (flatD wl ws).getD X .empty = .letter c₁ b₁) :
    (flatD wl ws).getD j .empty = .cat X j := by
  obtain ⟨i, hi, k', hk', rfl, ⟨-, he⟩ | ⟨k, hk, rfl, hr⟩⟩ := flatD_ref wl ws hj h hXj
  · exact he
  obtain ⟨c₁, b₁, hl⟩ := hlet
  have hX := flatD_getD_block wl ws hi (k := k) (by omega)
  have hJ := flatD_getD_block wl ws hi hk'
  rw [hl] at hX
  rw [hJ]
  generalize flatBlockStart wl ws i = b at hX hJ ⊢
  cases hg : ws.getD i .empty with
  | empty => rw [hg] at hr; exact absurd hr id
  | cat l r =>
      rw [hg] at hr hX
      obtain ⟨-, hc, hkc⟩ := hr
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [blockD, DecoNode.eraseAt] at hX
  | dual j₀ =>
      rw [hg] at hr hX
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp [blockD, DecoNode.eraseAt] at hX
  | letter c₀ o₀ =>
      rw [hg] at hr hX hk hk'
      simp only [blockLen] at hk hk'
      simp only [blockD] at hX ⊢
      generalize hw : flatLetter wl (c₀, o₀) = w at hX hk hk' ⊢
      generalize (fun j => (fun _ _ => ((0 : ℕ), (0 : ℕ))) i (w.length - 1 - j) : ℕ → ℕ × ℕ) = L at hX ⊢
      rcases hr with ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩
      · obtain ⟨e2, -, -⟩ := spellD_getD L b w m (by omega)
        rw [e2]; rfl
      · obtain ⟨e2, -, -⟩ := spellD_getD L b w m (by omega)
        rw [e2] at hX; simp [DecoNode.eraseAt] at hX
      · rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          rw [show 3 * 0 = 0 by rfl, spellD_getD_zero] at hX; simp [DecoNode.eraseAt] at hX
        · obtain ⟨-, e3, -⟩ := spellD_getD L b w (m - 1) (by omega)
          rw [show 3 * (m - 1) + 3 = 3 * m by omega] at e3
          rw [e3] at hX; simp [DecoNode.eraseAt] at hX

end Blocks

variable {P : PlusData}

/-- **The flattened program of the datum catalogue has the shape that the descending pass reads.** -/
theorem flatTops_flatD (Cat : PlusCatalogue P) (wl : ℕ → Word) (hf : ∀ ws, Cat.flat ws = flatD wl ws)
    (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws) (ws : WordProgram) : Cat.FlatTops ws := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun X _ htop i c i' c' hXi hi hXi' hi' h h' => ?_⟩
  · rw [hf, ha]; exact flatAddrD_lt_length wl ws i
  · by_contra hc
    rw [hf, ha, flatAddrD_of_ge wl ws (by omega), flatD_word_zero] at hi
    simp at hi
  · rw [hf] at hi hi' h h'
    exact flatD_ref_unique wl ws (fun l hl => htop l (by rw [ha]; exact hl)) hi hi' h h' hXi hXi'

end SymPlGH.Paper.Section14Record
