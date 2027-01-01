module

public import SymPlGH.Evaluation.Odd.Record.TermTables
public import Mathlib.Data.List.GetD

/-!
# The entries of the terms of the word nodes as right combs of atoms

Lemma 14.36, with the selected words kept as terms (Lemma 14.34): a selected word is the
concatenation of its atoms, nodes of the decorated word program under members and single letters, and the tables of
Lemma 14.36 of a concatenation are read through the concatenation of its parts.

The entries of the term tables (`TermEntry`) of a selected word are written as a right comb over its atoms
(`termComb`): the atoms in order, then the concatenations from the right, the `t`-th joining the atom `n - 2 - t` to
the comb of the atoms after it; the empty word is one entry. Every concatenation names two earlier entries. The terms
of the word nodes of a text are blocks (`TermBlock`: a right lift, the atoms of the input and those of the output)
placed one after the other in the order of the tokens (`blocksEntries`, the block of a token from `blockBase`).

The words of the entries (`termWordOf`) are read off the entries and two readings: the empty word, one letter at the
slot read for it, a node of the program under the member read for it, and the concatenation of two earlier entries.

* `termShape_blocksEntries`: **the entries of the blocks have the shape of a term** (`TermShape`) when their atoms
  name nodes and readings in range;
* `termWordOf_combCat`: the word of a concatenation of a comb is the concatenation of the words of the atoms it joins;
* `termLaws_blocksEntries`: **the laws of the term** (`TermLaws`) from the laws of the atoms, the lifts of the atoms
  following one another, the representatives of the classes satisfying the condition, and the closure and the
  congruence of the classes at the concatenations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]

/-! ## Entries of appended lists -/

/-- The term entry of a concatenation at a position of the first list is its entry there. -/
theorem termEntry_append_left (l₁ l₂ : List (TermEntry R H)) {u : ℕ} (hu : u < l₁.length) :
    termEntry (l₁ ++ l₂) u = termEntry l₁ u :=
  List.getD_append _ _ _ _ hu

/-- The term entry of a concatenation past the first list is the entry of the second list. -/
theorem termEntry_append_right (l₁ l₂ : List (TermEntry R H)) {u : ℕ} (hu : l₁.length ≤ u) :
    termEntry (l₁ ++ l₂) u = termEntry l₂ (u - l₁.length) :=
  List.getD_append_right _ _ _ _ hu

/-! ## A right comb of atoms -/

section Comb

/-- **The number of the entries of the comb of `n` atoms**: one entry for no atom, `2 n - 1` otherwise. -/
def combLen (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n - 1

/-- The comb length is positive. -/
theorem combLen_pos (n : ℕ) : 0 < combLen n := by
  unfold combLen
  split_ifs <;> omega

/-- **The concatenation `t` of a comb of atoms placed from `b`**: it joins the atom `n - 2 - t` to the comb of the
atoms after it (the atom `n - 1` for `t = 0`, the concatenation `t - 1` otherwise), with the right lift `ρ` of the
comb and the left lift of the atom. -/
def combCat (ρ : H) (b : ℕ) (as : List (TermEntry R H)) (t : ℕ) : TermEntry R H :=
  (.cat (b + (as.length - 2 - t)) (b + as.length + t - 1), ρ, (termEntry as (as.length - 2 - t)).2.2)

/-- **The entries of a right comb of atoms** placed from the index `b`, at the right lift `ρ` (for
Lemma 27.2): the atoms in
order, then the concatenations from the right; the empty word at `ρ` for no atom. -/
def termComb (ρ : H) (b : ℕ) (as : List (TermEntry R H)) : List (TermEntry R H) :=
  if as = [] then [(.nil, ρ, ρ)] else as ++ (List.range (as.length - 1)).map (combCat ρ b as)

/-- The term comb has the comb length of its atoms. -/
theorem length_termComb (ρ : H) (b : ℕ) (as : List (TermEntry R H)) :
    (termComb ρ b as).length = combLen as.length := by
  unfold termComb combLen
  by_cases h : as = []
  · subst h
    rfl
  · have hn : as.length ≠ 0 := fun h' => h (List.eq_nil_of_length_eq_zero h')
    rw [ite_eq_right h, ite_eq_right hn, List.length_append, List.length_map, List.length_range]
    omega

/-- An atom of a comb is the atom. -/
theorem termEntry_termComb_atom (ρ : H) (b : ℕ) (as : List (TermEntry R H)) {j : ℕ} (hj : j < as.length) :
    termEntry (termComb ρ b as) j = termEntry as j := by
  have hne : as ≠ [] := fun h => by rw [h] at hj; exact Nat.not_lt_zero _ hj
  unfold termComb
  rw [ite_eq_right hne, termEntry_append_left _ _ hj]

/-- A concatenation of a comb is the concatenation of its index. -/
theorem termEntry_termComb_cat (ρ : H) (b : ℕ) (as : List (TermEntry R H)) {t : ℕ} (ht : t + 1 < as.length) :
    termEntry (termComb ρ b as) (as.length + t) = combCat ρ b as t := by
  have hne : as ≠ [] := fun h => by rw [h] at ht; simp at ht
  unfold termComb
  rw [ite_eq_right hne, termEntry_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  unfold termEntry
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **Every entry of a comb is an atom, a concatenation of the comb or the empty word of no atom.** -/
theorem termEntry_termComb_cases (ρ : H) (b : ℕ) (as : List (TermEntry R H)) {j : ℕ}
    (hj : j < combLen as.length) :
    (j < as.length ∧ termEntry (termComb ρ b as) j = termEntry as j) ∨
      (∃ t, t + 1 < as.length ∧ j = as.length + t ∧ termEntry (termComb ρ b as) j = combCat ρ b as t) ∨
      (as = [] ∧ j = 0 ∧ termEntry (termComb ρ b as) j = (.nil, ρ, ρ)) := by
  by_cases h : as = []
  · subst h
    have hj0 : j = 0 := by simpa [combLen] using hj
    subst hj0
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · by_cases hlt : j < as.length
    · exact Or.inl ⟨hlt, termEntry_termComb_atom ρ b as hlt⟩
    · have hn : as.length ≠ 0 := fun h' => h (List.eq_nil_of_length_eq_zero h')
      have hj' : j < 2 * as.length - 1 := by simpa [combLen, hn] using hj
      refine Or.inr (Or.inl ⟨j - as.length, by omega, by omega, ?_⟩)
      have e : j = as.length + (j - as.length) := by omega
      rw [e, termEntry_termComb_cat ρ b as (by omega), ← e]

/-- **The index of the root of a comb of `n` atoms placed from `b`**: its last entry. -/
abbrev combRoot (b n : ℕ) : ℕ := b + combLen n - 1

end Comb

/-! ## The blocks of the tokens -/

section Blocks

variable (R H) in
/-- **The block of a word node**: its right lift, the atoms of its input and the atoms of its output. -/
abbrev TermBlock := H × List (TermEntry R H) × List (TermEntry R H)

/-- **The entries of a block placed from `b`**: the comb of its input atoms, then the comb of its output atoms, both at
the right lift of the block. -/
def blockEntries (b : ℕ) (k : TermBlock R H) : List (TermEntry R H) :=
  termComb k.1 b k.2.1 ++ termComb k.1 (b + combLen k.2.1.length) k.2.2

/-- The number of the entries of a block, `0` at a token without block. -/
def blockLen : Option (TermBlock R H) → ℕ
  | none => 0
  | some k => combLen k.2.1.length + combLen k.2.2.length

omit [Group H] in
/-- The block length of a block is the sum of the comb lengths of its two parts. -/
@[simp] theorem blockLen_some (k : TermBlock R H) : blockLen (some k) = combLen k.2.1.length + combLen k.2.2.length :=
  rfl

/-- The entries of a block have its block length. -/
theorem length_blockEntries (b : ℕ) (k : TermBlock R H) : (blockEntries b k).length = blockLen (some k) := by
  rw [blockEntries, List.length_append, length_termComb, length_termComb]
  rfl

/-- **The first index of the block of the token `p`**: the number of the entries of the blocks of the tokens before. -/
def blockBase (bs : List (Option (TermBlock R H))) (p : ℕ) : ℕ :=
  ((List.range p).map fun i => blockLen (bs.getD i none)).sum

/-- The entries of the token `p`: its block placed from its first index, none without block. -/
def tokenEntries (bs : List (Option (TermBlock R H))) (p : ℕ) : List (TermEntry R H) :=
  match bs.getD p none with
  | none => []
  | some k => blockEntries (blockBase bs p) k

/-- The token entries have the block length of the token. -/
theorem length_tokenEntries (bs : List (Option (TermBlock R H))) (p : ℕ) :
    (tokenEntries bs p).length = blockLen (bs.getD p none) := by
  unfold tokenEntries
  cases bs.getD p none with
  | none => rfl
  | some k => exact length_blockEntries _ k

/-- **The entries of the blocks of the tokens** (Lemma 14.36): the entries of every token in order. -/
def blocksEntries (bs : List (Option (TermBlock R H))) : List (TermEntry R H) :=
  (List.range bs.length).flatMap (tokenEntries bs)

omit [Group H] in
/-- The block base at `p + 1` is the base at `p` plus the length of the `p`-th block. -/
theorem blockBase_succ (bs : List (Option (TermBlock R H))) (p : ℕ) :
    blockBase bs (p + 1) = blockBase bs p + blockLen (bs.getD p none) := by
  unfold blockBase
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

/-- The token entries of the first `n` blocks have total length the block base at `n`. -/
theorem length_flatMap_range_tokenEntries (bs : List (Option (TermBlock R H))) (n : ℕ) :
    ((List.range n).flatMap (tokenEntries bs)).length = blockBase bs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, blockBase_succ, List.flatMap_singleton,
        length_tokenEntries]

/-- The block entries have total length the block base at the number of blocks. -/
theorem length_blocksEntries (bs : List (Option (TermBlock R H))) :
    (blocksEntries bs).length = blockBase bs bs.length :=
  length_flatMap_range_tokenEntries bs bs.length

/-- **The entries of a token sit from the first index of its block.** -/
theorem termEntry_blocksEntries (bs : List (Option (TermBlock R H))) {p j : ℕ} (hp : p < bs.length)
    (hj : j < blockLen (bs.getD p none)) :
    termEntry (blocksEntries bs) (blockBase bs p + j) = termEntry (tokenEntries bs p) j := by
  have key : ∀ n, p < n → termEntry ((List.range n).flatMap (tokenEntries bs)) (blockBase bs p + j) =
      termEntry (tokenEntries bs p) j := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
        intro h
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
        · have hlt : blockBase bs p + j < ((List.range n).flatMap (tokenEntries bs)).length := by
            rw [length_flatMap_range_tokenEntries]
            have hmono : blockBase bs (p + 1) ≤ blockBase bs n := by
              unfold blockBase
              have e : List.range n = List.range (p + 1) ++ (List.range' (p + 1) (n - (p + 1))) := by
                rw [List.range_eq_range', List.range_eq_range']
                rw [show n = (p + 1) + (n - (p + 1)) by omega, ← List.range'_append_1]
                simp
              rw [e, List.map_append, List.sum_append]
              omega
            rw [blockBase_succ] at hmono
            omega
          rw [termEntry_append_left _ _ hlt]
          exact ih h
        · rw [termEntry_append_right _ _ (by rw [length_flatMap_range_tokenEntries]; omega),
            length_flatMap_range_tokenEntries, Nat.add_sub_cancel_left]
  exact key bs.length hp

/-- **Every entry of the blocks lies in the block of a token.** -/
theorem exists_block_of_lt (bs : List (Option (TermBlock R H))) {u : ℕ} (hu : u < (blocksEntries bs).length) :
    ∃ p k, p < bs.length ∧ bs.getD p none = some k ∧ blockBase bs p ≤ u ∧ u < blockBase bs p + blockLen (some k) := by
  have key : ∀ n, n ≤ bs.length → u < blockBase bs n → ∃ p k, p < bs.length ∧ bs.getD p none = some k ∧
      blockBase bs p ≤ u ∧ u < blockBase bs p + blockLen (some k) := by
    intro n
    induction n with
    | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
        intro hn h
        by_cases h' : u < blockBase bs n
        · exact ih (by omega) h'
        · rw [blockBase_succ] at h
          cases hk : bs.getD n none with
          | none => rw [hk] at h; exact absurd h (by simp [blockLen]; omega)
          | some k =>
              rw [hk] at h
              exact ⟨n, k, by omega, hk, by omega, h⟩
  rw [length_blocksEntries] at hu
  exact key bs.length le_rfl hu

/-- **The comb of the atoms `as` at the right lift `ρ` sits in the entries `es` from the index `b`.** -/
def CombIn (es : List (TermEntry R H)) (b : ℕ) (ρ : H) (as : List (TermEntry R H)) : Prop :=
  b + combLen as.length ≤ es.length ∧ ∀ j < combLen as.length, termEntry es (b + j) = termEntry (termComb ρ b as) j

/-- **A comb of the blocks**: the comb of the input atoms of the block of a token from the first index of the block, or
the comb of its output atoms after it, at the right lift of the block. -/
def BlockComb (bs : List (Option (TermBlock R H))) (b : ℕ) (ρ : H) (as : List (TermEntry R H)) : Prop :=
  ∃ p k, p < bs.length ∧ bs.getD p none = some k ∧ ρ = k.1 ∧
    ((as = k.2.1 ∧ b = blockBase bs p) ∨ (as = k.2.2 ∧ b = blockBase bs p + combLen k.2.1.length))

/-- **The combs of the blocks sit in the entries of the blocks.** -/
theorem combIn_of_blockComb (bs : List (Option (TermBlock R H))) {b : ℕ} {ρ : H} {as : List (TermEntry R H)}
    (h : BlockComb bs b ρ as) : CombIn (blocksEntries bs) b ρ as := by
  obtain ⟨p, k, hp, hk, rfl, hc⟩ := h
  have hlen : blockBase bs p + blockLen (some k) ≤ (blocksEntries bs).length := by
    rw [length_blocksEntries]
    have hmono : blockBase bs (p + 1) ≤ blockBase bs bs.length := by
      unfold blockBase
      have e : List.range bs.length = List.range (p + 1) ++ (List.range' (p + 1) (bs.length - (p + 1))) := by
        rw [List.range_eq_range', List.range_eq_range']
        rw [show bs.length = (p + 1) + (bs.length - (p + 1)) by omega, ← List.range'_append_1]
        simp
      rw [e, List.map_append, List.sum_append]
      omega
    rw [blockBase_succ, hk] at hmono
    exact hmono
  have hentry : ∀ j < blockLen (some k), termEntry (blocksEntries bs) (blockBase bs p + j) =
      termEntry (blockEntries (blockBase bs p) k) j := by
    intro j hj
    rw [termEntry_blocksEntries bs hp (by rw [hk]; exact hj)]
    unfold tokenEntries
    rw [hk]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by rw [blockLen_some] at hlen; omega, fun j hj => ?_⟩
    rw [hentry j (by rw [blockLen_some]; omega), blockEntries,
      termEntry_append_left _ _ (by rw [length_termComb]; exact hj)]
  · refine ⟨by rw [blockLen_some] at hlen; omega, fun j hj => ?_⟩
    rw [Nat.add_assoc, hentry _ (by rw [blockLen_some]; omega), blockEntries,
      termEntry_append_right _ _ (by rw [length_termComb]; omega), length_termComb, Nat.add_sub_cancel_left]

/-- **Every entry of the blocks lies in a comb of the blocks.** -/
theorem exists_blockComb (bs : List (Option (TermBlock R H))) {u : ℕ} (hu : u < (blocksEntries bs).length) :
    ∃ b ρ as, BlockComb bs b ρ as ∧ b ≤ u ∧ u < b + combLen as.length := by
  obtain ⟨p, k, hp, hk, h₁, h₂⟩ := exists_block_of_lt bs hu
  by_cases hin : u < blockBase bs p + combLen k.2.1.length
  · exact ⟨_, _, _, ⟨p, k, hp, hk, rfl, Or.inl ⟨rfl, rfl⟩⟩, h₁, hin⟩
  · refine ⟨_, _, _, ⟨p, k, hp, hk, rfl, Or.inr ⟨rfl, rfl⟩⟩, by omega, ?_⟩
    rw [blockLen_some] at h₂
    omega

end Blocks

/-! ## The entries in a comb -/

section InComb

variable {es : List (TermEntry R H)} {b : ℕ} {ρ : H} {as : List (TermEntry R H)}

/-- **Every entry of a comb in the entries is an atom, a concatenation of the comb or the empty word.** -/
theorem CombIn.cases (h : CombIn es b ρ as) {u : ℕ} (hb : b ≤ u) (hu : u < b + combLen as.length) :
    (∃ j, j < as.length ∧ u = b + j ∧ termEntry es u = termEntry as j) ∨
      (∃ t, t + 1 < as.length ∧ u = b + as.length + t ∧ termEntry es u = combCat ρ b as t) ∨
      (as = [] ∧ u = b ∧ termEntry es u = (.nil, ρ, ρ)) := by
  have e : u = b + (u - b) := by omega
  have hj : u - b < combLen as.length := by omega
  rcases termEntry_termComb_cases ρ b as hj with ⟨hlt, he⟩ | ⟨t, ht, hjt, he⟩ | ⟨hnil, h0, he⟩
  · exact Or.inl ⟨u - b, hlt, e, by rw [e, h.2 _ hj, he, ← e]⟩
  · exact Or.inr (Or.inl ⟨t, ht, by omega, by rw [e, h.2 _ hj, he]⟩)
  · exact Or.inr (Or.inr ⟨hnil, by omega, by rw [e, h.2 _ hj, he]⟩)

/-- In a comb, the entry at `b + j` is the `j`-th atom. -/
theorem CombIn.atom (h : CombIn es b ρ as) {j : ℕ} (hj : j < as.length) : termEntry es (b + j) = termEntry as j := by
  have hj' : j < combLen as.length := by unfold combLen; split_ifs <;> omega
  rw [h.2 _ hj', termEntry_termComb_atom ρ b as hj]

/-- In a comb, the entries after the atoms are the comb concatenations. -/
theorem CombIn.cat (h : CombIn es b ρ as) {t : ℕ} (ht : t + 1 < as.length) :
    termEntry es (b + as.length + t) = combCat ρ b as t := by
  have hj : as.length + t < combLen as.length := by
    unfold combLen
    split_ifs <;> omega
  rw [Nat.add_assoc, h.2 _ hj, termEntry_termComb_cat ρ b as ht]


/-- **The entries below an entry of a comb are entries of the comb**, when its atoms are not concatenations. -/
theorem CombIn.below (h : CombIn es b ρ as) (hk : ∀ j < as.length, ∀ x y, (termEntry as j).1 ≠ .cat x y) {u v : ℕ}
    (hv : TermBelow es v u) (hb : b ≤ u) (hu : u < b + combLen as.length) : b ≤ v ∧ v < b + combLen as.length := by
  induction hv with
  | self => exact ⟨hb, hu⟩
  | @left u x y v he _ ih =>
      apply ih
      all_goals rcases h.cases hb hu with ⟨j, hj, -, hj'⟩ | ⟨t, ht, rfl, ht'⟩ | ⟨-, -, hn⟩
      · exact absurd (hj' ▸ he) (hk j hj x y)
      · rw [ht'] at he
        simp only [combCat, TermNode.cat.injEq] at he
        omega
      · rw [hn] at he; cases he
      · exact absurd (hj' ▸ he) (hk j hj x y)
      · rw [ht'] at he
        simp only [combCat, TermNode.cat.injEq] at he
        have := combLen_pos as.length
        unfold combLen at hu ⊢
        split_ifs at hu ⊢ <;> omega
      · rw [hn] at he; cases he
  | @right u x y v he _ ih =>
      apply ih
      all_goals rcases h.cases hb hu with ⟨j, hj, -, hj'⟩ | ⟨t, ht, rfl, ht'⟩ | ⟨-, -, hn⟩
      · exact absurd (hj' ▸ he) (hk j hj x y)
      · rw [ht'] at he
        simp only [combCat, TermNode.cat.injEq] at he
        omega
      · rw [hn] at he; cases he
      · exact absurd (hj' ▸ he) (hk j hj x y)
      · rw [ht'] at he
        simp only [combCat, TermNode.cat.injEq] at he
        unfold combLen at hu ⊢
        split_ifs at hu ⊢ <;> omega
      · rw [hn] at he; cases he

/-- **The nodes below an entry of a comb are line nodes when those of its atoms are.** -/
theorem CombIn.term_line (lineN : ℕ → Prop) (h : CombIn es b ρ as)
    (hk : ∀ j < as.length, ∀ x y, (termEntry as j).1 ≠ .cat x y)
    (hl : ∀ j < as.length, ∀ i k bb, (termEntry as j).1 = .ref i k bb → lineN i) {u : ℕ} (hb : b ≤ u)
    (hu : u < b + combLen as.length) : TermLine es lineN u := by
  intro v i k bb hv hr
  obtain ⟨hb', hu'⟩ := h.below hk hv hb hu
  rcases h.cases hb' hu' with ⟨j, hj, -, hj'⟩ | ⟨t, -, -, ht'⟩ | ⟨-, -, hn⟩
  · exact hl j hj i k bb (hj' ▸ hr)
  · rw [ht'] at hr; cases hr
  · rw [hn] at hr; cases hr

end InComb

/-! ## The words of the entries -/

section Words

variable {G : Type} {N q : ℕ} (es : List (TermEntry R H)) (P : DecoProgram) (rd : (Fin N → Fin q) → DecoReading R)
  (left : G → R.Perms) (slotOf : (a : Fin R.letters) → ℕ → (Fin N → Fin q) → Fin (R.readerCount a))
  (mem : ℕ → (Fin N → Fin q) → G)

/-- **The word of an entry at a tuple** (Lemma 14.37): the empty word, the letter of the entry at the slot read for it,
the node of the program under the member read for it in its orientation, the concatenation of the words of two earlier
entries. -/
def termWordOf (u : ℕ) (z : Fin N → Fin q) : SelWord R :=
  match (termEntry es u).1 with
  | .nil => []
  | .letter a k => [⟨a, slotOf a k z⟩]
  | .ref i k b => DecoSel.den P (rd z) (.ref i (left (mem k z)) b)
  | .cat x y => if _h : x < u ∧ y < u then termWordOf x z ++ termWordOf y z else []
termination_by u
decreasing_by all_goals omega

/-- An empty term entry has the empty word. -/
theorem termWordOf_nil {u : ℕ} (h : (termEntry es u).1 = .nil) (z : Fin N → Fin q) :
    termWordOf es P rd left slotOf mem u z = [] := by
  rw [termWordOf]
  simp only [h]

/-- A letter term entry has the one-letter word. -/
theorem termWordOf_letter {u : ℕ} {a : Fin R.letters} {k : ℕ} (h : (termEntry es u).1 = .letter a k)
    (z : Fin N → Fin q) : termWordOf es P rd left slotOf mem u z = [⟨a, slotOf a k z⟩] := by
  rw [termWordOf]
  simp only [h]

/-- A reference term entry has the reference selection word. -/
theorem termWordOf_ref {u : ℕ} {i k : ℕ} {b : Bool} (h : (termEntry es u).1 = .ref i k b) (z : Fin N → Fin q) :
    termWordOf es P rd left slotOf mem u z = DecoSel.den P (rd z) (.ref i (left (mem k z)) b) := by
  rw [termWordOf]
  simp only [h]

/-- A concatenation term entry has the concatenated word. -/
theorem termWordOf_cat {u x y : ℕ} (h : (termEntry es u).1 = .cat x y) (hx : x < u) (hy : y < u) (z : Fin N → Fin q) :
    termWordOf es P rd left slotOf mem u z =
      termWordOf es P rd left slotOf mem x z ++ termWordOf es P rd left slotOf mem y z := by
  rw [termWordOf]
  simp only [h, hx, hy, and_self, ↓reduceDIte]

/-- **The word of a concatenation of a comb is the concatenation of the words of the atoms it joins** (Lemma 14.36): the
concatenation `t` of the comb of `n` atoms joins the atoms from `n - 2 - t` to `n - 1`. -/
theorem termWordOf_combCat {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (z : Fin N → Fin q) :
    ∀ t, t + 1 < as.length → termWordOf es P rd left slotOf mem (b + as.length + t) z =
      ((List.range (t + 2)).map fun s => termWordOf es P rd left slotOf mem (b + (as.length - 2 - t) + s) z).flatten
  | 0, ht => by
      have he := hc.cat ht
      rw [termWordOf_cat es P rd left slotOf mem (by rw [he]; rfl) (by omega) (by omega),
        show b + as.length + 0 - 1 = b + (as.length - 2 - 0) + 1 by omega, show List.range (0 + 2) = [0, 1] from rfl]
      simp
  | t + 1, ht => by
      have he := hc.cat ht
      rw [termWordOf_cat es P rd left slotOf mem (by rw [he]; rfl) (by omega) (by omega),
        show b + as.length + (t + 1) - 1 = b + as.length + t by omega, termWordOf_combCat hc z t (by omega)]
      conv_rhs => rw [show t + 1 + 2 = (t + 2) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
        List.map_map]
      congr 2
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      congr 1
      omega

end Words

/-! ## The shape of the entries of the blocks -/

section Shape

variable {r : ℕ} (rds : List (ℕ × List (Fin r))) (nP : ℕ)

/-- **The atoms of a comb**: nodes of the program before `nP` and letters, read by readings in range. -/
def AtomsShape (as : List (TermEntry R H)) : Prop :=
  ∀ e ∈ as, (∃ i k b, e.1 = .ref i k b ∧ i < nP ∧ k < rds.length) ∨ (∃ a k, e.1 = .letter a k ∧ k < rds.length)

/-- Each atom of an atom-shaped list is a reference entry with valid indices or a letter entry with
    a valid reading index. -/
theorem AtomsShape.atom {as : List (TermEntry R H)} (h : AtomsShape rds nP as) {j : ℕ} (hj : j < as.length) :
    (∃ i k b, (termEntry as j).1 = .ref i k b ∧ i < nP ∧ k < rds.length) ∨
      (∃ a k, (termEntry as j).1 = .letter a k ∧ k < rds.length) := by
  rw [termEntry_eq as hj]
  exact h _ (List.getElem_mem hj)

/-- **The entries of the blocks have the shape of a term** (`TermShape`): the concatenations of the combs name earlier
entries, and the atoms name nodes before `nP` and readings in range. -/
theorem termShape_blocksEntries (bs : List (Option (TermBlock R H)))
    (h : ∀ b ρ as, BlockComb bs b ρ as → AtomsShape rds nP as) : TermShape rds (blocksEntries bs) nP := by
  have loc : ∀ u < (blocksEntries bs).length,
      ∃ b ρ as, BlockComb bs b ρ as ∧ CombIn (blocksEntries bs) b ρ as ∧ b ≤ u ∧ u < b + combLen as.length :=
    fun u hu => by
      obtain ⟨b, ρ, as, hbc, h₁, h₂⟩ := exists_blockComb bs hu
      exact ⟨b, ρ, as, hbc, combIn_of_blockComb bs hbc, h₁, h₂⟩
  refine ⟨fun u hu x y hn => ?_, fun u hu i k b hn => ?_, fun u hu a k hn => ?_⟩
  · obtain ⟨b, ρ, as, hbc, hc, h₁, h₂⟩ := loc u hu
    rcases hc.cases h₁ h₂ with ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩
    · rw [he] at hn
      rcases (h b ρ as hbc).atom rds nP hj with ⟨i, k, b', hk, -⟩ | ⟨a, k, hk, -⟩ <;> rw [hk] at hn <;>
        exact absurd hn (by simp)
    · rw [he] at hn
      simp only [combCat, TermNode.cat.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      omega
    · rw [he] at hn
      exact absurd hn (by simp)
  · obtain ⟨b', ρ, as, hbc, hc, h₁, h₂⟩ := loc u hu
    rcases hc.cases h₁ h₂ with ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩
    · rw [he] at hn
      rcases (h b' ρ as hbc).atom rds nP hj with ⟨i', k', b'', hk, hi, hk'⟩ | ⟨a, k', hk, -⟩ <;> rw [hk] at hn
      · simp only [TermNode.ref.injEq] at hn
        obtain ⟨rfl, rfl, rfl⟩ := hn
        exact ⟨hi, hk'⟩
      · exact absurd hn (by simp)
    · rw [he] at hn
      exact absurd hn (by simp [combCat])
    · rw [he] at hn
      exact absurd hn (by simp)
  · obtain ⟨b', ρ, as, hbc, hc, h₁, h₂⟩ := loc u hu
    rcases hc.cases h₁ h₂ with ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩
    · rw [he] at hn
      rcases (h b' ρ as hbc).atom rds nP hj with ⟨i', k', b'', hk, -⟩ | ⟨a', k', hk, hk'⟩ <;> rw [hk] at hn
      · exact absurd hn (by simp)
      · simp only [TermNode.letter.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        exact hk'
    · rw [he] at hn
      exact absurd hn (by simp [combCat])
    · rw [he] at hn
      exact absurd hn (by simp)

end Shape

/-! ## The laws of the entries of the blocks -/

section Laws

/-- **Every entry of the blocks is an atom, a concatenation or the empty word of a comb of the blocks.** -/
theorem exists_blockComb_cases (bs : List (Option (TermBlock R H))) {u : ℕ} (hu : u < (blocksEntries bs).length) :
    ∃ b ρ as, BlockComb bs b ρ as ∧ CombIn (blocksEntries bs) b ρ as ∧
      ((∃ j, j < as.length ∧ u = b + j ∧ termEntry (blocksEntries bs) u = termEntry as j) ∨
        (∃ t, t + 1 < as.length ∧ u = b + as.length + t ∧ termEntry (blocksEntries bs) u = combCat ρ b as t) ∨
        (as = [] ∧ u = b ∧ termEntry (blocksEntries bs) u = (.nil, ρ, ρ))) := by
  obtain ⟨b, ρ, as, hbc, h₁, h₂⟩ := exists_blockComb bs hu
  have hc := combIn_of_blockComb bs hbc
  exact ⟨b, ρ, as, hbc, hc, hc.cases h₁ h₂⟩

/-- An atom of a comb is a member of the comb. -/
theorem termEntry_mem {as : List (TermEntry R H)} {j : ℕ} (hj : j < as.length) : termEntry as j ∈ as := by
  rw [termEntry_eq as hj]
  exact List.getElem_mem hj

/-- **The atoms of a comb are nodes of the program and letters.** -/
def AtomsKinds (as : List (TermEntry R H)) : Prop :=
  ∀ e ∈ as, (∃ i k b, e.1 = .ref i k b) ∨ (∃ a k, e.1 = .letter a k)

/-- **The concatenations of the entries of the blocks name earlier entries** when the atoms are nodes and letters. -/
theorem catEarlier_blocksEntries (bs : List (Option (TermBlock R H)))
    (h : ∀ b ρ as, BlockComb bs b ρ as → AtomsKinds as) :
    ∀ u < (blocksEntries bs).length, ∀ x y, (termEntry (blocksEntries bs) u).1 = .cat x y → x < u ∧ y < u := by
  intro u hu x y hn
  obtain ⟨b, ρ, as, hbc, -, ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩⟩ := exists_blockComb_cases bs hu
  · rw [he] at hn
    rcases h b ρ as hbc _ (termEntry_mem hj) with ⟨i, k, b', hk⟩ | ⟨a, k, hk⟩ <;> rw [hk] at hn <;>
      exact absurd hn (by simp)
  · rw [he] at hn
    simp only [combCat, TermNode.cat.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    omega
  · rw [he] at hn
    exact absurd hn (by simp)

/-- **The right child of a concatenation of a comb**: the last atom for `t = 0`, the concatenation `t - 1` otherwise; at
the right lift of the comb and the left lift of the atom `n - 1 - t`, when the last atom ends at the right lift. -/
theorem CombIn.right_child {es : List (TermEntry R H)} {b : ℕ} {ρ : H} {as : List (TermEntry R H)}
    (hc : CombIn es b ρ as) (hlast : as ≠ [] → (termEntry as (as.length - 1)).2.1 = ρ) {t : ℕ}
    (ht : t + 1 < as.length) :
    (termEntry es (b + as.length + t - 1)).2 = (ρ, (termEntry as (as.length - 1 - t)).2.2) := by
  rcases t with _ | t
  · have hne : as ≠ [] := fun h => by rw [h] at ht; simp at ht
    rw [show b + as.length + 0 - 1 = b + (as.length - 1) by omega, hc.atom (by omega), Nat.sub_zero]
    exact Prod.ext (hlast hne) rfl
  · rw [show b + as.length + (t + 1) - 1 = b + as.length + t by omega, hc.cat (by omega),
      show as.length - 1 - (t + 1) = as.length - 2 - t by omega]
    rfl

variable {laws : R.Laws} {n : ℕ} {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)
  {G : Type} (ok : H → Fin M.blocks → Bool) {r : ℕ} (rds : List (ℕ × List (Fin r)))
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  {N q : ℕ} (P : DecoProgram) (rd : (Fin N → Fin q) → DecoReading R) (D : (Fin N → Fin q) → Prop)
  (llift : ℕ → Bool → H → H) (okT : ℕ → Bool → H → G → Fin M.blocks → Bool) (left : G → R.Perms)
  (slotOf : (a : Fin R.letters) → ℕ → (Fin N → Fin q) → Fin (R.readerCount a)) (mem : ℕ → (Fin N → Fin q) → G)
  (lab : ℕ → (Fin N → Fin q) → Fin r) (lineN : ℕ → Prop)

/-- **The laws of the atoms of a comb at the right lift `ρ`** (Section 12): a letter reads a slot of its
letter, coded in the values of its reading and labelled by its code; a node of the program has its left lift from its
right lift, reads a member coded in the values of its reading and labelled by its code, and passes the condition of its
right lift to the word table at the member when it is a line node; the atoms are nodes and letters, every atom ends at
the left lift of the next and the last at `ρ`. -/
structure AtomLaws (ρ : H) (as : List (TermEntry R H)) : Prop where
  kinds : AtomsKinds as
  letter : ∀ e ∈ as, ∀ a k, e.1 = .letter a k → ∀ z, D z →
    slotVal ⟨a, slotOf a k z⟩ ∈ (rds.getD k (0, [])).2 ∧ lab (rds.getD k (0, [])).1 z = slotVal ⟨a, slotOf a k z⟩
  ref : ∀ e ∈ as, ∀ i k b, e.1 = .ref i k b → e.2.2 = llift i b e.2.1 ∧
    (∀ z, D z → pairVal (mem k z) ∈ (rds.getD k (0, [])).2 ∧ lab (rds.getD k (0, [])).1 z = pairVal (mem k z)) ∧
    ∀ c, ok e.2.1 c = true → lineN i → ∀ z, D z → okT i b e.2.1 (mem k z) c = true
  chain : ∀ j, j + 1 < as.length → (termEntry as j).2.1 = (termEntry as (j + 1)).2.2
  last : as ≠ [] → (termEntry as (as.length - 1)).2.1 = ρ

/-- **The laws of the term of the entries of the blocks** (`TermLaws`; Lemmas 14.34 and 14.36): from the laws
of the atoms of the combs of the blocks, the representatives of the classes satisfying the condition, and, at every
concatenation of a comb at a block satisfying the condition, the classes closed along the word of its right child and
congruent along the word of its atom; the condition of the word tables fails at the nodes that are not line nodes.
-/
theorem termLaws_blocksEntries (bs : List (Option (TermBlock R H)))
    (hatoms : ∀ b ρ as, BlockComb bs b ρ as →
      AtomLaws ok rds slotVal pairVal D llift okT slotOf mem lab lineN ρ as)
    (hoff : ∀ i b l m c, ¬ lineN i → okT i b l m c = false)
    (hrep : ∀ K' : Fin VC.classes, ok (VC.rep K').1 (VC.rep K').2 = true)
    (hcat : ∀ b ρ as, BlockComb bs b ρ as → ∀ t, t + 1 < as.length → ∀ c, ok ρ c = true → ∀ z, D z →
      (∀ d, M.leftOf (termWordOf (blocksEntries bs) P rd left slotOf mem (b + as.length + t - 1) z) c = some d →
        (VC.classOf (termEntry as (as.length - 1 - t)).2.2 d).isSome) ∧
      ∀ c₁ c₂ : Fin M.blocks, VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₁ =
          VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₂ →
        (VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₁).isSome →
        (M.leftOf (termWordOf (blocksEntries bs) P rd left slotOf mem (b + (as.length - 2 - t)) z) c₁).bind
            (VC.classOf (termEntry as (as.length - 2 - t)).2.2) =
          (M.leftOf (termWordOf (blocksEntries bs) P rd left slotOf mem (b + (as.length - 2 - t)) z) c₂).bind
            (VC.classOf (termEntry as (as.length - 2 - t)).2.2)) :
    TermLaws VC ok rds slotVal pairVal (blocksEntries bs) P rd D llift okT left
      (termWordOf (blocksEntries bs) P rd left slotOf mem) mem lab lineN := by
  have hearly := catEarlier_blocksEntries bs fun b ρ as h => (hatoms b ρ as h).kinds
  -- an atom entry of a given kind is an atom of a comb
  have hatom : ∀ u < (blocksEntries bs).length, (∀ x y, (termEntry (blocksEntries bs) u).1 ≠ .cat x y) →
      (termEntry (blocksEntries bs) u).1 ≠ .nil →
      ∃ b ρ as, BlockComb bs b ρ as ∧ termEntry (blocksEntries bs) u ∈ as := by
    intro u hu hc hn
    obtain ⟨b, ρ, as, hbc, -, ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩⟩ := exists_blockComb_cases bs hu
    · exact ⟨b, ρ, as, hbc, by rw [he]; exact termEntry_mem hj⟩
    · exact absurd (by rw [he]; rfl) (hc _ _)
    · exact absurd (by rw [he]) hn
  have hcatE : ∀ u < (blocksEntries bs).length, ∀ x y, (termEntry (blocksEntries bs) u).1 = .cat x y →
      ∃ b ρ as t, BlockComb bs b ρ as ∧ CombIn (blocksEntries bs) b ρ as ∧ t + 1 < as.length ∧
        u = b + as.length + t ∧ x = b + (as.length - 2 - t) ∧ y = b + as.length + t - 1 ∧
        termEntry (blocksEntries bs) u = combCat ρ b as t := by
    intro u hu x y hn
    obtain ⟨b, ρ, as, hbc, hc, ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨-, rfl, he⟩⟩ := exists_blockComb_cases bs hu
    · rw [he] at hn
      rcases (hatoms b ρ as hbc).kinds _ (termEntry_mem hj) with ⟨i, k, b', hk⟩ | ⟨a, k, hk⟩ <;> rw [hk] at hn <;>
        exact absurd hn (by simp)
    · have hn' := hn
      rw [he] at hn'
      simp only [combCat, TermNode.cat.injEq] at hn'
      exact ⟨b, ρ, as, t, hbc, hc, ht, rfl, hn'.1.symm, hn'.2.symm, he⟩
    · rw [he] at hn
      exact absurd hn (by simp)
  refine ⟨fun u _ hn z _ => termWordOf_nil _ P rd left slotOf mem hn z, fun u hu a k hn z hz => ?_,
    fun u _ i k b hn z _ => termWordOf_ref _ P rd left slotOf mem hn z, fun u hu x y hn z _ => ?_,
    fun u hu i k b hn z hz => ?_, fun u hu i k b hn => ?_, fun u hu x y hn => ?_, fun u hu i k b hn c hc hl z hz => ?_,
    fun u hu x y hn c hc => ?_, fun u hu x y hn c hc z hz d hd => ?_, fun u hu x y hn c hc z hz c₁ c₂ e₁ e₂ => ?_,
    hoff⟩
  · -- a letter
    obtain ⟨b, ρ, as, hbc, hmem⟩ := hatom u hu (fun x y h => by rw [hn] at h; exact absurd h (by simp))
      (by rw [hn]; simp)
    exact ⟨slotOf a k z, termWordOf_letter _ P rd left slotOf mem hn z,
      (hatoms b ρ as hbc).letter _ hmem a k hn z hz⟩
  · -- a concatenation
    obtain ⟨hx, hy⟩ := hearly u hu x y hn
    exact termWordOf_cat _ P rd left slotOf mem hn hx hy z
  · -- the reading of a member
    obtain ⟨b', ρ, as, hbc, hmem⟩ := hatom u hu (fun x y h => by rw [hn] at h; exact absurd h (by simp))
      (by rw [hn]; simp)
    exact ((hatoms b' ρ as hbc).ref _ hmem i k b hn).2.1 z hz
  · -- the left lift of a node
    obtain ⟨b', ρ, as, hbc, hmem⟩ := hatom u hu (fun x y h => by rw [hn] at h; exact absurd h (by simp))
      (by rw [hn]; simp)
    exact ((hatoms b' ρ as hbc).ref _ hmem i k b hn).1
  · -- the left lift of a concatenation
    obtain ⟨b, ρ, as, t, hbc, hcomb, ht, rfl, rfl, rfl, he⟩ := hcatE u hu x y hn
    rw [he, hcomb.atom (by omega)]
    rfl
  · -- the condition at a node
    obtain ⟨b', ρ, as, hbc, hmem⟩ := hatom u hu (fun x y h => by rw [hn] at h; exact absurd h (by simp))
      (by rw [hn]; simp)
    exact ((hatoms b' ρ as hbc).ref _ hmem i k b hn).2.2 c hc hl z hz
  · -- the condition at a concatenation
    obtain ⟨b, ρ, as, t, hbc, hcomb, ht, rfl, rfl, rfl, he⟩ := hcatE u hu x y hn
    have hy := hcomb.right_child (hatoms b ρ as hbc).last ht
    have hx := hcomb.atom (j := as.length - 2 - t) (by omega)
    have hch := (hatoms b ρ as hbc).chain (as.length - 2 - t) (by omega)
    rw [he] at hc
    rw [hy]
    refine ⟨hc, fun K' hK' => ?_⟩
    rw [hx, hch, show as.length - 2 - t + 1 = as.length - 1 - t by omega, ← hK']
    exact hrep K'
  · -- the closure along the right child
    obtain ⟨b, ρ, as, t, hbc, hcomb, ht, rfl, rfl, rfl, he⟩ := hcatE u hu x y hn
    have hy := hcomb.right_child (hatoms b ρ as hbc).last ht
    rw [he] at hc
    rw [hy]
    exact (hcat b ρ as hbc t ht c hc z hz).1 d hd
  · -- the congruence along the atom
    obtain ⟨b, ρ, as, t, hbc, hcomb, ht, rfl, rfl, rfl, he⟩ := hcatE u hu x y hn
    have hy := hcomb.right_child (hatoms b ρ as hbc).last ht
    have hx := hcomb.atom (j := as.length - 2 - t) (by omega)
    rw [he] at hc
    rw [hy] at e₁ e₂
    rw [hx]
    exact (hcat b ρ as hbc t ht c hc z hz).2 c₁ c₂ e₁ e₂

end Laws

end SymPlGH.Evaluation.Odd.Record
