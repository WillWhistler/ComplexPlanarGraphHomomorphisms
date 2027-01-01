module

public import SymPlGH.Even.Direct.TD.TDOracleMixP
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermOpsProgram

/-!
# The typed oracle table of the route as a program: the island leaves

Lemma 14.37 at the typed datum (Lemmas 14.24, 14.34 and 14.37). At the leaf of an island
core the readers of every target letter `y` sit at `m, π m, π m, m`, `π` the permutation of `y` and `m` running along
the target word from the left lift of the node: the value is typed at the lifts `leafLiftsL m (leafFirsts V)`, `V` the
permutations of the letters of the value (`valuePerms`), every block of four letters read with the permutation of its
first letter.

The words of the program are never expanded: a reference stands for a word of the program, whose length may be
exponential in the size of the program. The lift read at a letter `q` of the value is computed from the positions
alone (`leafLift_eq`): it is `m` moved by the permutations of the events below `4 c(q)`, `c(q)` the block that `q`
reads (`leafBlock`), where the events are the letters at positions `≡ 0 (mod 4)` inside explicit words and the starts
`≡ 0 (mod 4)` of the references with letters (`valueEvents`). These are the only letters at a block start whose
permutation in `V` can differ from `1`, since a reference carries the permutation of its word at its first letter and
`1` at the others. The offsets of the tokens are sums of their numbers of letters (`tokOffsets`), so the table of the
route is computed in polynomial time (`leafToksProgram`, `tdOTabMixP`, `tdOTabMixProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)

/-! ## Products along positions -/

section Products

variable {H : Type} [Group H]

/-- **The block whose lift a letter of an island leaf reads**: the first and the last letter of block `b` read the lift
`m_b` of the block, its two middle letters the lift `π_b m_b = m_(b+1)`. -/
def leafBlock (q : ℕ) : ℕ := q / 4 + if q % 4 = 1 ∨ q % 4 = 2 then 1 else 0

/-- The leaf block of `q + 4` is one more than that of `q`. -/
theorem leafBlock_add_four (q : ℕ) : leafBlock (q + 4) = leafBlock q + 1 := by
  have h1 : (q + 4) / 4 = q / 4 + 1 := by omega
  have h2 : (q + 4) % 4 = q % 4 := by omega
  simp only [leafBlock, h1, h2]
  omega

/-- **The lifts of an island leaf at a position**: the lift moved by the permutations of the blocks before the block the
position reads, `1` past the blocks. -/
theorem getD_leafLiftsL : ∀ (m : H) (πs : List H) (q : ℕ),
    (leafLiftsL m πs).getD q 1 = if q < 4 * πs.length then (πs.take (leafBlock q)).reverse.prod * m else 1
  | m, [], q => by simp [leafLiftsL]
  | m, π :: πs, q => by
      rcases Nat.lt_or_ge q 4 with hq | hq
      · have hl : q < 4 * (π :: πs).length := by simp only [List.length_cons]; omega
        rw [ite_eq_left hl]
        interval_cases q <;> simp [leafLiftsL, leafBlock]
      · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 4 := ⟨q - 4, by omega⟩
        have ih := getD_leafLiftsL (π * m) πs q
        have hg : (leafLiftsL m (π :: πs)).getD (q + 4) 1 = (leafLiftsL (π * m) πs).getD q 1 := by
          simp [leafLiftsL]
        rw [hg, ih, leafBlock_add_four, List.take_succ_cons, List.reverse_cons, List.prod_append,
          List.prod_singleton, List.length_cons]
        by_cases h : q < 4 * πs.length
        · rw [ite_eq_left h, ite_eq_left (by omega), mul_assoc]
        · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- There is one leaf first per block of four. -/
theorem length_leafFirsts (ps : List H) : (leafFirsts ps).length = (ps.length + 3) / 4 := by
  simp [leafFirsts]

/-- A prefix of the leaf firsts reads every fourth entry. -/
theorem take_leafFirsts (ps : List H) (c : ℕ) (hc : c ≤ (ps.length + 3) / 4) :
    (leafFirsts ps).take c = (List.range c).map fun b => ps.getD (4 * b) 1 := by
  rw [leafFirsts, ← List.map_take, List.take_range, Nat.min_eq_left hc]

/-- **The lift at a letter of an island leaf** is the lift moved by the permutations of the first letters of the
blocks before the block that the letter reads. -/
theorem getD_leafLiftsL_leafFirsts (m : H) (ps : List H) (q : ℕ) (hq : q < ps.length) :
    (leafLiftsL m (leafFirsts ps)).getD q 1 =
      ((List.range (leafBlock q)).map fun b => ps.getD (4 * b) 1).reverse.prod * m := by
  have hb : leafBlock q ≤ (ps.length + 3) / 4 := by
    unfold leafBlock
    split_ifs <;> omega
  rw [getD_leafLiftsL, length_leafFirsts, ite_eq_left (by omega), take_leafFirsts ps _ hb]

/-- The reversed product over the range of `n + 1` puts the last value first. -/
theorem prod_reverse_range_succ (f : ℕ → H) (n : ℕ) :
    ((List.range (n + 1)).map f).reverse.prod = f n * ((List.range n).map f).reverse.prod := by
  rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]

/-- The entries of a list at the starts of its blocks of four, `1` at the other positions. -/
def blockStarts (ps : List H) (p : ℕ) : H := if p % 4 = 0 then ps.getD p 1 else 1

/-- **The product of the first letters of the blocks is the product over all positions of the entries at block
starts.** -/
theorem prod_range_blockStarts (ps : List H) : ∀ c : ℕ,
    ((List.range (4 * c)).map (blockStarts ps)).reverse.prod =
      ((List.range c).map fun b => ps.getD (4 * b) 1).reverse.prod
  | 0 => rfl
  | c + 1 => by
      have e : 4 * (c + 1) = 4 * c + 1 + 1 + 1 + 1 := by ring
      have b1 : blockStarts ps (4 * c + 1) = 1 := by
        rw [blockStarts, ite_eq_right (by omega)]
      have b2 : blockStarts ps (4 * c + 1 + 1) = 1 := by
        rw [blockStarts, ite_eq_right (by omega)]
      have b3 : blockStarts ps (4 * c + 1 + 1 + 1) = 1 := by
        rw [blockStarts, ite_eq_right (by omega)]
      have b0 : blockStarts ps (4 * c) = ps.getD (4 * c) 1 := by
        rw [blockStarts, ite_eq_left (by omega)]
      rw [e, prod_reverse_range_succ, prod_reverse_range_succ, prod_reverse_range_succ, prod_reverse_range_succ,
        b1, b2, b3, b0, prod_range_blockStarts ps c, prod_reverse_range_succ (fun b => ps.getD (4 * b) 1) c]
      simp

/-- **Positions in increasing order split at every position**: the entries below `n + 1` are those below `n`, then
those at `n`. -/
theorem filter_lt_succ_of_pairwise {β : Type} : ∀ (E : List (ℕ × β)), E.Pairwise (fun a b => a.1 < b.1) →
    ∀ n : ℕ, E.filter (fun e => e.1 < n + 1) = E.filter (fun e => e.1 < n) ++ E.filter (fun e => e.1 = n)
  | [], _, _ => rfl
  | e :: E, h, n => by
      rw [List.pairwise_cons] at h
      obtain ⟨he, hE⟩ := h
      have ih := filter_lt_succ_of_pairwise E hE n
      rcases Nat.lt_trichotomy e.1 n with h1 | h1 | h1
      · have h2 : e.1 < n + 1 := by omega
        have h3 : e.1 ≠ n := by omega
        simp only [List.filter_cons, h1, h2, h3, decide_true, decide_false, ite_true, ih, List.cons_append]
        simp
      · have hn1 : E.filter (fun e => e.1 < n + 1) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have hn2 : E.filter (fun e => e.1 < n) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have hn3 : E.filter (fun e => e.1 = n) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have h2 : e.1 < n + 1 := by omega
        have h3 : ¬ e.1 < n := by omega
        simp only [List.filter_cons, h1, h2, h3, decide_true, decide_false, ite_true, hn1, hn2, hn3]
        simp
      · have hn1 : E.filter (fun e => e.1 < n + 1) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have hn2 : E.filter (fun e => e.1 < n) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have hn3 : E.filter (fun e => e.1 = n) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by have := he a ha; simp; omega
        have h2 : ¬ e.1 < n + 1 := by omega
        have h3 : ¬ e.1 < n := by omega
        have h4 : e.1 ≠ n := by omega
        simp only [List.filter_cons, h2, h3, h4, decide_false, hn1, hn2, hn3]
        simp

/-- The entries at one position of a list of positions in increasing order: none or one. -/
theorem prod_filter_eq_of_pairwise (F : ℕ → H) (E : List (ℕ × H)) (hs : E.Pairwise (fun a b => a.1 < b.1))
    (hv : ∀ e ∈ E, F e.1 = e.2) (h1 : ∀ p, (∀ e ∈ E, e.1 ≠ p) → F p = 1) (n : ℕ) :
    ((E.filter fun e => e.1 = n).map Prod.snd).reverse.prod = F n := by
  have hp : (E.filter fun e => e.1 = n).Pairwise (fun a b => a.1 < b.1) := hs.sublist List.filter_sublist
  have hm : ∀ e ∈ E.filter (fun e => e.1 = n), e ∈ E ∧ e.1 = n := fun e he => by
    simpa using List.mem_filter.mp he
  generalize hf : E.filter (fun e => e.1 = n) = l at hp hm ⊢
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · have hne : ∀ e ∈ E, e.1 ≠ n := by
      intro e he hen
      have : e ∈ E.filter (fun e => e.1 = n) := List.mem_filter.mpr ⟨he, by simpa using hen⟩
      rw [hf] at this
      simp at this
    simp [h1 n hne]
  · obtain ⟨haE, han⟩ := hm a (by simp)
    subst han
    simp [hv a haE]
  · obtain ⟨_, han⟩ := hm a (by simp)
    obtain ⟨_, hbn⟩ := hm b (by simp)
    have := List.rel_of_pairwise_cons hp (by simp : b ∈ b :: rest)
    omega

/-- **A product along positions in increasing order**: for a function that is `1` off the positions of a list in
increasing order and agrees with it on them, its product over the positions below `n`, later positions on the left, is
the product of the list below `n`. -/
theorem prod_range_eq_prod_filter (F : ℕ → H) (E : List (ℕ × H)) (hs : E.Pairwise (fun a b => a.1 < b.1))
    (hv : ∀ e ∈ E, F e.1 = e.2) (h1 : ∀ p, (∀ e ∈ E, e.1 ≠ p) → F p = 1) : ∀ n : ℕ,
    ((List.range n).map F).reverse.prod = ((E.filter fun e => e.1 < n).map Prod.snd).reverse.prod
  | 0 => by
      have : E.filter (fun e => e.1 < 0) = [] := List.filter_eq_nil_iff.mpr fun a _ => by simp
      rw [this]
      simp
  | n + 1 => by
      rw [prod_reverse_range_succ, prod_range_eq_prod_filter F E hs hv h1 n, filter_lt_succ_of_pairwise E hs n,
        List.map_append, List.reverse_append, List.prod_append, prod_filter_eq_of_pairwise F E hs hv h1 n]

/-- **The lift after a list of permutations**, read at the end of the running lifts of the list followed by `1`. -/
theorem getD_runLifts_append_one : ∀ (m : H) (πs : List H),
    (runLifts m (πs ++ [1])).getD πs.length 1 = πs.reverse.prod * m
  | m, [] => by simp [runLifts]
  | m, π :: πs => by
      simp only [List.cons_append, runLifts, List.length_cons, List.getD_cons_succ]
      rw [getD_runLifts_append_one (π * m) πs]
      simp [mul_assoc]

/-- A list of singletons and empty lists, flattened, is a filter. -/
theorem flatMap_ite_singleton {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α,
    (l.flatMap fun a => if p a then [f a] else []) = (l.filter p).map f
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, flatMap_ite_singleton p f l, List.filter_cons]
      cases p a <;> simp

end Products

/-! ## The offsets of the tokens -/

section Offsets

variable {α : Type}

/-- **The offsets of the letters of a list of tokens** from an offset: every token at the offset after the letters of
the tokens before it. -/
def tokOffsets (len : α → ℕ) : ℕ → List α → List ℕ
  | _, [] => []
  | o, t :: ts => o :: tokOffsets len (o + len t) ts

/-- There is one token offset per token. -/
theorem length_tokOffsets (len : α → ℕ) : ∀ (o : ℕ) (ts : List α), (tokOffsets len o ts).length = ts.length
  | _, [] => rfl
  | o, t :: ts => by simp [tokOffsets, length_tokOffsets len _ ts]

/-- The token offset at `i` is the start plus the lengths of the earlier tokens. -/
theorem getElem_tokOffsets (len : α → ℕ) : ∀ (o : ℕ) (ts : List α) (i : ℕ) (h : i < (tokOffsets len o ts).length),
    (tokOffsets len o ts)[i] = o + ((ts.map len).take i).sum
  | _, [], i, h => by simp [tokOffsets] at h
  | o, t :: ts, 0, _ => by simp [tokOffsets]
  | o, t :: ts, i + 1, h => by
      simp only [tokOffsets, List.getElem_cons_succ]
      rw [getElem_tokOffsets len (o + len t) ts i]
      simp [List.take_succ_cons, Nat.add_assoc]

/-- **Every token ends within the letters of the list**: its offset plus its number of letters is at most the number
of all letters. -/
theorem mem_zip_tokOffsets (len : α → ℕ) : ∀ (o : ℕ) (ts : List α) (p : ℕ × α), p ∈ (tokOffsets len o ts).zip ts →
    o ≤ p.1 ∧ p.1 + len p.2 ≤ o + (ts.map len).sum
  | _, [], p, h => by simp [tokOffsets] at h
  | o, t :: ts, p, h => by
      simp only [tokOffsets, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · obtain ⟨h1, h2⟩ := mem_zip_tokOffsets len (o + len t) ts p h
        simp only [List.map_cons, List.sum_cons]
        omega

/-- The token offsets of mapped tokens are those of the composed length. -/
theorem tokOffsets_map {β : Type} (len : β → ℕ) (g : α → β) : ∀ (o : ℕ) (ts : List α),
    tokOffsets len o (ts.map g) = tokOffsets (fun t => len (g t)) o ts
  | _, [] => rfl
  | o, t :: ts => by simp [tokOffsets, tokOffsets_map len g _ ts]

/-- **The offsets as sums of the numbers of letters of the tokens before.** -/
theorem map_mapIdx_sum_take (len : α → ℕ) (ts : List α) :
    (ts.mapIdx fun k t => (k, t)).map (fun p => ((ts.map len).take p.1).sum) = tokOffsets len 0 ts := by
  apply List.ext_getElem
  · simp [length_tokOffsets]
  · intro i h1 h2
    rw [getElem_tokOffsets]
    simp

end Offsets

/-! ## The events of an island leaf -/

section Events

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **The events of an explicit word from an offset**: its letters at the positions `≡ 0 (mod 4)`, with their
permutations. -/
def litEvents : ℕ → SelWord R₀ → List (ℕ × H)
  | _, [] => []
  | o, x :: xs => (if o % 4 = 0 then [(o, T.σ x.1)] else []) ++ litEvents (o + 1) xs

/-- **The events of a token at an offset**: those of an explicit word; the start of a reference with letters when it is
`≡ 0 (mod 4)`, with the permutation of its word; none for a concatenation and a duplicated reference. -/
def tokEvents (o : ℕ) (t : DecoTok R₀ RT.Perms) : List (ℕ × H) :=
  if t.1 = 0 then litEvents T o t.2.1
  else if t.1 = 1 then (if o % 4 = 0 ∧ tokLen P t ≠ 0 then [(o, tokPerm T lo P t)] else [])
  else []

/-- **The events of a list of tokens from an offset**, token by token. -/
def valueEvents : ℕ → List (DecoTok R₀ RT.Perms) → List (ℕ × H)
  | _, [] => []
  | o, t :: ts => tokEvents T lo P o t ++ valueEvents (o + tokLen P t) ts

/-- There is one token permutation per letter of the token. -/
theorem length_tokPerms (t : DecoTok R₀ RT.Perms) : (tokPerms T lo P t).length = tokLen P t := by
  unfold tokPerms tokLen
  split_ifs <;> simp

/-- There is one value permutation per letter of the value. -/
theorem length_valuePerms (ts : List (DecoTok R₀ RT.Perms)) :
    (valuePerms T lo P ts).length = (ts.map (tokLen P)).sum := by
  simp [valuePerms, List.length_flatMap, length_tokPerms]

/-- The entry of a list after a prefix. -/
theorem getD_append_right' {β : Type} (l l' : List β) (d : β) (n : ℕ) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The entry of a list before a suffix. -/
theorem getD_append_left' {β : Type} (l l' : List β) (d : β) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- **The events of an explicit word**: in increasing order, at positions `≡ 0 (mod 4)` within the word, with the
permutations of their letters, and at every such position. -/
theorem litEvents_spec : ∀ (o : ℕ) (xs : SelWord R₀),
    (litEvents T o xs).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ e ∈ litEvents T o xs, o ≤ e.1 ∧ e.1 < o + xs.length ∧ e.1 % 4 = 0 ∧
      ((xs.map Sigma.fst).map T.σ).getD (e.1 - o) 1 = e.2) ∧
    (∀ p, o ≤ p → p < o + xs.length → p % 4 = 0 → ∃ e ∈ litEvents T o xs, e.1 = p)
  | o, [] => by
      refine ⟨by simp [litEvents], by simp [litEvents], ?_⟩
      intro p h1 h2
      simp at h2
      omega
  | o, x :: xs => by
      obtain ⟨h1, h2, h3⟩ := litEvents_spec (o + 1) xs
      refine ⟨?_, ?_, ?_⟩
      · rw [litEvents, List.pairwise_append]
        refine ⟨by split_ifs <;> simp, h1, ?_⟩
        intro a ha b hb
        split_ifs at ha with h
        · rw [List.mem_singleton] at ha
          subst ha
          have := (h2 b hb).1
          simp only
          omega
        · simp at ha
      · intro e he
        rw [litEvents, List.mem_append] at he
        rcases he with he | he
        · split_ifs at he with h
          · rw [List.mem_singleton] at he
            subst he
            simp [h]
          · simp at he
        · obtain ⟨a1, a2, a3, a4⟩ := h2 e he
          refine ⟨by omega, by simp only [List.length_cons]; omega, a3, ?_⟩
          have : e.1 - o = (e.1 - (o + 1)) + 1 := by omega
          rw [this]
          simpa using a4
      · intro p hp1 hp2 hp3
        rcases Nat.eq_or_lt_of_le hp1 with h | h
        · subst h
          exact ⟨(o, T.σ x.1), by simp [litEvents, hp3], rfl⟩
        · obtain ⟨e, he, rfl⟩ := h3 p (by omega) (by simp only [List.length_cons] at hp2; omega) hp3
          exact ⟨e, by rw [litEvents]; exact List.mem_append_right _ he, rfl⟩

/-- **The events of a token**: in increasing order, at positions `≡ 0 (mod 4)` within the token, with the permutations
of their letters; at every other position `≡ 0 (mod 4)` within the token the permutation is `1`. -/
theorem tokEvents_spec (o : ℕ) (t : DecoTok R₀ RT.Perms) :
    (tokEvents T lo P o t).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ e ∈ tokEvents T lo P o t, o ≤ e.1 ∧ e.1 < o + tokLen P t ∧ e.1 % 4 = 0 ∧
      (tokPerms T lo P t).getD (e.1 - o) 1 = e.2) ∧
    (∀ p, o ≤ p → p < o + tokLen P t → p % 4 = 0 → (∀ e ∈ tokEvents T lo P o t, e.1 ≠ p) →
      (tokPerms T lo P t).getD (p - o) 1 = 1) := by
  by_cases h0 : t.1 = 0
  · have hl : tokLen P t = t.2.1.length := by simp [tokLen, h0]
    have hp : tokPerms T lo P t = (t.2.1.map Sigma.fst).map T.σ := by simp [tokPerms, h0]
    have he : tokEvents T lo P o t = litEvents T o t.2.1 := by simp [tokEvents, h0]
    obtain ⟨s1, s2, s3⟩ := litEvents_spec T o t.2.1
    rw [hl, hp, he]
    refine ⟨s1, s2, ?_⟩
    intro p hp1 hp2 hp3 hne
    obtain ⟨e, hem, rfl⟩ := s3 p hp1 hp2 hp3
    exact absurd rfl (hne e hem)
  by_cases h1 : t.1 = 1
  · have hp : tokPerms T lo P t = (List.range (tokLen P t)).map fun i => if i = 0 then tokPerm T lo P t else 1 := by
      simp [tokPerms, h0, h1]
    have he : tokEvents T lo P o t =
        if o % 4 = 0 ∧ tokLen P t ≠ 0 then [(o, tokPerm T lo P t)] else [] := by
      simp [tokEvents, h0, h1]
    rw [hp, he]
    refine ⟨by split_ifs <;> simp, ?_, ?_⟩
    · intro e hem
      split_ifs at hem with hc
      · rw [List.mem_singleton] at hem
        subst hem
        refine ⟨le_refl _, by omega, hc.1, ?_⟩
        rw [Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp
      · simp at hem
    · intro p hp1 hp2 hp3 hne
      rcases Nat.eq_or_lt_of_le hp1 with h | h
      · subst h
        have hc : o % 4 = 0 ∧ tokLen P t ≠ 0 := ⟨hp3, by omega⟩
        rw [ite_eq_left hc] at hne
        exact absurd rfl (hne (o, tokPerm T lo P t) (by simp))
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [ite_eq_right (by omega)]
  · have hl : tokLen P t = 0 := by simp [tokLen, h0, h1]
    have he : tokEvents T lo P o t = [] := by simp [tokEvents, h0, h1]
    rw [he, hl]
    refine ⟨List.Pairwise.nil, by simp, ?_⟩
    intro p hp1 hp2
    omega

/-- **The events of a list of tokens**: in increasing order, at positions `≡ 0 (mod 4)` within the letters of the
list, with the permutations of their letters; at every other position `≡ 0 (mod 4)` the permutation is `1`. -/
theorem valueEvents_spec : ∀ (o : ℕ) (ts : List (DecoTok R₀ RT.Perms)),
    (valueEvents T lo P o ts).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ e ∈ valueEvents T lo P o ts, o ≤ e.1 ∧ e.1 < o + (valuePerms T lo P ts).length ∧ e.1 % 4 = 0 ∧
      (valuePerms T lo P ts).getD (e.1 - o) 1 = e.2) ∧
    (∀ p, o ≤ p → p % 4 = 0 → (∀ e ∈ valueEvents T lo P o ts, e.1 ≠ p) →
      (valuePerms T lo P ts).getD (p - o) 1 = 1)
  | o, [] => by
      refine ⟨by simp [valueEvents], by simp [valueEvents], ?_⟩
      intro p _ _ _
      simp [valuePerms]
  | o, t :: ts => by
      obtain ⟨t1, t2, t3⟩ := tokEvents_spec T lo P o t
      obtain ⟨v1, v2, v3⟩ := valueEvents_spec (o + tokLen P t) ts
      have hV : valuePerms T lo P (t :: ts) = tokPerms T lo P t ++ valuePerms T lo P ts := by
        simp [valuePerms]
      have hlen := length_tokPerms T lo P t
      refine ⟨?_, ?_, ?_⟩
      · rw [valueEvents, List.pairwise_append]
        refine ⟨t1, v1, ?_⟩
        intro a ha b hb
        have := (t2 a ha).2.1
        have := (v2 b hb).1
        omega
      · intro e he
        rw [valueEvents, List.mem_append] at he
        rw [hV, List.length_append, hlen]
        rcases he with he | he
        · obtain ⟨a1, a2, a3, a4⟩ := t2 e he
          refine ⟨a1, by omega, a3, ?_⟩
          rw [getD_append_left' _ _ _ _ (by omega)]
          exact a4
        · obtain ⟨a1, a2, a3, a4⟩ := v2 e he
          refine ⟨by omega, by omega, a3, ?_⟩
          rw [getD_append_right' _ _ _ _ (by omega), hlen, Nat.sub_sub]
          exact a4
      · intro p hp1 hp3 hne
        rw [hV]
        rcases Nat.lt_or_ge p (o + tokLen P t) with hp | hp
        · rw [getD_append_left' _ _ _ _ (by omega)]
          exact t3 p hp1 hp hp3 fun e he => hne e (by rw [valueEvents]; exact List.mem_append_left _ he)
        · rw [getD_append_right' _ _ _ _ (by omega), hlen, Nat.sub_sub]
          exact v3 p hp hp3 fun e he => hne e (by rw [valueEvents]; exact List.mem_append_right _ he)

/-- **The lift at a letter of an island leaf without expanding the words** (Lemma 14.37): below the number of letters,
the lift at the letter `q` is the lift moved by the permutations of the events of the value below `4 c(q)`. -/
theorem leafLift_eq (m : H) (ts : List (DecoTok R₀ RT.Perms)) (q : ℕ) (hq : q < (valuePerms T lo P ts).length) :
    (leafLiftsL m (leafFirsts (valuePerms T lo P ts))).getD q 1 =
      (((valueEvents T lo P 0 ts).filter fun e => e.1 < 4 * leafBlock q).map Prod.snd).reverse.prod * m := by
  obtain ⟨s1, s2, s3⟩ := valueEvents_spec T lo P 0 ts
  rw [getD_leafLiftsL_leafFirsts m _ q hq, ← prod_range_blockStarts,
    prod_range_eq_prod_filter (blockStarts (valuePerms T lo P ts)) (valueEvents T lo P 0 ts) s1]
  · intro e he
    obtain ⟨_, _, a3, a4⟩ := s2 e he
    rw [blockStarts, ite_eq_left a3]
    simpa using a4
  · intro p hp
    unfold blockStarts
    split_ifs with h
    · simpa using s3 p (Nat.zero_le _) h hp
    · rfl

end Events

/-! ## The pass at the lifts of the letters by offsets -/

section LeafToks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The pass at the lifts of the letters reads every token at the lifts after its offset.** -/
theorem typedToksL_drop_eq_zipWith (ls : List H) : ∀ (o : ℕ) (ts : List (DecoTok R₀ RT.Perms)),
    typedToksL T lo hreaders P (ls.drop o) ts =
      List.zipWith (fun o' t => oracleTokL T lo hreaders P (ls.drop o') t) (tokOffsets (tokLen P) o ts) ts
  | _, [] => rfl
  | o, t :: ts => by
      simp only [typedToksL, tokOffsets, List.zipWith_cons_cons, List.drop_drop]
      rw [typedToksL_drop_eq_zipWith ls (o + tokLen P t) ts]

end LeafToks

/-! ## The tokens read off the tables -/

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

omit [Group H] in
/-- **The number of letters of a token read off the lengths of the words.** -/
def tokLenT {G : Type} (lens : List ℕ) (t : DecoTok R₀ G) : ℕ :=
  if t.1 = 0 then t.2.1.length else if t.1 = 1 then lens.getD t.2.2.1 0 else 0

omit [Group H] in
/-- The table token length is the token length. -/
theorem tokLenT_wordLens (P : DecoProgram) (f : ℕ → RT.Perms) (t : DecoTok R₀ ℕ) :
    tokLenT (CoreProg.wordLens (eraseDecorated P)) t = tokLen P (DecoSel.mapTok f t) := by
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold tokLenT tokLen
  simp only [DecoSel.mapTok, wordLens_getD_eraseDecorated P j b]

/-- **The events of a token at an offset read off the tables of the permutations and of the lengths of the words.** -/
def tokEventsT (table : List (H × H)) (lens : List ℕ) (o : ℕ) (t : DecoTok R₀ ℕ) : List (ℕ × H) :=
  if t.1 = 0 then litEvents T o t.2.1
  else if t.1 = 1 then (if o % 4 = 0 ∧ lens.getD t.2.2.1 0 ≠ 0 then [(o, tokPermT T table t)] else [])
  else []

/-- The table token events are the token events. -/
theorem tokEventsT_tables (P : DecoProgram) (f : ℕ → RT.Perms) (o : ℕ) (t : DecoTok R₀ ℕ) :
    tokEventsT T (wordPermTable T X (eraseDecorated P)) (CoreProg.wordLens (eraseDecorated P)) o t =
      tokEvents T X.letterOf P o (DecoSel.mapTok f t) := by
  have hp : tokPermT T (wordPermTable T X (eraseDecorated P)) t = tokPerm T X.letterOf P (DecoSel.mapTok f t) := by
    rw [← tokPermT_mapTok T f, tokPermT_table]
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold tokEventsT tokEvents tokLen
  simp only [DecoSel.mapTok, wordLens_getD_eraseDecorated P j b] at hp ⊢
  by_cases h0 : tag = 0
  · simp [h0]
  · by_cases h1 : tag = 1
    · subst h1
      simp [hp]
    · simp [h0, h1]

/-- **The events of the tokens at their offsets read off the tables are the events of the value.** -/
theorem flatMap_tokEventsT (P : DecoProgram) (f : ℕ → RT.Perms) : ∀ (o : ℕ) (ts : List (DecoTok R₀ ℕ)),
    ((tokOffsets (tokLenT (CoreProg.wordLens (eraseDecorated P))) o ts).zip ts).flatMap
        (fun p => tokEventsT T (wordPermTable T X (eraseDecorated P)) (CoreProg.wordLens (eraseDecorated P)) p.1 p.2) =
      valueEvents T X.letterOf P o (ts.map (DecoSel.mapTok f))
  | _, [] => rfl
  | o, t :: ts => by
      have ih := flatMap_tokEventsT P f (o + tokLenT (CoreProg.wordLens (eraseDecorated P)) t) ts
      simp only [tokOffsets, List.zip_cons_cons, List.flatMap_cons, List.map_cons, valueEvents]
      rw [ih, tokEventsT_tables T X P f, tokLenT_wordLens P f]

/-- The events of an explicit word with its positions from an offset. -/
theorem flatMap_zipIdx_litEvents (o : ℕ) : ∀ (c : ℕ) (xs : SelWord R₀),
    ((xs.zipIdx c).flatMap fun p => if (o + p.2) % 4 = 0 then [(o + p.2, T.σ p.1.1)] else []) =
      litEvents T (o + c) xs
  | _, [] => rfl
  | c, x :: xs => by
      rw [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx_litEvents o (c + 1) xs, litEvents, Nat.add_assoc]

/-- **The events of an explicit word**, read off its letters with their positions. -/
theorem flatMap_mapIdx_litEvents (o : ℕ) (xs : SelWord R₀) :
    ((xs.mapIdx fun k a => (k, a)).flatMap fun p => if (o + p.1) % 4 = 0 then [(o + p.1, T.σ p.2.1)] else []) =
      litEvents T o xs := by
  have h := flatMap_zipIdx_litEvents T o 0 xs
  rw [Nat.add_zero] at h
  rw [List.mapIdx_eq_zipIdx_map, List.flatMap_map, ← h]

/-- **A selected letter typed at a lift**: the typed letter at the lift with the reader of the letter. -/
def typedSlotF (p : H × (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))) :
    Σ b : Fin RT.letters, Fin (RT.readerCount b) :=
  ⟨T.lo p.1 p.2.1, finCongr (hreaders p.1 p.2.1).symm p.2.2⟩

/-- **The selected word at the lifts after an offset**, read letter by letter with the lifts of their positions. -/
theorem map_mapIdx_typedSlotF (ls : List H) (o : ℕ) (s : SelWord R₀) (F : ℕ → H)
    (hF : ∀ k < s.length, F (o + k) = ls.getD (o + k) 1) :
    (s.mapIdx fun k a => (k, a)).map (fun p => typedSlotF T hreaders (F (o + p.1), p.2)) =
      T.selWordL R₀.readerCount hreaders s (ls.drop o) := by
  apply List.ext_getElem
  · simp [LiftedLetters.selWordL]
  · intro k h1 h2
    have hk : k < s.length := by simpa using h1
    have hd : (ls.drop o).getD k 1 = ls.getD (o + k) 1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp only [List.getElem_map, List.getElem_mapIdx, LiftedLetters.selWordL]
    show typedSlotF T hreaders (F (o + k), s[k]) = typedSlotF T hreaders ((ls.drop o).getD k 1, s[k])
    rw [hF k hk, hd]

end Tables

/-! ## The programs -/

section Programs

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run zipP zipP_run flatMapWithProgram flatMapWithProgram_run enumProgram
  enumProgram_run takeP takeP_run lengthProgram lengthProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run singleProgram singleProgram_run orBP orBP_run
  andBP andBP_run notP notP_run ltP ltP_run addP addP_run appP appP_run mkTok mkTok_run tokBits termBits permsBits
  slotBits tslotBits otabBits decoSelBits)

/-! ### Arithmetic on positions -/

section Arith

variable {I : Type} {eI : BitEncoding I}

/-- The quotient by a fixed number. -/
def natDivProgram (x : Program I ℕ eI NB) (d : ℕ) : Program I ℕ eI NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (x.fanout (constant eI NB d)))

/-- Running the program `natDivProgram x d` on `i` returns `x.run i / d`. -/
@[simp] theorem natDivProgram_run (x : Program I ℕ eI NB) (d : ℕ) (i : I) : (natDivProgram x d).run i = x.run i / d := rfl

/-- The remainder by a fixed number. -/
def natModProgram (x : Program I ℕ eI NB) (d : ℕ) : Program I ℕ eI NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (x.fanout (constant eI NB d)))

/-- Running the program `natModProgram x d` on `i` returns `x.run i % d`. -/
@[simp] theorem natModProgram_run (x : Program I ℕ eI NB) (d : ℕ) (i : I) : (natModProgram x d).run i = x.run i % d := rfl

/-- **The block that a letter of an island leaf reads**, as a program. -/
def leafBlockProgram (q : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP (natDivProgram q 4) (ifProgram (orBP (isNatProgram (natModProgram q 4) 1) (isNatProgram (natModProgram q 4) 2)) (natProgram 1) (natProgram 0))

/-- Running the program `leafBlockProgram q` on `i` returns `leafBlock (q.run i)`. -/
@[simp] theorem leafBlockProgram_run (q : Program I ℕ eI NB) (i : I) : (leafBlockProgram q).run i = leafBlock (q.run i) := by
  simp only [leafBlockProgram, addP_run, natDivProgram_run, ifProgram_run, orBP_run, isNatProgram_run, natModProgram_run, natProgram_run, leafBlock]
  by_cases a : q.run i % 4 = 1 <;> by_cases b : q.run i % 4 = 2 <;> simp [a, b]

end Arith

/-! ### The lift at a letter of an island leaf -/

section Lift

variable {H : Type} [Group H] [Fintype H] {I : Type} {eI : BitEncoding I}

/-- The encoding of the events of a value: positions with permutations. -/
abbrev evBits (H : Type) [Fintype H] : BitEncoding (List (ℕ × H)) := listBitEncoding (prodBitEncoding NB (liftBits H))

/-- **The lift at a position from the events**: the lift moved by the permutations of the events below `4 c(q)`, later
events on the left. -/
def eventLift (m : H) (E : List (ℕ × H)) (q : ℕ) : H :=
  ((E.filter fun e => e.1 < 4 * leafBlock q).map Prod.snd).reverse.prod * m

/-- **The lift at a letter of an island leaf** as a program: the permutations of the events below `4 c(q)`, the lift
read at the end of their running lifts. -/
def leafLiftProgram (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H))
    (q : Program I ℕ eI NB) : Program I H eI (liftBits H) :=
  let th : Program I ℕ eI NB := natMulProgram (natProgram 4) (leafBlockProgram q)
  let F : Program I (List H) eI (listBitEncoding (liftBits H)) :=
    flatMapWithProgram E (ifProgram (ltP ((projectFirst NB (liftBits H)).comp (entProgram _)) (inProgram th))
      (singleProgram ((projectSecond NB (liftBits H)).comp (entProgram _))) (constant _ _ []))
  getDP (lengthProgram F) ((runLiftsProgram (H := H)).comp (m.fanout (appP F (singleProgram (constant eI (liftBits H) 1))))) 1

/-- Running the program `leafLiftProgram m E q` on `i` returns `eventLift (m.run i) (E.run i) (q.run i)`. -/
theorem leafLiftProgram_run (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H))
    (q : Program I ℕ eI NB) (i : I) : (leafLiftProgram m E q).run i = eventLift (m.run i) (E.run i) (q.run i) := by
  simp only [leafLiftProgram, getDP_run, lengthProgram_run, Program.comp_run, Program.fanout_run, runLiftsProgram_run, appP_run,
    singleProgram_run, constant_run, flatMapWithProgram_run, ifProgram_run, ltP_run, entProgram_run, inProgram_run, natMulProgram_run, natProgram_run,
    leafBlockProgram_run, projectFirst_run, projectSecond_run]
  rw [flatMap_ite_singleton (fun e : ℕ × H => decide (e.1 < 4 * leafBlock (q.run i))) Prod.snd,
    getD_runLifts_append_one]
  rfl

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- The permutation of a selected letter as a program. -/
def slotPermProgram : Program (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) H (tslotBits R₀.readerCount) (liftBits H) :=
  ofFiniteDomain _ _ fun x => T.σ x.1

/-- **The events of an explicit word from an offset** as a program. -/
def litEventsProgram (o : Program I ℕ eI NB)
    (xs : Program I (SelWord R₀) eI (listBitEncoding (tslotBits R₀.readerCount))) :
    Program I (List (ℕ × H)) eI (evBits H) :=
  let J := prodBitEncoding (prodBitEncoding NB (tslotBits R₀.readerCount)) eI
  let pos : Program _ ℕ J NB := addP (inProgram o) ((projectFirst _ _).comp (entProgram _))
  let σx : Program _ H J (liftBits H) := (slotPermProgram T).comp ((projectSecond _ _).comp (entProgram _))
  flatMapWithProgram (enumProgram xs) (ifProgram (isNatProgram (natModProgram pos 4) 0) (singleProgram (pos.fanout σx)) (constant _ _ []))

/-- Running the program `litEventsProgram T o xs` on `i` returns `litEvents T (o.run i) (xs.run i)`. -/
theorem litEventsProgram_run (o : Program I ℕ eI NB)
    (xs : Program I (SelWord R₀) eI (listBitEncoding (tslotBits R₀.readerCount))) (i : I) :
    (litEventsProgram T o xs).run i = litEvents T (o.run i) (xs.run i) := by
  rw [← flatMap_mapIdx_litEvents]
  simp only [litEventsProgram, flatMapWithProgram_run, enumProgram_run, ifProgram_run, isNatProgram_run, natModProgram_run, addP_run, inProgram_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, singleProgram_run, constant_run,
    slotPermProgram, ofFiniteDomain_run, decide_eq_true_eq]

/-- **A selected letter typed at a lift** as a program. -/
def typedSlotProgram : Program (H × (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)))
    (Σ b : Fin RT.letters, Fin (RT.readerCount b)) (prodBitEncoding (liftBits H) (tslotBits R₀.readerCount))
    (slotBits (R := RT)) :=
  ofFiniteDomain _ _ (typedSlotF T hreaders)

/-- **The typed explicit word of an island leaf** as a program: every letter typed at the lift of its position. -/
def litTypedProgram (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H)) (o : Program I ℕ eI NB)
    (xs : Program I (SelWord R₀) eI (listBitEncoding (tslotBits R₀.readerCount))) :
    Program I (SelWord RT) eI (listBitEncoding (slotBits (R := RT))) :=
  let J := prodBitEncoding (prodBitEncoding NB (tslotBits R₀.readerCount)) eI
  let pos : Program _ ℕ J NB := addP (inProgram o) ((projectFirst _ _).comp (entProgram _))
  let x : Program _ _ J (tslotBits R₀.readerCount) := (projectSecond _ _).comp (entProgram _)
  mapWithProgram (enumProgram xs) ((typedSlotProgram T hreaders).comp ((leafLiftProgram (inProgram m) (inProgram E) pos).fanout x))

/-- Running the literal typing program types each letter at its event lift. -/
theorem litTypedProgram_run (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H))
    (o : Program I ℕ eI NB) (xs : Program I (SelWord R₀) eI (listBitEncoding (tslotBits R₀.readerCount))) (i : I) :
    (litTypedProgram T hreaders m E o xs).run i = ((xs.run i).mapIdx fun k a => (k, a)).map
      fun p => typedSlotF T hreaders (eventLift (m.run i) (E.run i) (o.run i + p.1), p.2) := by
  simp only [litTypedProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, leafLiftProgram_run, inProgram_run,
    addP_run, projectFirst_run, projectSecond_run, entProgram_run, typedSlotProgram, ofFiniteDomain_run]

/-- **The number of letters of a token** as a program, read off the lengths of the words. -/
def tokLenP (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) : Program I ℕ eI NB :=
  ifProgram (isNatProgram ((tokTagP (R₀ := R₀)).comp t) 0) (lengthProgram ((selRecodeProgram (R₀ := R₀)).comp ((tokSelProgram (R₀ := R₀)).comp t)))
    (ifProgram (isNatProgram ((tokTagP (R₀ := R₀)).comp t) 1) (getDP ((tokNodeProgram (R₀ := R₀)).comp t) lens 0) (natProgram 0))

omit [Group H] [Fintype H] in
/-- Running the program `tokLenP t lens` on `i` returns `tokLenT (lens.run i) (t.run i)`. -/
theorem tokLenP_run (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (tokLenP t lens).run i = tokLenT (lens.run i) (t.run i) := by
  simp only [tokLenP, ifProgram_run, isNatProgram_run, Program.comp_run, tokTagP_run, tokSelProgram_run, tokNodeProgram_run, lengthProgram_run,
    selRecodeProgram_run, getDP_run, natProgram_run, tokLenT]
  by_cases h0 : (t.run i).1 = 0 <;> by_cases h1 : (t.run i).1 = 1 <;> simp [h0, h1]

/-- **The events of a token at an offset** as a program, read off the tables. -/
def tokEventsProgram (o : Program I ℕ eI NB) (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (tab : Program I (List (H × H)) eI (liftTableBits H)) (lens : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I (List (ℕ × H)) eI (evBits H) :=
  let tag := (tokTagP (R₀ := R₀)).comp t
  ifProgram (isNatProgram tag 0) (litEventsProgram T o ((selRecodeProgram (R₀ := R₀)).comp ((tokSelProgram (R₀ := R₀)).comp t)))
    (ifProgram (isNatProgram tag 1)
      (ifProgram (andBP (isNatProgram (natModProgram o 4) 0) (notP (isNatProgram (getDP ((tokNodeProgram (R₀ := R₀)).comp t) lens 0) 0)))
        (singleProgram (o.fanout ((tokPermTP T hreaders).comp (t.fanout tab)))) (constant _ _ []))
      (constant _ _ []))

/-- Running the program `tokEventsProgram T hreaders o t tab lens` on `i` returns `tokEventsT T (tab.run
i) (lens.run i) (o.run i) (t.run i)`. -/
theorem tokEventsProgram_run (o : Program I ℕ eI NB) (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (tab : Program I (List (H × H)) eI (liftTableBits H)) (lens : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (tokEventsProgram T hreaders o t tab lens).run i = tokEventsT T (tab.run i) (lens.run i) (o.run i) (t.run i) := by
  simp only [tokEventsProgram, ifProgram_run, isNatProgram_run, Program.comp_run, tokTagP_run, tokSelProgram_run, tokNodeProgram_run,
    litEventsProgram_run, selRecodeProgram_run, andBP_run, notP_run, natModProgram_run, getDP_run, singleProgram_run, Program.fanout_run,
    tokPermTP_run, constant_run, tokEventsT]
  by_cases h0 : (t.run i).1 = 0 <;> by_cases h1 : (t.run i).1 = 1 <;> by_cases h2 : o.run i % 4 = 0 <;>
    by_cases h3 : (lens.run i)[(t.run i).2.2.1]?.getD 0 = 0 <;> simp [h0, h1, h2, h3]

/-- **The typed token of a token of an island leaf at its offset** as a program: an explicit word by its letters typed
at the lifts of their positions, a reference with letters by the reference to the typed port at the lift of its first
letter, every other token at `1`. -/
def leafTokP (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H)) (o : Program I ℕ eI NB)
    (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (vals : Program I (List RT.Perms) eI (listBitEncoding (permsBits (R := RT))))
    (tab : Program I (List (H × H)) eI (liftTableBits H)) (lens : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I (Tok RT) eI (tokBits RT) :=
  let tag := (tokTagP (R₀ := R₀)).comp t
  let lift' : Program I H eI (liftBits H) :=
    ifProgram (andBP (isNatProgram tag 1) (notP (isNatProgram (getDP ((tokNodeProgram (R₀ := R₀)).comp t) lens 0) 0))) (leafLiftProgram m E o)
      (constant _ _ 1)
  ifProgram (isNatProgram tag 0)
    (mkTok (natProgram 0) (litTypedProgram T hreaders m E o ((selRecodeProgram (R₀ := R₀)).comp ((tokSelProgram (R₀ := R₀)).comp t)))
      (natProgram 0) (constant _ _ default) (constant _ BB false))
    ((oracleTokTP T hreaders).comp (lift'.fanout (t.fanout (vals.fanout tab))))

/-- Running the leaf token program returns the typed leaf token. -/
theorem leafTokP_run (m : Program I H eI (liftBits H)) (E : Program I (List (ℕ × H)) eI (evBits H))
    (o : Program I ℕ eI NB) (t : Program I (DecoTok R₀ ℕ) eI (rtokBits (R₀ := R₀)))
    (vals : Program I (List RT.Perms) eI (listBitEncoding (permsBits (R := RT))))
    (tab : Program I (List (H × H)) eI (liftTableBits H)) (lens : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (leafTokP T hreaders m E o t vals tab lens).run i =
      if (t.run i).1 = 0 then
        (0, ((t.run i).2.1.mapIdx fun k a => (k, a)).map
          (fun p => typedSlotF T hreaders (eventLift (m.run i) (E.run i) (o.run i + p.1), p.2)), 0, default, false)
      else oracleTokT T hreaders (tab.run i)
        (if (t.run i).1 = 1 ∧ (lens.run i).getD (t.run i).2.2.1 0 ≠ 0 then eventLift (m.run i) (E.run i) (o.run i)
          else 1) (DecoSel.mapTok (fun k => (vals.run i).getD k 1) (t.run i)) := by
  simp only [leafTokP, ifProgram_run, isNatProgram_run, Program.comp_run, tokTagP_run, tokSelProgram_run, tokNodeProgram_run, mkTok_run,
    natProgram_run, constant_run, litTypedProgram_run, selRecodeProgram_run, oracleTokTP_run, Program.fanout_run, andBP_run, notP_run,
    getDP_run, leafLiftProgram_run]
  by_cases h0 : (t.run i).1 = 0 <;> by_cases h1 : (t.run i).1 = 1 <;>
    by_cases h3 : (lens.run i)[(t.run i).2.2.1]?.getD 0 = 0 <;> simp [h0, h1, h3]

end Lift

/-! ### The typed tokens of an island leaf and the typed oracle table -/

section Toks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The typed tokens of the value of an island leaf as a program**: the offsets of the tokens as sums of their numbers
of letters, the events of the value, and every token typed at the lifts of its letters read off the events. -/
def leafToksProgram : Program ((H × List (DecoTok R₀ ℕ)) × (List RT.Perms × (List (H × H) × List ℕ))) (List (Tok RT))
    (tvInBits (R₀ := R₀) (RT := RT) (H := H)) (termBits RT) :=
  let I := tvInBits (R₀ := R₀) (RT := RT) (H := H)
  let m : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let toks : Program _ (List (DecoTok R₀ ℕ)) I (listBitEncoding (rtokBits (R₀ := R₀))) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let vals : Program _ (List RT.Perms) I (listBitEncoding (permsBits (R := RT))) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let tab : Program _ (List (H × H)) I (liftTableBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let lens : Program _ (List ℕ) I (listBitEncoding NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let lensL : Program _ (List ℕ) I (listBitEncoding NB) := mapWithProgram toks (tokLenP (entProgram _) (inProgram lens))
  let offs : Program _ (List ℕ) I (listBitEncoding NB) :=
    mapWithProgram (enumProgram toks) (naturalListSum.comp (takeP ((projectFirst _ _).comp (entProgram _)) (inProgram lensL)))
  let ots : Program _ (List (ℕ × DecoTok R₀ ℕ)) I (listBitEncoding (prodBitEncoding NB (rtokBits (R₀ := R₀)))) :=
    zipP ((0, [], 0, 0, false) : DecoTok R₀ ℕ) offs toks
  let J := prodBitEncoding (prodBitEncoding NB (rtokBits (R₀ := R₀))) I
  let oJ : Program _ ℕ J NB := (projectFirst _ _).comp (entProgram _)
  let tJ : Program _ (DecoTok R₀ ℕ) J (rtokBits (R₀ := R₀)) := (projectSecond _ _).comp (entProgram _)
  let E : Program _ (List (ℕ × H)) I (evBits H) :=
    flatMapWithProgram ots (tokEventsProgram T hreaders oJ tJ (inProgram tab) (inProgram lens))
  mapWithProgram ots (leafTokP T hreaders (inProgram m) (inProgram E) oJ tJ (inProgram vals) (inProgram tab) (inProgram lens))

omit [Group H] [Fintype H] in
/-- The head of a list after a prefix. -/
theorem headD_drop_eq_getD {β : Type} (d : β) : ∀ (l : List β) (n : ℕ), (l.drop n).headD d = l.getD n d
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, n + 1 => by simp only [List.drop_succ_cons, List.getD_cons_succ, headD_drop_eq_getD d l n]

omit [Group H] [Fintype H] in
/-- A pointwise combination of two lists is a map of their zip. -/
theorem zipWith_eq_map_zip' {α β γ : Type} (g : α → β → γ) : ∀ (l : List α) (l' : List β),
    List.zipWith g l l' = (l.zip l').map fun p => g p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: l' => by simp [zipWith_eq_map_zip' g l l']

/-- **A token of an island leaf typed at the lifts read off the events** is the token typed at the lifts of its
letters, when the lifts read off the events agree with the lifts of the letters within the token. -/
theorem leafTok_eq (P : DecoProgram) (ls : List H) (E : List (ℕ × H)) (m : H) (vals : List RT.Perms) (o : ℕ)
    (t : DecoTok R₀ ℕ)
    (hlift : ∀ q, o ≤ q → q < o + tokLenT (CoreProg.wordLens (eraseDecorated P)) t → eventLift m E q = ls.getD q 1) :
    (if t.1 = 0 then
        ((0, (t.2.1.mapIdx fun k a => (k, a)).map
          (fun q => typedSlotF T hreaders (eventLift m E (o + q.1), q.2)), 0, default, false) : Tok RT)
      else oracleTokT T hreaders (wordPermTable T X (eraseDecorated P))
        (if t.1 = 1 ∧ (CoreProg.wordLens (eraseDecorated P)).getD t.2.2.1 0 ≠ 0 then eventLift m E o else 1)
        (DecoSel.mapTok (fun k => vals.getD k 1) t)) =
      oracleTokL T X.letterOf hreaders P (ls.drop o) (DecoSel.mapTok (fun k => vals.getD k 1) t) := by
  obtain ⟨tag, s, j, g, b⟩ := t
  have hj : (CoreProg.wordLens (eraseDecorated P)).getD j 0 = (decoWordAt P j b).length :=
    wordLens_getD_eraseDecorated P j b
  by_cases h0 : tag = 0
  · subst h0
    have hs : tokLenT (CoreProg.wordLens (eraseDecorated P)) ((0, s, j, g, b) : DecoTok R₀ ℕ) = s.length := by
      simp [tokLenT]
    rw [hs] at hlift
    rw [ite_eq_left rfl]
    unfold oracleTokL
    simp only [DecoSel.mapTok]
    rw [ite_true, map_mapIdx_typedSlotF T hreaders ls o s (eventLift m E)
      fun k hk => hlift (o + k) (by omega) (by omega)]
  · by_cases h1 : tag = 1
    · subst h1
      have hs : tokLenT (CoreProg.wordLens (eraseDecorated P)) ((1, s, j, g, b) : DecoTok R₀ ℕ) =
          (CoreProg.wordLens (eraseDecorated P)).getD j 0 := by
        simp [tokLenT]
      rw [hs] at hlift
      have hl : (if (1 : ℕ) = 1 ∧ (CoreProg.wordLens (eraseDecorated P)).getD j 0 ≠ 0 then eventLift m E o else 1) =
          refLiftL P j b (ls.drop o) := by
        unfold refLiftL
        rw [← hj, headD_drop_eq_getD]
        by_cases hz : (CoreProg.wordLens (eraseDecorated P)).getD j 0 = 0
        · rw [ite_eq_right (fun h => h.2 hz), ite_eq_left hz]
        · rw [ite_eq_left ⟨rfl, hz⟩, ite_eq_right hz, hlift o (le_refl o) (by omega)]
      rw [ite_eq_right h0, oracleTokT_table T X hreaders P, hl]
      unfold oracleTokL
      simp only [DecoSel.mapTok]
      rw [ite_eq_right h0, ite_true]
    · have hc : ¬ (tag = 1 ∧ (CoreProg.wordLens (eraseDecorated P)).getD j 0 ≠ 0) := fun h => h1 h.1
      rw [ite_eq_right h0, oracleTokT_table T X hreaders P]
      simp only
      rw [ite_eq_right hc]
      unfold oracleTokL
      simp only [DecoSel.mapTok]
      rw [ite_eq_right h0, ite_eq_right h1]

/-- **The program gives the typed tokens of the value of an island leaf** at the lifts of its letters
`leafLiftsL m (leafFirsts V)` (Lemma 14.37), at the tables of the permutations and of the lengths of the words
of the
program: the words are not expanded. -/
theorem leafToksP_run (P : DecoProgram) (m : H) (ts : List (DecoTok R₀ ℕ)) (vals : List RT.Perms) :
    (leafToksProgram T hreaders).run ((m, ts), (vals, (wordPermTable T X (eraseDecorated P),
      CoreProg.wordLens (eraseDecorated P)))) =
      typedToksL T X.letterOf hreaders P (leafLiftsL m (leafFirsts (valuePerms T X.letterOf P
        (ts.map (DecoSel.mapTok fun k => vals.getD k 1))))) (ts.map (DecoSel.mapTok fun k => vals.getD k 1)) := by
  set f : ℕ → RT.Perms := fun k => vals.getD k 1 with hf
  set tab := wordPermTable T X (eraseDecorated P) with htab
  set lens := CoreProg.wordLens (eraseDecorated P) with hlens
  set ts' := ts.map (DecoSel.mapTok f) with hts'
  set V := valuePerms T X.letterOf P ts' with hV
  set ls := leafLiftsL m (leafFirsts V) with hls
  have hlenT : (fun t : DecoTok R₀ ℕ => tokLenT lens t) = fun t => tokLen P (DecoSel.mapTok f t) :=
    funext (tokLenT_wordLens P f)
  have hoffs : tokOffsets (tokLenT lens) 0 ts = tokOffsets (tokLen P) 0 ts' := by
    rw [hts', tokOffsets_map]
    exact congrArg (fun g => tokOffsets g 0 ts) hlenT
  have hE : ((tokOffsets (tokLenT lens) 0 ts).zip ts).flatMap (fun p => tokEventsT T tab lens p.1 p.2) =
      valueEvents T X.letterOf P 0 ts' := flatMap_tokEventsT T X P f 0 ts
  have hNV : V.length = (ts.map (tokLenT lens)).sum := by
    rw [hV, length_valuePerms, hts', List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => (tokLenT_wordLens P f t).symm)
  have hL := typedToksL_drop_eq_zipWith T X.letterOf hreaders P ls 0 ts'
  rw [List.drop_zero] at hL
  simp only [leafToksProgram, mapWithProgram_run, zipP_run, flatMapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, tokLenP_run, takeP_run, naturalListSum_run,
    tokEventsProgram_run, leafTokP_run, List.map_map, Function.comp_def]
  simp only [map_mapIdx_sum_take, hE]
  rw [hL, zipWith_eq_map_zip', hts', List.zip_map_right, List.map_map, ← hts', ← hoffs]
  have hlift : ∀ q < V.length, eventLift m (valueEvents T X.letterOf P 0 ts') q = ls.getD q 1 := by
    intro q hq
    rw [hls, hV, leafLift_eq T X.letterOf P m ts' q hq]
    rfl
  refine List.map_congr_left fun p hp => ?_
  have hb := (mem_zip_tokOffsets (tokLenT lens) 0 ts p hp).2
  rw [Nat.zero_add, ← hNV] at hb
  exact leafTok_eq T X hreaders P ls _ m vals p.1 p.2 fun q _ hq => hlift q (by rw [← hlens] at hq; omega)

/-- The encoding of the input of the typed oracle table of the route: the listed oracle with members as addresses, the
values of the group words, the left lifts and the leaf flags of the word nodes, the table of the permutations of the
words and the lengths of the words. -/
abbrev tdOTabMixInBits : BitEncoding ((List (ℕ × DecoSel R₀ ℕ) × List RT.Perms) ×
    ((List H × List Bool) × (List (H × H) × List ℕ))) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB)))
    (listBitEncoding (permsBits (R := RT))))
    (prodBitEncoding (prodBitEncoding (listBitEncoding (liftBits H)) (listBitEncoding BB))
      (prodBitEncoding (liftTableBits H) (listBitEncoding NB)))

/-- **The typed oracle table of the route as a program** (Lemma 14.37 at the typed datum): the offsets, and
the tokens of every listed value with its members read as values of group words, typed at the lifts of its letters from
the left lift of its word node at an island leaf, in one pass from the left lift of its word node elsewhere. -/
def tdOTabMixP : Program ((List (ℕ × DecoSel R₀ ℕ) × List RT.Perms) × ((List H × List Bool) ×
    (List (H × H) × List ℕ))) (EvenProg.OTab RT) (tdOTabMixInBits (R₀ := R₀) (RT := RT) (H := H)) (otabBits RT) :=
  let I := tdOTabMixInBits (R₀ := R₀) (RT := RT) (H := H)
  let turns : Program _ (List (ℕ × DecoSel R₀ ℕ)) I
      (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let vals : Program _ (List RT.Perms) I (listBitEncoding (permsBits (R := RT))) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let flags : Program _ (List Bool) I (listBitEncoding BB) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let tab : Program _ (List (H × H)) I (liftTableBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let lens : Program _ (List ℕ) I (listBitEncoding NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let J := prodBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB)) I
  let off : Program _ ℕ J NB := (projectFirst _ _).comp (entProgram _)
  let sel : Program _ (DecoSel R₀ ℕ) J (decoSelBits (R := R₀) NB) := (projectSecond _ _).comp (entProgram _)
  let tv : Program _ _ J (tvInBits (R₀ := R₀) (RT := RT) (H := H)) :=
    ((getDP off (inProgram lifts) 1).fanout ((selTokensProgram (R₀ := R₀)).comp sel)).fanout
      ((inProgram vals).fanout ((inProgram tab).fanout (inProgram lens)))
  (mapWithProgram turns off).fanout (mapWithProgram turns (ifProgram (getDP off (inProgram flags) false)
    ((leafToksProgram T hreaders).comp tv) ((typedToksZP T hreaders).comp tv)))

/-- **The program gives the typed oracle table of the route** of the listed oracle with its members read as values of
group words, at the tables of the permutations and of the lengths of the words of the program. -/
theorem tdOTabMixProgram_run (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (vals : List RT.Perms)
    (lifts : List H) (flags : List Bool) :
    (tdOTabMixP T hreaders).run ((turns, vals), ((lifts, flags), (wordPermTable T X (eraseDecorated P),
      CoreProg.wordLens (eraseDecorated P)))) =
      tdOTabMix T X.letterOf hreaders P (turns.map fun p => (p.1, p.2.map fun k => vals.getD k 1)) lifts flags := by
  simp only [tdOTabMixP, Program.fanout_run, mapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    entProgram_run, inProgram_run, getDP_run, selTokensProgram_run, ifProgram_run, tdOTabMix, List.map_map, Function.comp_def]
  refine Prod.ext rfl ?_
  refine List.map_congr_left fun p _ => ?_
  rw [DecoSel.tokens_map]
  split_ifs
  · exact leafToksP_run T X hreaders P _ _ _
  · exact typedToksZP_run T X hreaders P _ _ _

end Toks

end Programs

end SymPlGH.Record.Direct
