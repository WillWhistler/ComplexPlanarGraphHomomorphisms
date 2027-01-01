module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRun

/-!
# Sorting the lines by adjacent swaps

See Section 17. The swaps `sortSwaps o cur ts` bring each entry of `ts` in turn
to the front of the unsorted part of `cur` (`bubbleDown`); when the unsorted part is a
permutation of `ts`, they sort it into `ts` (`sortSwaps_spec`), every swap inside the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

section Lists

variable {α : Type}

/-- Swapping two lines preserves the length. -/
theorem swapLines_length (l : List α) (i : ℕ) : (swapLines l i).length = l.length := by
  unfold swapLines
  split
  · rename_i a b rest h
    have h1 := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at h1
    simp only [List.length_append, List.length_take, List.length_cons]
    omega
  · rfl

/-- The entries after an adjacent swap. -/
theorem swapLines_getElem? (l : List α) {i : ℕ} (hi : i + 1 < l.length) (n : ℕ) :
    (swapLines l i)[n]? = if n = i then l[i + 1]? else if n = i + 1 then l[i]? else l[n]? := by
  have hd : l.drop i = l[i] :: l[i + 1] :: l.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  unfold swapLines
  rw [hd]
  simp only
  by_cases h1 : n < i
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
    simp [h1, show n ≠ i by omega, show n ≠ i + 1 by omega]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, show min i l.length = i by omega]
    by_cases h2 : n = i
    · rw [h2]; simp [List.getElem?_eq_getElem hi]
    · by_cases h3 : n = i + 1
      · rw [h3]; simp [List.getElem?_eq_getElem (show i < l.length by omega)]
      · rw [show n - i = (n - i - 2) + 2 by omega]
        simp only [List.getElem?_cons_succ, List.getElem?_drop, h2, h3, ↓reduceIte]
        congr 1; omega

/-- The bubble-down swaps from `i` start with `i - 1`. -/
theorem bubbleDown_succ (o i : ℕ) (h : o < i) : bubbleDown o i = (i - 1) :: bubbleDown o (i - 1) := by
  unfold bubbleDown
  rw [show i - o = (i - 1 - o) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  omega

/-- Every bubble-down swap lies between `o` and `i - 1`. -/
theorem mem_bubbleDown {o i s : ℕ} (h : s ∈ bubbleDown o i) : o ≤ s ∧ s + 1 ≤ i := by
  unfold bubbleDown at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

/-- **Bringing the entry `i` down to `o`**, the entries between moving up by one. -/
theorem bubbleDown_getElem? : ∀ (d : ℕ) (l : List α) (o i : ℕ), i = o + d → i < l.length →
    ((bubbleDown o i).foldl swapLines l).length = l.length ∧
    ∀ n, ((bubbleDown o i).foldl swapLines l)[n]? =
      if n < o ∨ i < n then l[n]? else if n = o then l[i]? else l[n - 1]?
  | 0, l, o, i, hi, _ => by
    subst hi
    refine ⟨by simp [bubbleDown], fun n => ?_⟩
    simp only [bubbleDown, Nat.sub_self, List.range_zero, List.map_nil, List.foldl_nil]
    split_ifs with h1 h2
    · rfl
    · subst h2; simp
    · omega
  | d + 1, l, o, i, hi, hl => by
    rw [bubbleDown_succ o i (by omega), List.foldl_cons]
    have hlen := swapLines_length l (i - 1)
    obtain ⟨ih1, ih2⟩ := bubbleDown_getElem? d (swapLines l (i - 1)) o (i - 1) (by omega) (by omega)
    refine ⟨ih1.trans hlen, fun n => ?_⟩
    rw [ih2 n]
    have hs := swapLines_getElem? l (show i - 1 + 1 < l.length by omega)
    rw [show i - 1 + 1 = i by omega] at hs
    by_cases h1 : n < o
    · simp only [h1, true_or, ↓reduceIte, hs n, show n ≠ i - 1 by omega, show n ≠ i by omega]
    by_cases h2 : i < n
    · simp only [h1, h2, or_true, ↓reduceIte, hs n, show n ≠ i - 1 by omega, show n ≠ i by omega,
        show i - 1 < n by omega]
    by_cases h3 : n = i
    · rw [h3]
      simp [hs i, show ¬ i < o by omega, show i - 1 < i by omega, show i ≠ i - 1 by omega,
        show i ≠ o by omega]
    · simp only [h1, h2, or_self, ↓reduceIte, show ¬ i - 1 < n by omega]
      by_cases h4 : n = o
      · simp only [h4, ↓reduceIte, hs (i - 1)]
      · simp only [h4, ↓reduceIte, hs (n - 1), show n - 1 ≠ i - 1 by omega, show n - 1 ≠ i by omega]

variable [DecidableEq α]

/-- **The swaps sort the unsorted part**: when `cur` after `o` is a permutation of `ts`, the
swaps lie inside `cur` and turn its part after `o` into `ts`. -/
theorem sortSwaps_spec : ∀ (ts : List α) (o : ℕ) (cur : List α), o ≤ cur.length →
    (cur.drop o).Perm ts →
    (∀ s ∈ sortSwaps o cur ts, s + 1 < cur.length) ∧
      (sortSwaps o cur ts).foldl swapLines cur = cur.take o ++ ts
  | [], o, cur, ho, hp => by
    have : cur.drop o = [] := hp.eq_nil
    refine ⟨by simp [sortSwaps], ?_⟩
    simp only [sortSwaps, List.foldl_nil, List.append_nil]
    rw [← List.take_append_drop o cur, this, List.append_nil, List.take_take, Nat.min_self]
  | t :: ts, o, cur, ho, hp => by
    have hmem : t ∈ cur.drop o := hp.symm.subset List.mem_cons_self
    have hidx : (cur.drop o).idxOf t < (cur.drop o).length := List.idxOf_lt_length_of_mem hmem
    set i := o + (cur.drop o).idxOf t with hi
    have hil : i < cur.length := by simp only [List.length_drop] at hidx; omega
    have hci : cur[i]? = some t := by
      have := List.getElem_idxOf (x := t) (xs := cur.drop o) hidx
      rw [hi, ← List.getElem?_drop, List.getElem?_eq_getElem hidx, this]
    obtain ⟨hlen, hget⟩ := bubbleDown_getElem? ((cur.drop o).idxOf t) cur o i rfl hil
    set cur' := (bubbleDown o i).foldl swapLines cur with hcur'
    have htake : cur'.take (o + 1) = cur.take o ++ [t] := by
      apply List.ext_getElem?
      intro n
      have hlt : (cur.take o).length = o := by simp; omega
      by_cases h1 : n < o
      · rw [List.getElem?_take, hget n, List.getElem?_append_left (by omega), List.getElem?_take]
        simp only [show n < o + 1 by omega, ↓reduceIte, h1, true_or]
      · rw [List.getElem?_append_right (by omega), hlt]
        by_cases h2 : n = o
        · rw [List.getElem?_take, hget n]
          simp only [h2, show o < o + 1 by omega, ↓reduceIte, show ¬ (o < o ∨ i < o) by omega,
            Nat.sub_self, hci]
          rfl
        · rw [List.getElem?_take]
          simp only [show ¬ n < o + 1 by omega, ↓reduceIte]
          rw [show n - o = (n - o - 1) + 1 by omega]
          simp
    have hdrop : cur'.drop (o + 1) = (cur.drop o).eraseIdx ((cur.drop o).idxOf t) := by
      apply List.ext_getElem?
      intro n
      rw [List.getElem?_drop, hget, List.getElem?_eraseIdx, List.getElem?_drop, List.getElem?_drop]
      by_cases h1 : n < (cur.drop o).idxOf t
      · simp only [h1, ↓reduceIte, show ¬ (o + 1 + n < o ∨ i < o + 1 + n) by omega,
          show o + 1 + n ≠ o by omega]
        congr 1; omega
      · simp only [h1, ↓reduceIte, show o + 1 + n < o ∨ i < o + 1 + n by omega]
        congr 1; omega
    have hperm : (cur'.drop (o + 1)).Perm ts := by
      rw [hdrop, ← List.erase_eq_eraseIdx_of_idxOf rfl]
      simpa using hp.erase t
    obtain ⟨ih1, ih2⟩ := sortSwaps_spec ts (o + 1) cur' (by omega) hperm
    refine ⟨fun s hs => ?_, ?_⟩
    · simp only [sortSwaps, List.mem_append] at hs
      rcases hs with hs | hs
      · have := mem_bubbleDown hs; omega
      · have := ih1 s hs; omega
    · simp only [sortSwaps, List.foldl_append]
      rw [← hcur', ih2, htake, List.append_assoc]
      rfl

end Lists

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- **A swap group** exchanges the two lines at its position. -/
theorem run_swap (l : List (LineLetter N)) (rest : List (CompiledLetter N)) {i : ℕ}
    (hi : i + 1 < l.length) (d : LineLetter N) :
    runLayers words (l.map CompiledLetter.ofLine ++ rest)
        ((Group.plain i (.swap (l.getD i d) (l.getD (i + 1) d))).layers words) =
      some ((swapLines l i).map CompiledLetter.ofLine ++ rest) := by
  have hd : l.drop i = l[i] :: l[i + 1] :: l.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  have hl : l = l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) := by
    rw [← hd, List.take_append_drop]
  have hsw : swapLines l i = l.take i ++ l[i + 1] :: l[i] :: l.drop (i + 2) := by
    unfold swapLines; rw [hd]
  have hgi : l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]
  have hgi1 : l.getD (i + 1) d = l[i + 1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hlen : ((l.take i).map CompiledLetter.ofLine).length = i := by simp; omega
  have hw : l.map CompiledLetter.ofLine ++ rest = (l.take i).map CompiledLetter.ofLine ++
      [CompiledLetter.ofLine l[i], CompiledLetter.ofLine l[i + 1]] ++
        ((l.drop (i + 2)).map CompiledLetter.ofLine ++ rest) := by
    conv_lhs => rw [hl]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
  rw [hsw, hgi, hgi1, hw]
  have := run_plain words ((l.take i).map CompiledLetter.ofLine)
    ((l.drop (i + 2)).map CompiledLetter.ofLine ++ rest) (.swap l[i] l[i + 1])
  rw [hlen] at this
  simp only [CompiledRole.input, CompiledRole.output] at this
  simpa using this

/-- **The swap groups of a list of swaps inside the lines** run the lines into their sorted
order. -/
theorem run_swaps (cur : List (LineLetter N)) (rest : List (CompiledLetter N)) (d : LineLetter N) :
    ∀ (swaps : List ℕ), (∀ s ∈ swaps, s + 1 < cur.length) →
      runLayers words (cur.map CompiledLetter.ofLine ++ rest)
        ((swaps.zipIdx.map fun p =>
          Group.plain p.1 (.swap (((swaps.take p.2).foldl swapLines cur).getD p.1 d)
            (((swaps.take p.2).foldl swapLines cur).getD (p.1 + 1) d))).flatMap (Group.layers words)) =
        some ((swaps.foldl swapLines cur).map CompiledLetter.ofLine ++ rest) := by
  intro swaps
  induction swaps using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton sw s ih =>
    intro hs
    rw [List.zipIdx_append, List.map_append, List.flatMap_append, runLayers_append]
    have hcongr : (sw.zipIdx.map fun p =>
          Group.plain (W := W) p.1 (.swap ((((sw ++ [s]).take p.2).foldl swapLines cur).getD p.1 d)
            ((((sw ++ [s]).take p.2).foldl swapLines cur).getD (p.1 + 1) d))) =
        (sw.zipIdx.map fun p =>
          Group.plain (W := W) p.1 (.swap (((sw.take p.2).foldl swapLines cur).getD p.1 d)
            (((sw.take p.2).foldl swapLines cur).getD (p.1 + 1) d))) := by
      apply List.map_congr_left
      rintro ⟨a, j⟩ hp
      rw [List.mk_mem_zipIdx_iff_getElem?] at hp
      have hj : j ≤ sw.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; simp at hp
      simp only [List.take_append_of_le_length hj]
    rw [hcongr, ih (fun t ht => hs t (List.mem_append_left _ ht)), Option.bind_some]
    have hlen : (sw.foldl swapLines cur).length = cur.length := by
      clear ih hcongr hs
      induction sw generalizing cur with
      | nil => rfl
      | cons a sw ih => rw [List.foldl_cons, ih, swapLines_length]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_left', List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    exact run_swap words _ rest (by rw [hlen]; exact hs s (by simp)) d

/-- **The block groups** create the lines of the collected blocks beside the strand. -/
theorem run_blocks : ∀ (blocks : List W),
    runLayers words [CompiledLetter.even]
        ((blocks.zipIdx.map fun p =>
          Group.plain ((blocks.take p.2).flatMap words).length (.block p.1)).flatMap (Group.layers words)) =
      some ((blocks.flatMap words).map CompiledLetter.ofLine ++ [CompiledLetter.even]) := by
  intro blocks
  induction blocks using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.zipIdx_append, List.map_append, List.flatMap_append, runLayers_append]
    have hcongr : (bs.zipIdx.map fun p =>
          Group.plain (((bs ++ [b]).take p.2).flatMap words).length (CompiledRole.block (N := N) p.1)) =
        (bs.zipIdx.map fun p => Group.plain ((bs.take p.2).flatMap words).length (.block p.1)) := by
      apply List.map_congr_left
      rintro ⟨a, j⟩ hp
      rw [List.mk_mem_zipIdx_iff_getElem?] at hp
      have hj : j ≤ bs.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; simp at hp
      simp only [List.take_append_of_le_length hj]
    rw [hcongr, ih, Option.bind_some]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_left']
    have := run_plain words ((bs.flatMap words).map CompiledLetter.ofLine) [] (.block b)
    simp only [List.length_map, CompiledRole.input, CompiledRole.output, List.append_nil] at this
    rw [this]
    simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
