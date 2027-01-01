module

public import SymPlGH.Algorithm.Bands.FirstOcc

/-!
# First occurrences by summaries

Section 14: the first occurrence of an identifier in an ordered collection of blocks is found from
its presence and its first and last indices stored at each word node. The word on every block is one new node of the
word program (`blockSlices`, by `WProg.slice`); the summary of a word for an identifier is its length and the first
index of the identifier in it and in its reverse (`occSumm`, the length when absent); the first coordinate of the
identifier in a block is read off the summary of the word on the block (`blockHit`), and the first block with a hit
gives the first occurrence (`firstOccSum`, `firstOccSum_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace WProg

/-- **A prefix or a suffix of a node of the program is a node of the extended program.** -/
theorem piece_lt (ps : WProg) : ∀ (i k : ℕ) (front : Bool), i < ps.length →
    (piece ps i k front).2 < (piece ps i k front).1.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front hi
  rw [piece]
  generalize node ps i = n
  cases n <;> simp only <;> split_ifs
  all_goals first
    | exact hi
    | exact push_lt _ _
    | exact ih _ (by assumption) _ _ (by omega)

/-- **A subword of a node of the program is a node of the extended program.** -/
theorem slice_lt (ps : WProg) {i : ℕ} (hi : i < ps.length) (s l : ℕ) :
    (slice ps i s l).2 < (slice ps i s l).1.length :=
  piece_lt _ _ _ _ (piece_lt ps i s false hi)

end WProg

/-! ## The summary of a word and the first coordinate in a block -/

/-- **The summary of a word for an identifier**: its length and the first index of the identifier in it and in its
reverse (the length when absent). -/
def occSumm (v : ℕ) (u : List ℕ) : ℕ × ℕ × ℕ := (u.length, u.findIdx (· == v), u.reverse.findIdx (· == v))

/-- **The word on a block** `(start, length, forward)`: the values at its coordinates, in increasing order. -/
def blockWord (u : List ℕ) (b : ℕ × ℕ × Bool) : List ℕ := (u.drop b.1).take b.2.1

/-- **The first coordinate of an identifier in a block** from the summary `t` of the word on the block: in increasing
order on a forward block, in decreasing order otherwise. -/
def blockHit (b : ℕ × ℕ × Bool) (t : ℕ × ℕ × ℕ) : Option ℕ :=
  if b.2.2 then (if t.2.1 < t.1 then some (b.1 + t.2.1) else none)
  else if t.2.2 < t.1 then some (b.1 + (t.1 - 1 - t.2.2)) else none

/-- Two predicates that agree on every member of a list find the same first element. -/
theorem find?_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
        find?_congr_mem fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- The first index below `N` carrying a nonzero identifier is its first index among the first `N` values. -/
theorem find?_range_getD {v : ℕ} (hv : v ≠ 0) : ∀ (w : List ℕ) (N : ℕ),
    (List.range N).find? (fun j => w.getD j 0 = v) = (w.take N).findIdx? (· == v)
  | [], N => by
      rw [List.take_nil, List.findIdx?_nil, List.find?_eq_none]
      intro x _
      simpa using Ne.symm hv
  | _ :: _, 0 => rfl
  | a :: w, N + 1 => by
      rw [List.range_succ_eq_map, List.find?_cons, List.take_succ_cons, List.findIdx?_cons, List.find?_map,
        ← find?_range_getD hv w N]
      by_cases ha : a = v
      · simp [ha]
      · simp only [List.getD_cons_zero, ha, decide_false, ↓reduceIte, beq_iff_eq]
        rfl

/-- The optional first index of `v` in `w` is `some` of its first index when that is within the
    list and `none` otherwise. -/
theorem findIdx?_beq_eq (w : List ℕ) (v : ℕ) :
    w.findIdx? (· == v) = if w.findIdx (· == v) < w.length then some (w.findIdx (· == v)) else none := by
  rw [List.findIdx?_eq_guard_findIdx_lt]
  by_cases h : w.findIdx (· == v) < w.length <;> simp [Option.guard, h]

/-- **The first coordinate of a nonzero identifier in a forward block.** -/
theorem find?_range'_getD (u : List ℕ) {v : ℕ} (hv : v ≠ 0) (s l : ℕ) :
    (List.range' s l).find? (fun x => u.getD x 0 = v) =
      blockHit (s, l, true) (occSumm v (blockWord u (s, l, true))) := by
  rw [List.range'_eq_map_range, List.find?_map]
  have hp : ((fun x => decide (u.getD x 0 = v)) ∘ fun x => s + x) = fun j => decide ((u.drop s).getD j 0 = v) := by
    funext j
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hp, find?_range_getD hv, findIdx?_beq_eq]
  unfold blockHit occSumm blockWord
  simp only [↓reduceIte]
  by_cases h : ((u.drop s).take l).findIdx (· == v) < ((u.drop s).take l).length
  · simp only [h, ↓reduceIte, Option.map_some]
  · simp only [h, ↓reduceIte, Option.map_none]

/-- **The first coordinate of a nonzero identifier in a backward block.** -/
theorem find?_reverse_range'_getD (u : List ℕ) {v : ℕ} (hv : v ≠ 0) (s l : ℕ) :
    (List.range' s l).reverse.find? (fun x => u.getD x 0 = v) =
      blockHit (s, l, false) (occSumm v (blockWord u (s, l, false))) := by
  unfold blockHit occSumm blockWord
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hw : (u.drop s).take l = w
  have hlen : w.length = min l (u.length - s) := by rw [← hw]; simp
  have hsplit : List.range' s l = List.range' s w.length ++ List.range' (s + w.length) (l - w.length) := by
    rw [show s + w.length = s + 1 * w.length by omega, List.range'_append]
    congr 1
    omega
  have hnone : (List.range' (s + w.length) (l - w.length)).reverse.find? (fun x => u.getD x 0 = v) = none := by
    rw [List.find?_eq_none]
    intro x hx
    rw [List.mem_reverse, List.mem_range'_1] at hx
    have hx' : u.length ≤ x := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hx']
    simpa using Ne.symm hv
  rw [hsplit, List.reverse_append, List.find?_append, hnone, Option.none_or, List.reverse_range', List.find?_map]
  have hq : ∀ x ∈ List.range w.length, ((fun x => decide (u.getD x 0 = v)) ∘ fun x => s + w.length - 1 - x) x =
      (fun j => decide (w.reverse.getD j 0 = v)) x := by
    intro x hx
    rw [List.mem_range] at hx
    have hx2 : w.length - 1 - x < w.length := by omega
    have e1 : u.getD (s + w.length - 1 - x) 0 = w.getD (w.length - 1 - x) 0 := by
      have hk : w.length - 1 - x < l := by omega
      rw [show s + w.length - 1 - x = s + (w.length - 1 - x) by omega]
      generalize w.length - 1 - x = k at hk ⊢
      rw [← hw, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
        List.getElem?_drop]
    have e2 : w.reverse.getD x 0 = w.getD (w.length - 1 - x) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
    simp only [Function.comp_apply, e1, e2]
  rw [find?_congr_mem hq, find?_range_getD hv, List.take_of_length_le (by simp), findIdx?_beq_eq]
  simp only [List.length_reverse]
  by_cases h : w.reverse.findIdx (· == v) < w.length
  · simp only [h, ↓reduceIte, Option.map_some]
    congr 1
    omega
  · simp [h]

/-- **The first coordinate of a nonzero identifier in a block** is read off the summary of the word on the block. -/
theorem find?_block (u : List ℕ) {v : ℕ} (hv : v ≠ 0) (b : ℕ × ℕ × Bool) :
    (if b.2.2 then List.range' b.1 b.2.1 else (List.range' b.1 b.2.1).reverse).find? (fun x => u.getD x 0 = v) =
      blockHit b (occSumm v (blockWord u b)) := by
  obtain ⟨s, l, f⟩ := b
  cases f
  · exact find?_reverse_range'_getD u hv s l
  · exact find?_range'_getD u hv s l

/-! ## The words on the blocks and the search -/

/-- One block: its word written as a new node of the program, its address appended. -/
def sliceStep (root : ℕ) (st : WProg × List ℕ) (b : ℕ × ℕ × Bool) : WProg × List ℕ :=
  ((WProg.slice st.1 root b.1 b.2.1).1, st.2 ++ [(WProg.slice st.1 root b.1 b.2.1).2])

/-- **The program extended by the words on the blocks** of the word at `root`, with their addresses in the order of
the blocks. -/
def blockSlices (wp : WProg) (root : ℕ) (blocks : List (ℕ × ℕ × Bool)) : WProg × List ℕ :=
  blocks.foldl (sliceStep root) (wp, [])

/-- Folding the slice step over a list of blocks only appends to the word program and to the
    address list, and the appended addresses match the blocks one to one, each a valid address
    whose identifiers are the block word of `u` for its block. -/
theorem foldl_sliceStep (root : ℕ) (u : List ℕ) : ∀ (blocks : List (ℕ × ℕ × Bool)) (st : WProg × List ℕ),
    root < st.1.length → WProg.ids st.1 root = u →
      (∃ e, (blocks.foldl (sliceStep root) st).1 = st.1 ++ e) ∧
      ∃ new, (blocks.foldl (sliceStep root) st).2 = st.2 ++ new ∧
        List.Forall₂ (fun b a => a < (blocks.foldl (sliceStep root) st).1.length ∧
          WProg.ids (blocks.foldl (sliceStep root) st).1 a = blockWord u b) blocks new
  | [], st, _, _ => ⟨⟨[], by simp⟩, [], by simp, .nil⟩
  | b :: bs, st, hroot, hu => by
      obtain ⟨he, hw⟩ := WProg.slice_spec st.1 root b.1 b.2.1
      have hlt := WProg.slice_lt st.1 hroot b.1 b.2.1
      have hroot' : root < (sliceStep root st b).1.length := WProg.lt_length_of_ext he hroot
      have hu' : WProg.ids (sliceStep root st b).1 root = u := by
        unfold WProg.ids at hu ⊢
        rw [sliceStep, WProg.word_ext _ _ he hroot, hu]
      obtain ⟨⟨e2, he2⟩, new, hnew, hF⟩ := foldl_sliceStep root u bs (sliceStep root st b) hroot' hu'
      rw [List.foldl_cons]
      refine ⟨?_, (WProg.slice st.1 root b.1 b.2.1).2 :: new, ?_, .cons ⟨?_, ?_⟩ hF⟩
      · obtain ⟨e1, he1⟩ := he
        exact ⟨e1 ++ e2, by rw [he2, sliceStep, he1, List.append_assoc]⟩
      · rw [hnew, sliceStep, List.append_assoc, List.singleton_append]
      · rw [he2, List.length_append]
        exact Nat.lt_of_lt_of_le hlt (by simp [sliceStep])
      · have hlt' : (WProg.slice st.1 root b.1 b.2.1).2 < (sliceStep root st b).1.length := hlt
        unfold WProg.ids at hu ⊢
        rw [he2, WProg.word_append _ _ _ _ hlt']
        show WProg.word id (fun _ => id) (WProg.slice st.1 root b.1 b.2.1).1 (WProg.slice st.1 root b.1 b.2.1).2 =
          blockWord u b
        rw [hw, hu]
        rfl

/-- If `F (a, b) = G a` whenever `R a b`, then for elementwise related lists the first value found
    by `F` along their zip is the first value found by `G` along the first list. -/
theorem findSome?_zip_of_forall₂ {α β γ : Type} {R : α → β → Prop} {F : α × β → Option γ} {G : α → Option γ}
    (hFG : ∀ a b, R a b → F (a, b) = G a) {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    (l₁.zip l₂).findSome? F = l₁.findSome? G := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.zip_cons_cons, List.findSome?_cons, List.findSome?_cons, hFG _ _ hab, ih]

/-- **The first occurrences of the identifiers `1, …, d` by summaries**: for every identifier, the first block whose
word carries it, and its first coordinate there. -/
def firstOccSum (wp : WProg) (root d : ℕ) (blocks : List (ℕ × ℕ × Bool)) : List (Option ℕ) :=
  (List.range d).map fun i =>
    (blocks.zip (blockSlices wp root blocks).2).findSome? fun ba =>
      blockHit ba.1 (occSumm (i + 1) (WProg.ids (blockSlices wp root blocks).1 ba.2))

/-- **The first occurrences by summaries are the first occurrences.** -/
theorem firstOccSum_eq (wp : WProg) {root : ℕ} (hroot : root < wp.length) (d : ℕ) (blocks : List (ℕ × ℕ × Bool)) :
    firstOccSum wp root d blocks = firstOcc wp root d blocks := by
  obtain ⟨-, new, hnew, hF⟩ := foldl_sliceStep root (WProg.ids wp root) blocks (wp, []) hroot rfl
  unfold firstOccSum firstOcc blockSlices
  rw [hnew, List.nil_append]
  refine List.map_congr_left fun i _ => ?_
  rw [blockCoords, List.find?_flatMap]
  refine findSome?_zip_of_forall₂ (fun b a h => ?_) hF
  simp only
  rw [h.2]
  exact (find?_block _ (Nat.succ_ne_zero i) b).symm

end SymPlGH.Algorithm.Bands
