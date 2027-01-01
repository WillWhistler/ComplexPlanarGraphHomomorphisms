module

public import SymPlGH.Paper.Section14PlusWrapCut

/-!
# Number and address sizes of the blocks cut from a compressed cup

At a concatenation each requested cut descends into at most one child.
A split creates one extra block and requires a nonempty list of cuts.
Thus at each level the extra blocks are bounded by the original cut count,
even with repeated cuts and empty blocks.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData}

/-- Counting the entries of disjoint filters does not require distinct entries. -/
private theorem length_split_filters (p q : ℕ → Bool) (h : ∀ n, p n = true → q n = true → False)
    (xs : List ℕ) : (xs.filter p).length + (xs.filter q).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x
    · simpa only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        using Nat.le_succ_of_le ih
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · exact (h x hp hq).elim

/-- A gap can cut the first copy of the string or its reflected copy. -/
theorem wrapCuts_length_le (m n : ℕ) (G : List ℕ) : (wrapCuts m n G).length ≤ G.length := by
  rw [wrapCuts, List.length_append, List.length_map]
  apply length_split_filters
  intro x hx hy
  simp only [decide_eq_true_eq] at hx hy
  omega

/-- Number of blocks produced by a cut, uniformly in the expanded word. -/
theorem refsCut_length_le (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool) (cuts : List ℕ) :
    (refsCut Cat ws f i b cuts).length ≤ 1 + f * cuts.length := by
  induction f generalizing i b cuts with
  | zero => simp [refsCut]
  | succ f ih =>
    rw [refsCut]
    split
    · rename_i h
      have hc : 0 < cuts.length := by
        cases cuts with
        | nil => simp at h
        | cons => simp
      have hsplit (x y : ℕ) (b' : Bool) (m : ℕ) :
          (refsCut Cat ws f x b' (cuts.filter fun c => decide (c < m)) ++
           refsCut Cat ws f y b' ((cuts.filter fun c => decide (m < c)).map (· - m))).length ≤
            1 + (f + 1) * cuts.length := by
        rw [List.length_append]
        refine (Nat.add_le_add (ih _ _ _) (ih _ _ _)).trans ?_
        have hlen := length_split_filters (fun c => decide (c < m)) (fun c => decide (m < c))
          (by intro c h₁ h₂; exact Nat.lt_asymm (of_decide_eq_true h₁) (of_decide_eq_true h₂)) cuts
        have hmul := Nat.mul_le_mul_left f hlen
        rw [Nat.mul_add] at hmul
        rw [List.length_map, Nat.succ_mul]
        omega
      cases ws.getD i .empty with
      | empty | letter => exact Nat.le_add_right 1 _
      | dual j =>
        exact (ih j (!b) cuts).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ f)) _)
      | cat x y =>
        cases b
        · exact hsplit x y false (oflat Cat ws x false).length
        · exact hsplit y x true (oflat Cat ws y true).length
    · exact Nat.le_add_right 1 _

/-- Carrying addresses does not change the number of blocks. -/
theorem refsAt_length_le (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool)
    (a : Occ) (cuts : List ℕ) :
    (refsAt Cat ws f i b a cuts).length ≤ 1 + f * cuts.length := by
  have h := refsCut_length_le Cat ws f i b cuts
  rwa [← refsAt_map Cat ws f i b a cuts, List.length_map] at h

theorem wrapRefs_length_le (Cat : PlusCatalogue P) (r : Record) (o i : ℕ) (b : Bool) (cuts : List ℕ) :
    (wrapRefs Cat r o i b cuts).length ≤ 1 + (i + 1) * cuts.length :=
  refsAt_length_le Cat r.program _ _ _ _ _

private theorem address_sum_le {α : Type} (L : List α) (w : α → ℕ) (n : ℕ)
    (h : ∀ x ∈ L, w x ≤ n) : (L.map w).sum ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ n]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A direct bound in terms of the actual output count. -/
theorem refsAt_address_sum_le_length (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool)
    (a : Occ) (cuts : List ℕ) :
    let L := refsAt Cat ws f i b a cuts
    (L.map fun z => z.2.1.length).sum ≤ L.length * (a.1.length + 2 * f) :=
  address_sum_le _ _ _ fun _ he => (refsAt_bound Cat ws f i b a cuts he).2

theorem wrapRefs_address_sum_le_length (Cat : PlusCatalogue P) (r : Record) (o i : ℕ)
    (b : Bool) (cuts : List ℕ) :
    let L := wrapRefs Cat r o i b cuts
    (L.map fun z => z.2.1.length).sum ≤ L.length * (2 * (i + 1)) := by
  simpa only [wrapRefs, List.length_nil, Nat.zero_add] using
    refsAt_address_sum_le_length Cat r.program (i+1) i b ([], encB ⟨o, 0, 0, b⟩) cuts

/-- Total number of slot entries in the output, allowing an arbitrary initial address. -/
theorem refsAt_address_sum_le (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool)
    (a : Occ) (cuts : List ℕ) :
    ((refsAt Cat ws f i b a cuts).map fun z => z.2.1.length).sum ≤
      (1 + f * cuts.length) * (a.1.length + 2 * f) :=
  (refsAt_address_sum_le_length Cat ws f i b a cuts).trans
    (Nat.mul_le_mul_right _ (refsAt_length_le Cat ws f i b a cuts))

/-- For a wrap the initial address is empty. Each output costs at most
two slot entries per level of the word program. -/
theorem wrapRefs_address_sum_le (Cat : PlusCatalogue P) (r : Record) (o i : ℕ) (b : Bool) (cuts : List ℕ) :
    ((wrapRefs Cat r o i b cuts).map fun z => z.2.1.length).sum ≤
      (1 + (i + 1) * cuts.length) * (2 * (i + 1)) := by
  simpa only [wrapRefs, List.length_nil, Nat.zero_add] using
    refsAt_address_sum_le Cat r.program (i+1) i b ([], encB ⟨o, 0, 0, b⟩) cuts

/-- Applied to the original gap list, the whole list of blocks and its
slot entries are bounded in terms of the two compressed input lengths. -/
theorem wrapRefs_program_bounds (Cat : PlusCatalogue P) (r : Record) (o i : ℕ) (b : Bool)
    (hi : i < r.program.length) (m n : ℕ) (G : List ℕ) :
    let L := wrapRefs Cat r o i b (wrapCuts m n G)
    L.length ≤ 1 + r.program.length * G.length ∧
      (L.map fun z => z.2.1.length).sum ≤ (1 + r.program.length * G.length) * (2 * r.program.length) := by
  have hlen : 1 + (i + 1) * (wrapCuts m n G).length ≤ 1 + r.program.length * G.length :=
    Nat.add_le_add_left (Nat.mul_le_mul hi (wrapCuts_length_le m n G)) _
  exact ⟨(wrapRefs_length_le Cat r o i b _).trans hlen,
    (wrapRefs_address_sum_le Cat r o i b _).trans (Nat.mul_le_mul hlen (Nat.mul_le_mul_left 2 hi))⟩

/-- Moving into the next wrap does not increase the gap count. -/
theorem innerGaps_length_le (m : ℕ) (G : List ℕ) : (innerGaps m G).length ≤ G.length := by
  rw [innerGaps, List.length_map]
  exact List.length_filter_le _ _

/-- When placing a cup, the requested gaps are supplied in each of the two
halves. The resulting block count is still polynomial in the input lengths. -/
theorem cupBlocks_length_le (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ) (G : List ℕ) :
    (cupBlocks Cat ws p G).length ≤ 1 + (p + 1) * (2 * G.length) := by
  rw [cupBlocks, List.length_map]
  refine (refsCut_length_le Cat ws _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  refine (wrapCuts_length_le _ _ _).trans ?_
  rw [List.length_append, List.length_map, two_mul]


end SymPlGH.Paper.Section14Composite
