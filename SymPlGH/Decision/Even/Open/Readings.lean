module

public import SymPlGH.Decision.Even.Open.State
public import SymPlGH.Decision.Even.Open.M2Local

/-!
# Readings of the white regions under the moves

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the inputs at that
boundary by planar composition; a returning old edge is cut twice and stays
outside): a move changes the reading of a white region in two ways only.

* **Merged entries.** Entries of consecutive darts of a face combine into the entry of a surviving dart; the reading,
  as a list, is unchanged (`Deco.chain_append`, `Deco.reading_cons`).
* **An inserted cup.** A new wire joins two new legs inside one entry; the reading gains the block of the two legs
  (`insert_cup_value`: the region map with the cup inserted at that place reads the old map times the indicator of
  the cup).

The outer region is read from the marks (`afterMark`); an insertion away from the marks is an insertion of the
rotated reading (`afterMark_insert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {D : Type}

/-- **The pairs of a run**: each dart with the dart before it, `p` before the first. -/
def pairsOf (p : D) : List D → List (D × D)
  | [] => []
  | w :: ws => (w, p) :: pairsOf w ws

/-- The first entry of every pair of `pairsOf p L` lies in `L`. -/
theorem mem_pairsOf_fst {p : D} : ∀ {L : List D} {pr : D × D}, pr ∈ pairsOf p L → pr.1 ∈ L
  | [], _, h => absurd h List.not_mem_nil
  | w :: ws, pr, h => by
      simp only [pairsOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem w (mem_pairsOf_fst h)

/-- The pairs of a run whose darts follow each other under `p'`, read from a dart before its first. -/
theorem pairsOf_step_gen {p' : Equiv.Perm D} : ∀ (q : D) (L : List D), (∀ w, L.head? = some w → p' q = w) →
    (∀ (i : ℕ) (h : i + 1 < L.length), p' L[i] = L[i + 1]) → ∀ pr ∈ pairsOf q L, p' pr.2 = pr.1
  | q, [], _, _, pr, h => absurd h List.not_mem_nil
  | q, w :: ws, hq, hc, pr, h => by
      simp only [pairsOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact hq _ rfl
      · refine pairsOf_step_gen w ws (fun w' hw' => ?_) (fun i hi => ?_) pr h
        · cases ws with
          | nil => simp at hw'
          | cons w'' ws' =>
              simp only [List.head?_cons, Option.some.injEq] at hw'
              subst hw'
              simpa using hc 0 (by simp)
        · have h' := hc (i + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h'
          exact h'

/-- **The pairs of a listed cycle are the steps of the permutation**: in a cycle list of `p'`, read from its last dart,
the dart after each pair's second is its first. -/
theorem pairsOf_step {p' : Equiv.Perm D} {L : List D} (hL : IsCycleList p' L) :
    ∀ pr ∈ pairsOf (L.getLast hL.ne_nil) L, p' pr.2 = pr.1 := by
  have hlen := hL.length_pos
  refine pairsOf_step_gen _ L (fun w hw => ?_) (fun i hi => ?_)
  · rw [List.getLast_eq_getElem, hL.2.2 (L.length - 1) (by omega)]
    have : (L.length - 1 + 1) % L.length = 0 := by rw [Nat.sub_add_cancel hlen, Nat.mod_self]
    simp only [this]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hw
    exact Option.some.inj hw
  · rw [hL.2.2 i (by omega)]
    simp only [Nat.mod_eq_of_lt hi]

namespace Deco

variable (dc : Deco D)

/-- The chain of the empty list is empty. -/
theorem chain_nil (p : D) : dc.chain p [] = [] := rfl

/-- The chain of `w :: L` is the chain of `L` from `w` followed by the entry from `p` to `w`. -/
theorem chain_cons (p w : D) (L : List D) : dc.chain p (w :: L) = dc.chain w L ++ dc.entry w p := rfl

/-- **The entries of a run split at a concatenation**: the later run first, read from the last dart of the earlier
run. -/
theorem chain_append : ∀ (p : D) (L₁ L₂ : List D),
    dc.chain p (L₁ ++ L₂) = dc.chain (L₁.getLast?.getD p) L₂ ++ dc.chain p L₁
  | p, [], L₂ => by simp [chain]
  | p, w :: L₁, L₂ => by
      rw [List.cons_append, chain_cons, chain_append w L₁ L₂, chain_cons, List.getLast?_cons, Option.getD_some,
        List.append_assoc]

/-- The reading of a face listed from `w` ends with the entry of `w`, read from the last dart. -/
theorem reading_cons (w : D) (L : List D) :
    dc.reading (w :: L) = dc.chain w L ++ dc.entry w (L.getLast?.getD w) := by
  simp only [reading, List.getLast?_cons, chain_cons]

/-- Runs with the same entries along their consecutive darts have the same reading. -/
theorem chain_congr (dc' : Deco D) : ∀ (p : D) (L : List D),
    (∀ w ∈ L, ∀ w', (w' = p ∨ w' ∈ L) → dc'.entry w w' = dc.entry w w') → dc'.chain p L = dc.chain p L
  | p, [], _ => rfl
  | p, w :: L, h => by
      simp only [chain_cons]
      rw [h w List.mem_cons_self p (Or.inl rfl),
        chain_congr dc' w L fun x hx x' hx' => h x (List.mem_cons_of_mem w hx) x'
          (hx'.elim (fun e => Or.inr (e ▸ List.mem_cons_self)) fun m => Or.inr (List.mem_cons_of_mem w m))]

/-- **The reading of a face after two of its darts leave**: listed from the first of the two, the reading of the
face is the run of the rest followed by the three entries that merge; the shorter list reads the run followed by the
merged entry. -/
theorem reading_three (rc rb lb : D) (L : List D) :
    dc.reading (rc :: rb :: lb :: L) =
      dc.chain lb L ++ (dc.entry lb rb ++ dc.entry rb rc ++ dc.entry rc ((lb :: L).getLast?.getD lb)) := by
  have hg : (rc :: rb :: lb :: L).getLast? = (lb :: L).getLast? := by simp [List.getLast?_cons]
  simp only [reading, hg, List.getLast?_cons, Option.getD_some, chain_cons, List.append_assoc]

/-- The reading of a list is its chain followed by the closing entry. -/
theorem reading_one (lb : D) (L : List D) :
    dc.reading (lb :: L) = dc.chain lb L ++ dc.entry lb ((lb :: L).getLast?.getD lb) := by
  simp only [reading_cons, List.getLast?_cons, Option.getD_some]

/-- Runs with the same entries at their pairs have the same reading. -/
theorem chain_congr_pairs (dc' : Deco D) : ∀ (p : D) (L : List D),
    (∀ pr ∈ pairsOf p L, dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2) → dc'.chain p L = dc.chain p L
  | p, [], _ => rfl
  | p, w :: L, h => by
      simp only [chain_cons]
      rw [h (w, p) (by simp [pairsOf]),
        chain_congr_pairs dc' w L fun pr hpr => h pr (by simp [pairsOf, hpr])]

/-- **An insertion at the pair of one dart is an insertion in the run.** -/
theorem chain_insert_pairs (dc' : Deco D) (ra : D) (X blk : List Item) : ∀ (p : D) (L : List D),
    ra ∈ L → L.Nodup →
    (∀ pr ∈ pairsOf p L, pr.1 ≠ ra → dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2) →
    (∀ pr ∈ pairsOf p L, pr.1 = ra → ∃ Y, dc.entry pr.1 pr.2 = X ++ Y ∧ dc'.entry pr.1 pr.2 = X ++ blk ++ Y) →
    ∃ A B, dc.chain p L = A ++ B ∧ dc'.chain p L = A ++ blk ++ B
  | p, [], h, _, _, _ => absurd h List.not_mem_nil
  | p, w :: L, hra, hnd, hsame, hins => by
      have hnd' := List.nodup_cons.mp hnd
      have hsame' : ∀ pr ∈ pairsOf w L, pr.1 ≠ ra → dc'.entry pr.1 pr.2 = dc.entry pr.1 pr.2 :=
        fun pr hpr hne => hsame pr (by simp [pairsOf, hpr]) hne
      have hins' : ∀ pr ∈ pairsOf w L, pr.1 = ra → ∃ Y, dc.entry pr.1 pr.2 = X ++ Y ∧
          dc'.entry pr.1 pr.2 = X ++ blk ++ Y := fun pr hpr he => hins pr (by simp [pairsOf, hpr]) he
      simp only [chain_cons]
      by_cases hw : w = ra
      · subst hw
        have hrest : dc'.chain w L = dc.chain w L := chain_congr_pairs dc dc' w L fun pr hpr =>
          hsame' pr hpr fun e => hnd'.1 (e ▸ mem_pairsOf_fst hpr)
        obtain ⟨Y, h₁, h₂⟩ := hins (w, p) (by simp [pairsOf]) rfl
        refine ⟨dc.chain w L ++ X, Y, ?_, ?_⟩
        · rw [h₁, List.append_assoc]
        · rw [hrest, h₂]; simp only [List.append_assoc]
      · have hra' : ra ∈ L := (List.mem_cons.mp hra).resolve_left fun e => hw e.symm
        obtain ⟨A, B, h₁, h₂⟩ := chain_insert_pairs dc' ra X blk w L hra' hnd'.2 hsame' hins'
        refine ⟨A, B ++ dc.entry w p, ?_, ?_⟩
        · rw [h₁, List.append_assoc]
        · rw [h₂, hsame (w, p) (by simp [pairsOf]) hw]; simp only [List.append_assoc]

end Deco

/-! ### Inserting a cup in a region map -/

/-- The legs of a concatenation of items are the concatenation of the legs. -/
theorem itemLegs_append (A B : List Item) : itemLegs (A ++ B) = itemLegs A ++ itemLegs B := by
  simp [itemLegs, List.filterMap_append]

/-- The legs of a list of leg items are the list. -/
theorem itemLegs_map_inl (a : List ℕ) : itemLegs (a.map Sum.inl) = a := filterMap_getLeft_map_inl a

/-- **The value of a region map with a cup inserted**: if the new reading is the old one with a block of legs `blk`
inserted after `A`, the map `insertF |A| |blk| Ψ s` reads the old map on the old legs times `s` on the block. -/
theorem insert_cup_value (Ψ s : List ℕ → ℂ) (A B : List Item) (blk : List ℕ) (ℓ : ℕ → ℕ) :
    SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length blk.length Ψ s
        ((itemLegs (A ++ blk.map Sum.inl ++ B)).map ℓ) =
      Ψ ((itemLegs (A ++ B)).map ℓ) * s (blk.map ℓ) := by
  rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, itemLegs_append, List.map_append, List.map_append,
    List.map_append, SymPlGH.Decision.Even.PlaneMaps.insertF_apply Ψ s _ _ _ (by simp) (by simp)]

/-! ### Insertion away from the marks -/

/-- The cup of a word read as an indicator: the second half reverses the first. -/
def cupLen (n : ℕ) (l : List ℕ) : ℂ := if l.drop n = (l.take n).reverse then 1 else 0

/-- The cup value of `yf ++ reverse ys` is the join value. -/
theorem cupVal_join (yf ys : List ℕ) (ℓ : ℕ → ℕ) :
    cupLen yf.length ((yf ++ ys.reverse).map ℓ) = joinVal yf ys ℓ := by
  simp only [cupLen, joinVal, List.map_append, List.map_reverse]
  rw [List.drop_left' (by simp), List.take_left' (by simp)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (List.reverse_injective h1).symm h2
  · exact absurd (by rw [h2]) h1
  · rfl

/-! ### Insertions read from a mark -/

/-- **An insertion away from the marks is an insertion of the reading from a mark.** -/
theorem afterMark_insert (A B blk : List Item) (m : ℕ) (hm : Sum.inr m ∈ A ++ B) (hblk : Sum.inr m ∉ blk) :
    ∃ A' B', afterMark (A ++ B) m = A' ++ B' ∧ afterMark (A ++ blk ++ B) m = A' ++ blk ++ B' := by
  unfold afterMark
  by_cases hA : Sum.inr m ∈ A
  · set i := A.idxOf (Sum.inr m) with hi
    have hlt : i < A.length := List.idxOf_lt_length_iff.mpr hA
    have e₁ : (A ++ B).idxOf (Sum.inr m) = i := List.idxOf_append_of_mem hA
    have e₂ : (A ++ blk ++ B).idxOf (Sum.inr m) = i := by
      rw [List.append_assoc]; exact List.idxOf_append_of_mem hA
    refine ⟨A.drop (i + 1), B ++ A.take (i + 1), ?_, ?_⟩
    · rw [e₁, List.rotate_eq_drop_append_take (by simp; omega), List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by omega), List.append_assoc]
    · rw [e₂, List.rotate_eq_drop_append_take (by simp; omega), List.append_assoc,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      simp only [List.append_assoc]
  · have hB : Sum.inr m ∈ B := (List.mem_append.mp hm).resolve_left hA
    set j := B.idxOf (Sum.inr m) with hj
    have hlt : j < B.length := List.idxOf_lt_length_iff.mpr hB
    have e₁ : (A ++ B).idxOf (Sum.inr m) = A.length + j := List.idxOf_append_of_notMem hA
    have hAb : Sum.inr m ∉ A ++ blk := fun h => (List.mem_append.mp h).elim hA hblk
    have e₂ : (A ++ blk ++ B).idxOf (Sum.inr m) = A.length + blk.length + j := by
      rw [List.idxOf_append_of_notMem hAb, ← hj]; simp
    refine ⟨B.drop (j + 1) ++ A, B.take (j + 1), ?_, ?_⟩
    · rw [e₁, List.rotate_eq_drop_append_take (by simp; omega)]
      rw [show A.length + j + 1 = A.length + (j + 1) by omega, List.drop_append, List.take_append]
      simp only [List.drop_eq_nil_of_le (show A.length ≤ A.length + (j + 1) by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.take_of_length_le (show A.length ≤ A.length + (j + 1) by omega),
        List.append_assoc]
    · rw [e₂, List.rotate_eq_drop_append_take (by simp; omega)]
      rw [show A.length + blk.length + j + 1 = (A ++ blk).length + (j + 1) by simp; omega, List.drop_append,
        List.take_append]
      simp only [List.drop_eq_nil_of_le (show (A ++ blk).length ≤ (A ++ blk).length + (j + 1) by omega),
        List.nil_append, Nat.add_sub_cancel_left,
        List.take_of_length_le (show (A ++ blk).length ≤ (A ++ blk).length + (j + 1) by omega), List.append_assoc]

/-- **The position of a fresh leg**: in a reading with a block inserted after `A`, the first leg of the block sits at
the number of legs of `A`, when it is not a leg of `A`. -/
theorem idxOf_insert (A B : List Item) (y₀ : ℕ) (rest : List ℕ) (hA : y₀ ∉ itemLegs A) :
    (itemLegs (A ++ (y₀ :: rest).map Sum.inl ++ B)).idxOf y₀ = (itemLegs A).length := by
  rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, List.append_assoc, List.idxOf_append_of_notMem hA]
  simp

end SymPlGH.Decision.Even.Open
