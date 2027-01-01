module

public import SymPlGH.Paper.Section14PlusWrapSplitLength

/-!
# Encoding sizes during simultaneous subdivision

Each child carries a sublist of cut positions, possibly translated down.
The encoding of those positions cannot grow. A step reads a node number
and two new address slots from the fixed tables. This gives an additive
bound on each job along its path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record

theorem cutBefore_size_le (m : ℕ) (cuts : List ℕ) :
    LNB.size (cutBefore m cuts) ≤ LNB.size cuts := by
  unfold cutBefore LNB
  induction cuts with
  | nil => exact le_rfl
  | cons c cuts ih =>
    rw [List.filter_cons, listBitEncoding_size_cons']
    split
    · rw [listBitEncoding_size_cons']
      omega
    · omega

theorem cutAfter_size_le (m : ℕ) (cuts : List ℕ) :
    LNB.size (cutAfter m cuts) ≤ LNB.size cuts := by
  unfold cutAfter LNB
  induction cuts with
  | nil => exact le_rfl
  | cons c cuts ih =>
    rw [List.filter_cons, listBitEncoding_size_cons']
    split
    · rw [List.map_cons, listBitEncoding_size_cons']
      have := natSize_sub_le c m
      omega
    · omega

private theorem cat_right_code_le (X : ℕ) :
    natBitEncoding.size (X - 2 + 1) ≤ natBitEncoding.size X + 1 := by
  by_cases h : X = 0
  · subst X
    decide
  exact (natBitEncoding_size_mono (show X - 2 + 1 ≤ X by omega)).trans (Nat.le_succ _)

/-- Each step adds at most a linear function of the database size, even
for an out-of-bounds table lookup or a node referring to itself. -/
theorem cutChildren_size_le (db : CutDB) (z : CutJob) {y : CutJob} (hy : y ∈ cutChildren db z) :
    cutJobB.size y ≤ cutJobB.size z + 128 * (cutDBB.size db + 1) := by
  rcases db with ⟨ws, addrs, lens⟩
  rcases z with ⟨⟨i, b⟩, a, cuts⟩
  have h0 : natBitEncoding.size 0 ≤ 1 := by decide
  have h1 : natBitEncoding.size 1 ≤ 1 := by decide
  have hA := lsize_getD_le addrs i
  have hA1 := natSize_sub_le (addrs.getD i 0) 1
  have hA2 := natSize_sub_le (addrs.getD i 0) 2
  have hA3 := cat_right_code_le (addrs.getD i 0)
  simp only [cutChildren] at hy
  split at hy
  · cases hw : ws.getD i .empty with
    | empty | letter =>
      rw [hw] at hy
      have := List.mem_singleton.mp hy
      subst y
      exact Nat.le_add_right _ _
    | dual u =>
      have hu := child_size_le (Or.inr (Or.inr hw))
      rw [hw] at hy
      have := List.mem_singleton.mp hy
      subst y
      simp only [cutJobB, cutDBB, dualAddress, partOcc, NB, BB, LNB, prodBitEncoding_size,
        boolBitEncoding_size, listBitEncoding_size_cons']
      omega
    | cat u v =>
      have hu := child_size_le (Or.inl ⟨v, hw⟩)
      have hv := child_size_le (a := v) (Or.inr (Or.inl ⟨u, hw⟩))
      have hbu := cutBefore_size_le (lens.getD u 0) cuts
      have hau := cutAfter_size_le (lens.getD u 0) cuts
      have hbv := cutBefore_size_le (lens.getD v 0) cuts
      have hav := cutAfter_size_le (lens.getD v 0) cuts
      rw [hw] at hy
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;>
          simp only [cutJobB, cutDBB, catAddress, partOcc, NB, BB, LNB, prodBitEncoding_size,
            boolBitEncoding_size, listBitEncoding_size_cons', Nat.add_zero] at hbu hau hbv hav ⊢ <;>
          omega
  · have := List.mem_singleton.mp hy
    subst y
    exact Nat.le_add_right _ _

/-- Any job remaining after f levels has acquired at most f increments. -/
theorem cutLayer_size_mem (db : CutDB) (z : CutJob) (f : ℕ) {y : CutJob} (hy : y ∈ cutLayer db f z) :
    cutJobB.size y ≤ cutJobB.size z + f * (128 * (cutDBB.size db + 1)) := by
  induction f generalizing z with
  | zero =>
    simp only [cutLayer, List.mem_singleton] at hy
    subst y
    simp
  | succ f ih =>
    rw [cutLayer, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    have hi := ih x hy
    have hs := cutChildren_size_le db z hx
    rw [Nat.succ_mul]
    omega

private theorem cutJobs_size_bound (L : List CutJob) (B : ℕ) (h : ∀ y ∈ L, cutJobB.size y + 1 ≤ B) :
    cutJobsB.size L ≤ 2 + L.length * (2 * B) := by
  unfold cutJobsB
  induction L with
  | nil => simp only [lsize_nil, List.length_nil, zero_mul, add_zero, le_refl]
  | cons y L ih =>
    have h₁ := h y List.mem_cons_self
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [listBitEncoding_size_cons', List.length_cons, Nat.succ_mul L.length (2 * B)]
    omega

/-- A more precise bound before replacing the two factors by a common polynomial. -/
theorem cutLayer_size_bound (db : CutDB) (z : CutJob) (f : ℕ) :
    cutJobsB.size (cutLayer db f z) ≤
      2 + (1 + f * z.2.2.length) * (2 * (cutJobB.size z + f * (128 * (cutDBB.size db + 1)) + 1)) := by
  refine (cutJobs_size_bound _ _ (fun y hy =>
    Nat.add_le_add_right (cutLayer_size_mem db z f hy) 1)).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (cutLayer_length_le db f z)) _

private theorem cut_count_le_size (z : CutJob) : z.2.2.length ≤ cutJobB.size z := by
  have := length_le_listBitEncodingSize natBitEncoding z.2.2
  simp only [cutJobB, LNB, prodBitEncoding_size]
  omega

private theorem cut_polynomial (A D f c : ℕ) (hc : c ≤ A) :
    2 + (1 + f * c) * (2 * (A + f * (128 * (D + 1)) + 1)) ≤ 260 * (A + D + f + 1) ^ 4 := by
  let N := A + D + f + 1
  have hN : 1 ≤ N := by unfold N; omega
  have hn : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hN
  have hlen : 1 + f * c ≤ N^2 := by
    have h' := Nat.mul_le_mul_left f (show c ≤ N by unfold N; omega)
    rw [sq]
    have h'' := Nat.mul_le_mul_right N (show f + 1 ≤ N by unfold N; omega)
    rw [Nat.succ_mul] at h''
    omega
  have hjob : A + f * (128 * (D + 1)) + 1 ≤ 129 * N ^ 2 := by
    have hA : A + 1 ≤ N := by unfold N; omega
    have hm := Nat.mul_le_mul (show f ≤ N by unfold N; omega) (show D + 1 ≤ N by unfold N; omega)
    rw [Nat.mul_left_comm f 128, sq]
    rw [sq] at hn
    omega
  have h4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
  calc
    _ ≤ 2 * N ^ 4 + N ^ 2 * (2 * (129 * N ^ 2)) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul hlen (Nat.mul_le_mul_left 2 hjob))
    _ = 260 * N ^ 4 := by ring

/-- Uniform polynomial bound for every intermediate list of jobs. -/
theorem cutLayer_size (db : CutDB) (z : CutJob) (f : ℕ) :
    cutJobsB.size (cutLayer db f z) ≤ 260 * (cutJobB.size z + cutDBB.size db + f + 1) ^ 4 :=
  (cutLayer_size_bound db z f).trans (cut_polynomial _ _ _ _ (cut_count_le_size z))


end SymPlGH.Paper.Section14Composite
