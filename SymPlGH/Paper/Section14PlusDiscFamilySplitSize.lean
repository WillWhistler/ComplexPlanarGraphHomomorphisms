module

public import SymPlGH.Paper.Section14PlusDiscFamilySplitCursor

/-! A linear bound on the growth of the split cursor in one step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (RB)

private theorem split_part_size (i z : ℕ) (c : Bool) (tail : List (ℕ × Bool)) :
    RB.size (partIf i z c ++ tail) ≤ RB.size tail + 4 * natBitEncoding.size z + 6 := by
  unfold partIf
  split <;> simp only [RB, cportBits, List.cons_append, List.nil_append,
    listBitEncoding_size_cons', prodBitEncoding_size, boolBitEncoding_size] <;> omega

private theorem split_children_size (W : WordProgram) (q : ℕ × Bool) (tail : List (ℕ × Bool)) :
    RB.size (childPorts W q ++ tail) ≤ RB.size (q :: tail) + 8 * programBits.size W + 12 := by
  rcases q with ⟨i,b⟩
  have ht : RB.size tail ≤ RB.size ((i,b) :: tail) := by
    simp only [RB, listBitEncoding_size_cons']
    omega
  simp only [childPorts, programBits]
  cases hw : W.getD i .empty with
  | empty | letter =>
    simp only [List.cons_append, List.nil_append]
    omega
  | dual u =>
    have hu := child_size_le (Or.inr (Or.inr hw))
    have h := split_part_size i u (!b) tail
    change RB.size (partIf i u (!b) ++ tail) ≤ _
    omega
  | cat u v =>
    have hu := child_size_le (Or.inl ⟨v, hw⟩)
    have hv := child_size_le (a := v) (Or.inr (Or.inl ⟨u, hw⟩))
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    · have h₁ := split_part_size i u false (partIf i v false ++ tail)
      have h₂ := split_part_size i v false tail
      omega
    · have h₁ := split_part_size i v true (partIf i u true ++ tail)
      have h₂ := split_part_size i u true tail
      omega

/-- Moving a port from the suffix to the prefix decreases its weight.
Only unfolding a node can grow the cursor, by at most two child ports. -/
theorem splitTick_size (s : SplitCursor) (W : WordProgram) (lens : List ℕ) :
    splitCursorB.size (splitTick W lens s) ≤
      splitCursorB.size s + 8 * splitSourceB.size (W, lens) + 24 := by
  rcases s with ⟨n, todo, done⟩
  cases todo with
  | nil =>
    simp only [splitTick]
    omega
  | cons q tail =>
    simp only [splitTick]
    split
    · have h := natSize_sub_le n (lens.getD q.1 0)
      simp only [splitCursorB, NB, RB, prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc]
      omega
    · split
      · omega
      · have h := split_children_size W q tail
        simp only [splitCursorB, splitSourceB, prodBitEncoding_size]
        omega


end SymPlGH.Paper.Section14Record
