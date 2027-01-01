module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14RecordPlusDecoRunTrace

/-! The two pieces of a split share the input size. Only a single path of
the word program is unfolded, and the second list adds one terminator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

private theorem cash_part_size (i z : ℕ) (c : Bool) :
    swBits.size (partIf i z c) ≤ 4 * natBitEncoding.size z + 8 := by
  unfold partIf
  split <;> simp only [swBits, sitemBits, NB, BB, listBitEncoding_size_cons',
    prodBitEncoding_size, boolBitEncoding_size, lsize_nil] <;> omega

private theorem cash_children_size (W : WordProgram) (q : SItem) :
    swBits.size (childPorts W q) ≤ swBits.size [q] + (8 * programBits.size W + 24) := by
  rcases q with ⟨i,b⟩
  simp only [childPorts, programBits]
  cases hw : W.getD i .empty with
  | empty | letter =>
    exact Nat.le_add_right _ _
  | dual u =>
    have hu := child_size_le (Or.inr (Or.inr hw))
    have h := cash_part_size i u (!b)
    change swBits.size (partIf i u (!b)) ≤ _
    omega
  | cat u v =>
    have hu := child_size_le (Or.inl ⟨v, hw⟩)
    have hv := child_size_le (a := v) (Or.inr (Or.inl ⟨u, hw⟩))
    have hap : ∀ l r, swBits.size (l ++ r) ≤ swBits.size l + swBits.size r :=
      lsize_append_le sitemBits
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h₁ := cash_part_size i u false
      have h₂ := cash_part_size i v false
      have h₃ := hap (partIf i u false) (partIf i v false)
      omega
    · have h₁ := cash_part_size i v true
      have h₂ := cash_part_size i u true
      have h₃ := hap (partIf i v true) (partIf i u true)
      omega

private theorem cash_splitL (W : WordProgram) (g : SItem → ℕ → List SItem × List SItem)
    (k : ℕ) (hg : ∀ q n, swBits.size (g q n).1 + swBits.size (g q n).2 ≤ swBits.size [q] + k + 2)
    (w : List SItem) (n : ℕ) :
    swBits.size (splitL W g w n).1 + swBits.size (splitL W g w n).2 ≤ swBits.size w + k + 2 := by
  induction w generalizing n with
  | nil =>
    simp only [splitL, swBits, lsize_nil]
    omega
  | cons q tail ih =>
    rw [splitL]
    split
    · have h := hg q n
      have ha := listBitEncoding_size_append sitemBits (g q n).2 tail
      simp only [swBits, listBitEncoding_size_cons', lsize_nil] at h ⊢
      omega
    · have h := ih (n - pLen W q)
      simp only [swBits, listBitEncoding_size_cons'] at h ⊢
      omega

private theorem cash_splitF (W : WordProgram) (f : ℕ) (q : SItem) (n : ℕ) :
    swBits.size (splitF W f q n).1 + swBits.size (splitF W f q n).2 ≤
      swBits.size [q] + f * (8 * programBits.size W + 24) + 2 := by
  induction f generalizing q n with
  | zero =>
    simp only [splitF, swBits, lsize_nil, Nat.zero_mul, Nat.add_zero]
    exact le_rfl
  | succ f ih =>
    rw [splitF, Nat.succ_mul]
    split
    · simp only [swBits, lsize_nil]
      omega
    split
    · simp only [swBits, lsize_nil]
      omega
    have h := cash_splitL W (splitF W f) _ ih (childPorts W q) n
    have hc := cash_children_size W q
    omega

/-- The cost of a single descent pays for both symbolic outputs, at any cut. -/
theorem sSplit_size_sum_le (W : WordProgram) (w : List SItem) (n : ℕ) :
    swBits.size (sSplit W w n).1 + swBits.size (sSplit W w n).2 ≤
      swBits.size w + W.length * (8 * programBits.size W + 24) + 2 :=
  cash_splitL W (splitF W W.length) _ (cash_splitF W W.length) w n


end SymPlGH.Paper.Section14Record
