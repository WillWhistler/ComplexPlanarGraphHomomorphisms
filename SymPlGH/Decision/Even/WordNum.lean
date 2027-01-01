module

public import SymPlGH.Decision.Even.PlaneMaps

/-!
# Row-major numbering of the assignments of a word

The assignments of a word of letters (an index below the dimension of each letter) are numbered in
row-major order, the first letter most significant (`wordNum`); there are `wordSize` of them. The
numbering is injective on valid lists, additive on concatenations, and a sum over the numbers below
the size is the sum over the assignments (`sum_range_wordNum`). This is the dictionary between the
index lists of the replay drawings and the flat coordinates of a reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset

variable (dim : ℕ → ℕ)

/-- The number of assignments of a word. -/
def wordSize (w : Word) : ℕ := (w.map fun a => dim a.1).prod

/-- The row-major number of an assignment. -/
def wordNum : Word → List ℕ → ℕ
  | _ :: w, i :: l => i * wordSize dim w + wordNum w l
  | _, _ => 0

variable {dim}

/-- The empty word has size one. -/
@[simp] theorem wordSize_nil : wordSize dim [] = 1 := rfl

/-- The size of `a :: w` is the dimension of `a` times the size of `w`. -/
@[simp] theorem wordSize_cons (a : Letter) (w : Word) : wordSize dim (a :: w) = dim a.1 * wordSize dim w := by
  simp [wordSize]

/-- The size of a concatenated word is the product of the sizes. -/
theorem wordSize_append (u v : Word) : wordSize dim (u ++ v) = wordSize dim u * wordSize dim v := by
  simp [wordSize, List.prod_append]

/-- The word number of a valid assignment is below the word size. -/
theorem wordNum_lt {w : Word} {l : List ℕ} (h : Valid dim w l) : wordNum dim w l < wordSize dim w := by
  induction h with
  | nil => simp [wordNum]
  | @cons a i w l hi _ ih =>
    simp only [wordNum, wordSize_cons]
    calc i * wordSize dim w + wordNum dim w l < i * wordSize dim w + wordSize dim w := by omega
      _ = (i + 1) * wordSize dim w := by ring
      _ ≤ dim a.1 * wordSize dim w := Nat.mul_le_mul_right _ hi

/-- The word number of a concatenated assignment is `wordNum u l₁ · size v + wordNum v l₂`. -/
theorem wordNum_append {u v : Word} {l₁ l₂ : List ℕ} (h : Valid dim u l₁) :
    wordNum dim (u ++ v) (l₁ ++ l₂) = wordNum dim u l₁ * wordSize dim v + wordNum dim v l₂ := by
  induction h with
  | nil => simp [wordNum]
  | @cons a i w l _ _ ih =>
    simp only [List.cons_append, wordNum, ih, wordSize_append]
    ring

/-- The word number is injective on valid assignments. -/
theorem wordNum_inj {w : Word} {l l' : List ℕ} (h : Valid dim w l) (h' : Valid dim w l')
    (e : wordNum dim w l = wordNum dim w l') : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | @cons a i w l hi hl ih =>
    cases h' with
    | @cons _ i' _ l'' hi' hl' =>
      simp only [wordNum] at e
      have b1 := wordNum_lt hl
      have b2 := wordNum_lt hl'
      have hq : i = i' := by
        have e1 : (i * wordSize dim w + wordNum dim w l) / wordSize dim w = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt b1, zero_add]
        have e2 : (i' * wordSize dim w + wordNum dim w l'') / wordSize dim w = i' := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt b2, zero_add]
        rw [← e1, ← e2, e]
      subst hq
      rw [ih hl' (by omega)]

/-- A sum over `range (d s)` is the double sum over `i < d` and `j < s` at `i s + j`. -/
theorem sum_range_mul' {M : Type} [AddCommMonoid M] (d s : ℕ) (F : ℕ → M) :
    ∑ x ∈ range (d * s), F x = ∑ i ∈ range d, ∑ j ∈ range s, F (i * s + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- **A sum over the numbers below the size is the sum over the assignments.** -/
theorem sum_range_wordNum {M : Type} [AddCommMonoid M] (w : Word) (F : ℕ → M) :
    ∑ x ∈ range (wordSize dim w), F x = sumOver dim w fun l => F (wordNum dim w l) := by
  induction w generalizing F with
  | nil => simp [sumOver, wordNum]
  | cons a w ih =>
    rw [wordSize_cons, sum_range_mul']
    simp only [sumOver, wordNum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (wordSize dim w), F (i * wordSize dim w + j))]
    exact Finset.sum_congr rfl fun i _ => ih _

end SymPlGH.Decision.Even
