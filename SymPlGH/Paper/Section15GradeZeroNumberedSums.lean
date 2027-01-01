module

public import SymPlGH.Paper.Section15GradeZeroCutTable

/-!
# Lemma 15.30 at a component: the sum of the products of the numbered parts of total grade zero

Let `u(γ, x)` be a magic unitary of numbers and labels (`MagicUnitary`) on which the table `ϑ` fuses the
numbers. For a word of letters, each a dual flag and a family `B(x)` of matrices of a wire `Y` indexed by the
labels, the numbered part of the letter at the number `h` is `Σ_x u(h,x) ⊗ B(x)`.

* `numLetter`, `gradeSumM`: the numbered part of a letter, and the sum over the numbers of a word of the
  products of the numbered parts, the later letters on the left and a dual letter counting with the
  negative of its number, applied to a function of the remaining number.
* `labelExp`: the contraction of the tables `ϑ` letter by letter, with the products of the `B(x)` of the
  letters, the later letters on the left.
* `gradeSumM_acc`: **the numbered sum of total grade zero is the contraction of the tables**:
  `gradeSumM w (acc ρ ⊗ M) 0 = 1 ⊗ labelExp w ρ M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped BigOperators Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  {r Y : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y]

/-- **The numbered part of a letter** at the number `h`: `Σ_x u(h,x) ⊗ B(x)`. -/
def numLetter (u : ι → κ → Matrix r r ℂ) (B : κ → Matrix Y Y ℂ) (h : ι) : Matrix (r × Y) (r × Y) ℂ :=
  ∑ x, u h x ⊗ₖ B x

/-- **The sum over the numbers of a word of the products of its numbered parts**, the later letters on
the left, a dual letter counting with the negative of its number, applied to a function of the
remaining number. -/
def gradeSumM (u : ι → κ → Matrix r r ℂ) :
    List (Bool × (κ → Matrix Y Y ℂ)) → (ι → Matrix (r × Y) (r × Y) ℂ) → ι → Matrix (r × Y) (r × Y) ℂ
  | [], f => f
  | l :: w, f => gradeSumM u w (fun g => ∑ h, numLetter u l.2 h * f (if l.1 then g + h else g - h))

/-- **The contraction of the tables letter by letter**, with the product of the label matrices of the
letters, the later letters on the left. -/
def labelExp (ϑ : κ → κ → κ → ℂ) (z₀ : κ) :
    List (Bool × (κ → Matrix Y Y ℂ)) → (κ → ℂ) → Matrix Y Y ℂ → Matrix Y Y ℂ
  | [], ρ, M => ρ z₀ • M
  | l :: w, ρ, M => ∑ x, labelExp ϑ z₀ w (MagicUnitary.runOne ϑ z₀ (l.1, x) ρ) (l.2 x * M)

theorem sum_kronecker_left' {α A B C D : Type} (s : Finset α) (M : α → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem sum_kronecker_right' {α A B C D : Type} (s : Finset α) (M : Matrix A B ℂ) (N : α → Matrix C D ℂ) :
    M ⊗ₖ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖ N i := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem gradeSumM_sum (u : ι → κ → Matrix r r ℂ) {α : Type} (s : Finset α) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (F : α → ι → Matrix (r × Y) (r × Y) ℂ) (g : ι),
      gradeSumM u w (fun g' => ∑ a ∈ s, F a g') g = ∑ a ∈ s, gradeSumM u w (F a) g
  | [], _, _ => rfl
  | l :: w, F, g => by
    show gradeSumM u w _ g = ∑ a ∈ s, gradeSumM u w _ g
    have e : (fun g' => ∑ h, numLetter u l.2 h * ∑ a ∈ s, F a (if l.1 then g' + h else g' - h)) =
        fun g' => ∑ a ∈ s, ∑ h, numLetter u l.2 h * F a (if l.1 then g' + h else g' - h) := by
      funext g'
      simp only [Matrix.mul_sum]
      exact Finset.sum_comm
    rw [e]
    exact gradeSumM_sum u s w _ g

namespace MagicUnitary

variable {u : ι → κ → Matrix r r ℂ} (hu : MagicUnitary u) (ϑ : κ → κ → κ → ℂ)
include hu

/-- **The numbered sum of total grade zero is the contraction of the tables.** -/
theorem gradeSumM_acc (hF : ∀ (α β : ι) (e : κ), ∑ a, ∑ b, ϑ a b e • (u α a * u β b) = u (α + β) e)
    {z₀ : κ} (hz : u 0 z₀ = 1) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (ρ : κ → ℂ) (M : Matrix Y Y ℂ),
      gradeSumM u w (fun g => acc u ρ g ⊗ₖ M) 0 = (1 : Matrix r r ℂ) ⊗ₖ labelExp ϑ z₀ w ρ M
  | [], ρ, M => by
    show acc u ρ 0 ⊗ₖ M = _
    unfold acc labelExp
    simp only [hu.zero_row hz, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
  | l :: w, ρ, M => by
    show gradeSumM u w _ 0 = _
    have e : (fun g => ∑ h, numLetter u l.2 h * (acc u ρ (if l.1 then g + h else g - h) ⊗ₖ M)) =
        fun g => ∑ x, acc u (runOne ϑ z₀ (l.1, x) ρ) g ⊗ₖ (l.2 x * M) := by
      funext g
      unfold numLetter
      simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_kronecker_left']
      congr 1
      unfold runOne
      cases hl : l.1
      · simp only [Bool.false_eq_true, ite_false]
        exact hu.run_step ϑ hF x ρ g
      · simp only [ite_true]
        exact hu.step_dual ϑ hF hz x ρ g
    rw [e, gradeSumM_sum u Finset.univ w _ 0]
    unfold labelExp
    rw [sum_kronecker_right']
    exact Finset.sum_congr rfl fun x _ => gradeSumM_acc hF hz w _ _

end MagicUnitary

end SymPlGH.Paper.Section15Steps
