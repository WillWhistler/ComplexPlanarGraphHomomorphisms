module

public import SymPlGH.Evaluation.Ordinary.GradeShiftCable
public import SymPlGH.Evaluation.Ordinary.ClassCodePasses

/-!
# Words of total grade zero pass a state literally

Lemmas 17.7 and 17.16, at the level of matrices. On the code alphabet with the cabled
four-cycle, let `t` be a state of a word `Z` whose passage by the strand has its blocks in the code,
with the shifted states `τ_k` of `GradeShiftCable`. A family `E a` of matrices on a
word `W`, indexed by the grades, shifts `t` when the crossing of `W` past `Z` sends
`E a ⊗ τ_k` to `τ_(a + k) ⊗ E a` (`Shifts`). The atoms shift on a letter, the family
`[a = 0]` on the empty word, and shifting families are closed under the convolution product on a
tensor word (`Shifts.conv`, the induction on the word) and under keeping one grade
(`Shifts.single`). So the total-grade projectors of every word shift (`shifts_gradeM`), and so do
the tensor powers of the zero-total projection of the pair. The grade-zero member of a shifting
family passes `t` literally (`Shifts.passes`, in matrix form `Shifts.passes_mat`):

    c_(W, Z) (E 0 ⊗ t) = t ⊗ E 0.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  (C : CodeAtoms (Fin n)) [AddCommGroup C.A]

/-- **The total-grade projectors of a word** in coordinates: the atoms on a letter, `[a = 0]` on
the empty word, and the convolution `Σ_b E_A(b) ⊗ E_B(a - b)` on a tensor word. -/
def gradeM : (W : Word Unit) → C.A → Matrix (cI D PK W) (cI D PK W) ℂ
  | .empty, a => if a = 0 then 1 else 0
  | .letter (), a => C.P a
  | .tensor A B, a => ∑ b, gradeM A b ⊗ₖ gradeM B (a - b)

/-- The convolution of two grade families on a tensor word. -/
def gradeConv {A B : Word Unit} (E₁ : C.A → Matrix (cI D PK A) (cI D PK A) ℂ)
    (E₂ : C.A → Matrix (cI D PK B) (cI D PK B) ℂ) (a : C.A) :
    Matrix (cI D PK (.tensor A B)) (cI D PK (.tensor A B)) ℂ :=
  ∑ b, E₁ b ⊗ₖ E₂ (a - b)

/-- The shifted states of a state of `Z` passed by the strand. -/
abbrev wordShift (Z : Word Unit) (t : cI D PK Z → ℂ) (k : C.A) (z : cI D PK Z) : ℂ :=
  shiftState C (wordCable D PK Z) t k z

/-- A permutation of five finite sums. -/
theorem sum_perm5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (F : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, F a b c d e := by
  calc _ = ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, F a b c d e := by
          refine Finset.sum_congr rfl fun a _ => ?_
          calc _ = ∑ b, ∑ d, ∑ c, ∑ e, F a b c d e :=
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, ∑ e, F a b c d e := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
          calc _ = ∑ b, ∑ e, ∑ c, F a b c d e := Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = _ := Finset.sum_comm

/-- **A grade family shifts a state**: `c_(W, Z) (E a ⊗ τ_k) = τ_(a + k) ⊗ E a`. -/
def Shifts (Z : Word Unit) (t : cI D PK Z → ℂ) (W : Word Unit)
    (E : C.A → Matrix (cI D PK W) (cI D PK W) ℂ) : Prop :=
  ∀ (a k : C.A) (z : cI D PK Z) (w' w : cI D PK W),
    ∑ v, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) W Z (z, w') (v, x) * E a v w *
        wordShift D PK C Z t k x =
      wordShift D PK C Z t (a + k) z * E a w' w

variable {D PK C}

/-- The empty word shifts every state by its grade, which is that of the empty word. -/
theorem shifts_empty (Z : Word Unit) (t : cI D PK Z → ℂ) :
    Shifts D PK C Z t .empty (gradeM D PK C .empty) := by
  intro a k z w' w
  by_cases ha : a = 0
  · subst ha
    simp [gradeM, crossing_empty_apply, Finset.sum_ite_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single z]
    · rw [crossing_empty_apply]; simp
    · intro x _ hx; rw [crossing_empty_apply]; simp [Ne.symm hx]
    · simp
  · simp [gradeM, ha]

/-- **5.1 on a letter.** -/
theorem shifts_letter (Z : Word Unit) (t : cI D PK Z → ℂ)
    (copy : CopyCable (wordCable D PK Z)) (fusion : FusionRange C) (diag : ∀ a x, C.P a x x ≠ 0)
    (hW : ∀ z, cableBlock (wordCable D PK Z) t z ∈ C.code) :
    Shifts D PK C Z t (.letter ()) (gradeM D PK C (.letter ())) := by
  intro a k z w' w
  exact cable_shift C (wordCable D PK Z) copy fusion diag hW a k z w' w

/-- **The induction on the word**: the convolution of two shifting families shifts. -/
theorem Shifts.conv {Z : Word Unit} {t : cI D PK Z → ℂ} {A B : Word Unit}
    {E₁ : C.A → Matrix (cI D PK A) (cI D PK A) ℂ}
    {E₂ : C.A → Matrix (cI D PK B) (cI D PK B) ℂ}
    (h₁ : Shifts D PK C Z t A E₁) (h₂ : Shifts D PK C Z t B E₂) :
    Shifts D PK C Z t (.tensor A B) (gradeConv D PK C E₁ E₂) := by
  rintro a k z ⟨w₁', w₂'⟩ ⟨w₁, w₂⟩
  set τ := wordShift D PK C Z t
  have expand : ∀ v x, crossing (codeAlphabet D PK) (codeCross D PK) (.tensor A B) Z
      (z, (w₁', w₂')) (v, x) * gradeConv D PK C E₁ E₂ a v (w₁, w₂) * τ k x =
      ∑ b, ∑ y'', (crossing (codeAlphabet D PK) (codeCross D PK) A Z (z, w₁') (v.1, y'') *
        E₁ b v.1 w₁) * (crossing (codeAlphabet D PK) (codeCross D PK) B Z (y'', w₂') (v.2, x) *
          E₂ (a - b) v.2 w₂ * τ k x) := by
    rintro ⟨v₁, v₂⟩ x
    rw [crossing_tensor_left_apply]
    simp only [gradeConv, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc ∑ v, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) (.tensor A B) Z
        (z, (w₁', w₂')) (v, x) * gradeConv D PK C E₁ E₂ a v (w₁, w₂) * τ k x
      = ∑ b, ∑ v₁, ∑ y'', (crossing (codeAlphabet D PK) (codeCross D PK) A Z (z, w₁') (v₁, y'') *
          E₁ b v₁ w₁) * ∑ v₂, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) B Z
            (y'', w₂') (v₂, x) * E₂ (a - b) v₂ w₂ * τ k x := by
        simp only [expand, Fintype.sum_prod_type, Finset.mul_sum]
        exact sum_perm5 _
    _ = ∑ b, ∑ v₁, ∑ y'', (crossing (codeAlphabet D PK) (codeCross D PK) A Z (z, w₁') (v₁, y'') *
          E₁ b v₁ w₁) * (τ (a - b + k) y'' * E₂ (a - b) w₂' w₂) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v₁ _ =>
          Finset.sum_congr rfl fun y'' _ => ?_
        rw [h₂]
    _ = ∑ b, (∑ v₁, ∑ y'', crossing (codeAlphabet D PK) (codeCross D PK) A Z (z, w₁') (v₁, y'') *
          E₁ b v₁ w₁ * τ (a - b + k) y'') * E₂ (a - b) w₂' w₂ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, τ (a + k) z * E₁ b w₁' w₁ * E₂ (a - b) w₂' w₂ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h₁, show b + (a - b + k) = a + k by abel]
    _ = τ (a + k) z * gradeConv D PK C E₁ E₂ a (w₁', w₂') (w₁, w₂) := by
        simp only [gradeConv, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- Keeping one grade of a shifting family. -/
theorem Shifts.single {Z : Word Unit} {t : cI D PK Z → ℂ} {W : Word Unit}
    {E : C.A → Matrix (cI D PK W) (cI D PK W) ℂ} (h : Shifts D PK C Z t W E) (a₀ : C.A) :
    Shifts D PK C Z t W (fun a => if a = a₀ then E a₀ else 0) := by
  intro a k z w' w
  by_cases ha : a = a₀
  · subst ha; simp only [ite_true]; exact h a k z w' w
  · simp [ha]

/-- **The total-grade projectors of every word shift the state.** -/
theorem shifts_gradeM (Z : Word Unit) (t : cI D PK Z → ℂ)
    (copy : CopyCable (wordCable D PK Z)) (fusion : FusionRange C) (diag : ∀ a x, C.P a x x ≠ 0)
    (hW : ∀ z, cableBlock (wordCable D PK Z) t z ∈ C.code) :
    ∀ W : Word Unit, Shifts D PK C Z t W (gradeM D PK C W)
  | .empty => shifts_empty Z t
  | .letter () => shifts_letter Z t copy fusion diag hW
  | .tensor A B =>
      (shifts_gradeM Z t copy fusion diag hW A).conv (shifts_gradeM Z t copy fusion diag hW B)

/-- **A grade-zero member passes the state literally**: `c_(W, Z) (E 0 ⊗ t) = t ⊗ E 0`. -/
theorem Shifts.passes {Z : Word Unit} {t : cI D PK Z → ℂ} {W : Word Unit}
    {E : C.A → Matrix (cI D PK W) (cI D PK W) ℂ} (h : Shifts D PK C Z t W E)
    (vac : C.vac = 0) (laws : CableLaws (wordCable D PK Z))
    (hW : ∀ z, cableBlock (wordCable D PK Z) t z ∈ C.code) (z : cI D PK Z)
    (w' w : cI D PK W) :
    ∑ v, ∑ x, crossing (codeAlphabet D PK) (codeCross D PK) W Z (z, w') (v, x) * E 0 v w * t x =
      t z * E 0 w' w := by
  have ht : ∀ x, wordShift D PK C Z t 0 x = t x := fun x => by
    rw [← vac]; exact shiftState_vac C (wordCable D PK Z) laws hW x
  have := h 0 0 z w' w
  simp only [ht, add_zero] at this
  exact this

end SymPlGH.Evaluation.Ordinary
