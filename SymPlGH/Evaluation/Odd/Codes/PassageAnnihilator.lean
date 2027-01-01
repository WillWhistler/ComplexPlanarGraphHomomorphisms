module

public import SymPlGH.Evaluation.Odd.Codes.FibrePassage
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily

/-!
# Subspaces kept by a passage: annihilators of natural bilinear maps (Section 15 and Lemma 15.17)

Section 15 (the structural maps of Section 15 lift naturally for the passages through the
letters), Lemma 15.17 (the code `Z`, the range of the twist-corrected centre projection),
Lemma 15.17 (the comparison code `J`, cut out of `C ⊗ C` by commuting structural projections).

A passage `ρ` of a carrier `H` through `W` moves a vector `x` of `H` to the operator-valued vector
`y ↦ Σ_x' x_x' ρ_(y x')` (`vecPass`). Let `D : H ⊗ H → H` be natural for `ρ` (its blocks intertwine the cable of `ρ`
with `ρ`) and `Π` a map natural for `ρ`. If `D(x ⊗ Π v) = 0` for all `v`, then every component of the image of `x`
has the same property (`ann_invariant`): contracting the block naturality of `D` with `x` and the columns of `Π`
gives `Σ_w Ω_w ρ_(wz) = 0` for every `z`, where `Ω_w` collects the components of the image of `x` paired by `D` with
the column `w` of `Π`, and the row resolution of the coisometry `ρ` (`passageBlock_rowRes`) isolates `Ω_w`. So the
annihilator of the range of `Π` under `D` is kept by `ρ`: this is how the centre of the vacuum, the commutant of the
block units and the graded commutant of the vacuum are kept by the passage of `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W H : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]

/-- **The image of a vector of the passing strand** under a passage, as an operator-valued vector. -/
def vecPass (ρ : Matrix (W × H) (H × W) ℂ) (x : H → ℂ) (y : H) : Matrix W W ℂ :=
  ∑ x', x x' • passageBlock ρ y x'

/-- Entries of the passage of a vector through `ρ`. -/
theorem vecPass_apply (ρ : Matrix (W × H) (H × W) ℂ) (x : H → ℂ) (y : H) (w w' : W) :
    vecPass ρ x y w w' = ∑ x', x x' * ρ (w, y) (x', w') := by
  simp [vecPass, Matrix.sum_apply, passageBlock]

/-- **The row resolution of a coisometric passage**: `Σ_x ρ_(yx) ρ_(y'x)ᴴ = [y = y'] 1`. -/
theorem passageBlock_rowRes (ρ : Matrix (W × H) (H × W) ℂ) (hco : ρ * ρᴴ = 1) (y y' : H) :
    ∑ x, passageBlock ρ y x * (passageBlock ρ y' x)ᴴ = if y = y' then 1 else 0 := by
  ext w w'
  have e := congrFun (congrFun hco (w, y)) (w', y')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, passageBlock, Matrix.conjTranspose_apply] at e ⊢
  rw [e]
  by_cases hy : y = y'
  · subst hy
    by_cases hw : w = w'
    · subst hw; simp
    · simp [hw]
  · simp [hy]

/-- A triple finite sum may be rotated. -/
theorem sum_comm3 {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- A quadruple finite sum may be regrouped by swapping the first two and the last two indices. -/
theorem sum_swap22 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The product of two linear combinations expands bilinearly. -/
theorem sum_smul_mul_sum {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → ℂ) (A : κ → Matrix W W ℂ) (b : μ → ℂ)
    (B : μ → Matrix W W ℂ) :
    (∑ i, a i • A i) * (∑ k, b k • B k) = ∑ i, ∑ k, (a i * b k) • (A i * B k) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, smul_mul_smul_comm]
  exact Finset.sum_comm

/-- **The annihilator of a natural map is kept by the passage** (Section 15): if `D` and `Π` are natural for the
passage `ρ` and `D(x ⊗ Π v) = 0` for every `v`, then every component of the image of `x` under `ρ` is annihilated
in the same way. -/
theorem ann_invariant (ρ : Matrix (W × H) (H × W) ℂ) (hco : ρ * ρᴴ = 1) (D : Matrix H (H × H) ℂ)
    (hD : MatrixPassNatural (successiveCablePassage ρ ρ) ρ D) (Pi : Matrix H H ℂ)
    (hPi : MatrixPassNatural ρ ρ Pi) (x : H → ℂ)
    (hx : ∀ h z, ∑ x1, ∑ x2, D h (x1, x2) * x x1 * Pi x2 z = 0) (h z : H) :
    ∑ y1, ∑ y2, (D h (y1, y2) * Pi y2 z) • vecPass ρ x y1 = 0 := by
  rw [matrixPassNatural_iff_block] at hD hPi
  set Ω : H → Matrix W W ℂ := fun w => ∑ y1, ∑ y2, (D h (y1, y2) * Pi y2 w) • vecPass ρ x y1 with hΩ
  -- the contracted block naturality of `D`
  have key : ∀ z', ∑ w, Ω w * passageBlock ρ w z' = 0 := by
    intro z'
    have e1 : ∑ w, Ω w * passageBlock ρ w z' =
        ∑ y1, ∑ y2, D h (y1, y2) • (vecPass ρ x y1 * ∑ w, Pi y2 w • passageBlock ρ w z') := by
      simp only [hΩ, Matrix.sum_mul, smul_mul_assoc, Matrix.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
      exact (sum_comm3 _).symm.trans (by rfl)
    have e3 : ∑ y1, ∑ y2, D h (y1, y2) • (vecPass ρ x y1 * ∑ x2, Pi x2 z' • passageBlock ρ y2 x2) =
        ∑ x1, ∑ x2, (x x1 * Pi x2 z') •
          ∑ w : H × H, D h w • passageBlock (successiveCablePassage ρ ρ) w (x1, x2) := by
      simp only [vecPass, sum_smul_mul_sum, passageBlock_successiveCablePassage, Fintype.sum_prod_type,
        Finset.smul_sum, smul_smul]
      rw [sum_swap22]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
        Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
      congr 1
      ring
    have e4 : ∑ x1, ∑ x2, (x x1 * Pi x2 z') •
          ∑ w : H × H, D h w • passageBlock (successiveCablePassage ρ ρ) w (x1, x2) =
        ∑ w, (∑ x1, ∑ x2, D w (x1, x2) * x x1 * Pi x2 z') • passageBlock ρ h w := by
      simp only [← hD h, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [sum_comm3]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      ring
    have e2 : ∀ y2, ∑ w, Pi y2 w • passageBlock ρ w z' = ∑ x2, Pi x2 z' • passageBlock ρ y2 x2 :=
      fun y2 => (hPi y2 z').symm
    rw [e1]
    simp only [e2]
    rw [e3, e4]
    simp [hx]
  -- the row resolution isolates `Ω z`
  have iso : ∑ z', (∑ w, Ω w * passageBlock ρ w z') * (passageBlock ρ z z')ᴴ = Ω z := by
    simp only [Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Matrix.mul_sum, passageBlock_rowRes ρ hco]
    simp
  have h0 : Ω z = 0 := by
    rw [← iso]
    simp [key]
  exact h0

/-- The components of the image of a vector lie in the range of `P`. -/
def ImageIn (ρ : Matrix (W × H) (H × W) ℂ) (P : Matrix H H ℂ) (x : H → ℂ) : Prop :=
  ∀ y, vecPass ρ x y = ∑ y', P y y' • vecPass ρ x y'

/-- **A natural idempotent keeps its range**: the image of a vector of the range of `P` has its components in the
range of `P`. -/
theorem imageIn_of_natural (ρ : Matrix (W × H) (H × W) ℂ) (P : Matrix H H ℂ) (hP : MatrixPassNatural ρ ρ P)
    (x : H → ℂ) (hx : P *ᵥ x = x) : ImageIn ρ P x := by
  rw [matrixPassNatural_iff_block] at hP
  intro y
  have hx' : ∀ u, x u = ∑ v, P u v * x v := fun u => by
    have := congrFun hx u
    rw [Matrix.mulVec, dotProduct] at this
    exact this.symm
  calc vecPass ρ x y = ∑ x', x x' • passageBlock ρ y x' := rfl
    _ = ∑ x', (∑ v, P x' v * x v) • passageBlock ρ y x' := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← hx' x']
    _ = ∑ v, x v • ∑ x', P x' v • passageBlock ρ y x' := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [mul_comm]
    _ = ∑ v, x v • ∑ y', P y y' • passageBlock ρ y' v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hP y v]
    _ = ∑ y', P y y' • vecPass ρ x y' := by
        simp only [vecPass, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun v _ => ?_
        rw [mul_comm]

end SymPlGH.Evaluation.Odd.Codes
