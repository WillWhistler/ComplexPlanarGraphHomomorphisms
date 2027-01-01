module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# The trace law of a product and a unit through the opening by the slots and the compression (Section 15)

Lemma 15.17 (the contractions are ordinary positive traces), and the proof of Lemma 15.17
(the realization at the last pair of slots opened by the slots before them, compressed to the regular range).

For matrices `M` on `A × Z ← A × Y` and `G` on `A × Z ← A × W₀`, the **trace law** along `t ↦ (ψ t, φ x t)` at `w₀`
(`TraceLawAt`) is `Σ_t M(i ψ t; j φ x t) = conj G(j x; i w₀)`: a partial sum of the blocks of `M` is the adjoint of
the column of `G` at `x`. It is carried

* by the compression `(ιᴴ ⊗ 1) · (ι ⊗ 1)` with any matrix `ι` (`TraceLawAt.compress`);
* from a matrix of the slots after the first to its opening by the first slot (`TraceLawAt.first_opened`), hence from
  the matrices of the last two slots to their openings by the slots before them (`TraceLawAt.pairOpened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {Z Y W₀ T : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype W₀] [DecidableEq W₀]
  [Fintype T]

/-- **The trace law along `t ↦ (ψ t, φ x t)` at `w₀`**: `Σ_t M(i ψ t; j φ x t) = conj G(j x; i w₀)`. -/
def TraceLawAt {A : Type} (M : Matrix (A × Z) (A × Y) ℂ) (G : Matrix (A × Z) (A × W₀) ℂ) (w₀ : W₀) (ψ : T → Z)
    (φ : Z → T → Y) : Prop :=
  ∀ x i j, ∑ t, M (i, ψ t) (j, φ x t) = star (G (j, x) (i, w₀))

/-- **The trace law is carried by the compression.** -/
theorem TraceLawAt.compress {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Matrix (A × Z) (A × Y) ℂ} {G : Matrix (A × Z) (A × W₀) ℂ} {w₀ : W₀} {ψ : T → Z} {φ : Z → T → Y}
    (h : TraceLawAt M G w₀ ψ φ) (ι : Matrix A B ℂ) :
    TraceLawAt (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ) * M * (ι ⊗ₖ (1 : Matrix Y Y ℂ)))
      (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ) * G * (ι ⊗ₖ (1 : Matrix W₀ W₀ ℂ))) w₀ ψ φ := by
  have e : ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Matrix (A × Z) (A × V) ℂ) (b : B) (z : Z) (b' : B) (v : V),
      (ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ) * N * (ι ⊗ₖ (1 : Matrix V V ℂ))) (b, z) (b', v) =
        ∑ a, ∑ a', star (ι a b) * N (a, z) (a', v) * ι a' b' := by
    intro V _ _ N b z b' v
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  intro x b b'
  simp only [e, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, h x a a']
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The trace law is carried from a matrix of the other slots to its opening by the first slot.** -/
theorem TraceLawAt.first_opened {n : ℕ} {sort : Fin (n + 1) → σ} {M : Matrix (F.Tup sort × Z) (F.Tup sort × Y) ℂ}
    {G : Matrix (F.Tup sort × Z) (F.Tup sort × W₀) ℂ} {f : Matrix (F.Tup (slotTail sort) × Z)
      (F.Tup (slotTail sort) × Y) ℂ} {g : Matrix (F.Tup (slotTail sort) × Z) (F.Tup (slotTail sort) × W₀) ℂ}
    {w₀ : W₀} {ψ : T → Z} {φ : Z → T → Y} (hM : FirstOpened sort M f) (hG : FirstOpened sort G g)
    (h : TraceLawAt f g w₀ ψ φ) : TraceLawAt M G w₀ ψ φ := by
  intro x i j
  induction i using Fin.consCases with
  | cons a ρ =>
  induction j using Fin.consCases with
  | cons a' ρ' =>
  rw [Finset.sum_congr rfl fun t _ => hM a ρ (ψ t) a' ρ' (φ x t), hG a' ρ' x a ρ w₀]
  by_cases hij : a = a'
  · subst hij
    simp only [ite_true]
    exact h x ρ ρ'
  · simp only [hij, Ne.symm hij, ite_false, Finset.sum_const_zero, star_zero]

/-- **The trace law is carried from the matrices of the last two slots to their openings by the slots before them.** -/
theorem TraceLawAt.pairOpened : ∀ {n : ℕ} {sort : Fin (n + 2) → σ} {M : Matrix (F.Tup sort × Z) (F.Tup sort × Y) ℂ}
    {G : Matrix (F.Tup sort × Z) (F.Tup sort × W₀) ℂ} {f : Matrix (F.Tup (lastTwo sort) × Z)
      (F.Tup (lastTwo sort) × Y) ℂ} {g : Matrix (F.Tup (lastTwo sort) × Z) (F.Tup (lastTwo sort) × W₀) ℂ}
    {w₀ : W₀} {ψ : T → Z} {φ : Z → T → Y}, PairOpened sort M f → PairOpened sort G g →
      TraceLawAt f g w₀ ψ φ → TraceLawAt M G w₀ ψ φ
  | 0, _, M, G, f, g, _, _, _, hM, hG, h => by
    change M = f at hM
    change G = g at hG
    subst hM hG
    exact h
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, hM, hM'⟩, ⟨_, hG, hG'⟩, h =>
    TraceLawAt.first_opened hM hG (TraceLawAt.pairOpened hM' hG' h)

end SymPlGH.Evaluation.Odd.Fine
