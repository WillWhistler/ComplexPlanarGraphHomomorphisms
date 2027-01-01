module

public import SymPlGH.Evaluation.Ordinary.CodeChargeCalc
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The exchange of a charged state past a word

Lemma 17.8 (`c(Pi ⊗ I_V) = (I_V ⊗ Pi) c`, and the state exchange `S_w` is natural for the cabled
passage). Let `t` be a state of a word `Y` with code
charge `σ` and `T` a linear map on matrices extending the charge (`T P_bᵀ = P_{σ b}ᵀ`). The code pair
passes `t` and `t*` with `T` on the whole code (`statePasses_code`, `costate_passes_code`). The
passage of the code pair over a word `V` has blocks `passBlock V v v₀`, which keep the code. If `T`
commutes with them on the code (4.4 for `V`), then for every map `Q` of `V` passed by the code the
exchange `y ⊗ x ↦ ⟨t, y⟩ Q x ⊗ t` of `t` past `V` is passed by the code (`codePasses_exchange`).
Commutation with the blocks of the strand gives it for the pair (`passBlock_pair_comm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

variable (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)

/-- **The block of the passage of the code pair over a word** at the coordinates `v` (out) and `v₀`
(in), acting on matrices. -/
def passBlock (V : Word Unit) (v v₀ : cI D (codePK C) V) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ k : Fin n × Fin n, cpair D (codePK C) V (v, (i, j)) (k, v₀) * Z k.1 k.2

/-- The blocks of the passage over a tensor product are the composites, the first word first. -/
theorem passBlock_tensor (V W : Word Unit) (v v₀ : cI D (codePK C) V) (w w₀ : cI D (codePK C) W)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    passBlock (.tensor V W) (v, w) (v₀, w₀) Z = passBlock W w w₀ (passBlock V v v₀ Z) := by
  ext i j
  show ∑ k : Fin n × Fin n, cpair D (codePK C) (.tensor V W) ((v, w), (i, j)) (k, (v₀, w₀)) * Z k.1 k.2 =
    ∑ x'' : Fin n × Fin n, cpair D (codePK C) W (w, (i, j)) (x'', w₀) *
      ∑ k : Fin n × Fin n, cpair D (codePK C) V (v, x'') (k, v₀) * Z k.1 k.2
  calc ∑ k : Fin n × Fin n, cpair D (codePK C) (.tensor V W) ((v, w), (i, j)) (k, (v₀, w₀)) * Z k.1 k.2
      = ∑ k : Fin n × Fin n, ∑ x'' : Fin n × Fin n,
          cpair D (codePK C) W (w, (i, j)) (x'', w₀) * (cpair D (codePK C) V (v, x'') (k, v₀) * Z k.1 k.2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [cpair_tensor, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x'' _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x'' _ => (Finset.mul_sum _ _ _).symm

/-- Reversing a triple sum. -/
alias sum_three_rev := SymPlGH.Evaluation.Odd.Fine.sum_three_rev

/-- The crossing of the code pair over a right-nested word of two words. -/
theorem cpair_right_nested (A B : Word Unit) (a a' : cI D (codePK C) A) (b b' : cI D (codePK C) B) (u u' : Unit)
    (x' k : Fin n × Fin n) :
    cpair D (codePK C) (.tensor A (.tensor B .empty)) ((a, (b, u)), x') (k, (a', (b', u'))) =
      ∑ x'' : Fin n × Fin n, cpair D (codePK C) A (a, x'') (k, a') * cpair D (codePK C) B (b, x') (x'', b') := by
  rw [cpair_tensor]
  refine Finset.sum_congr rfl fun x'' _ => ?_
  rw [cpair_tensor]
  congr 1
  rw [Finset.sum_eq_single x']
  · rw [cpair_empty]; simp
  · intro m _ hm
    rw [cpair_empty]; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Ordinary
