module

public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# Naturality for the product and the unit does not make a code pass the block units unchanged

A passage of a code through an algebra `Y` that is natural for the product (each block `B_(a b)` satisfies
`B_(a b) m = m Σ_c B_(a c) ⊗ B_(c b)`) and for the unit (`B_(a b) 1 = δ_(a b) 1`) need not fix the units of the
summands of `Y`: on the commutative algebra `ℂ²` with its coordinate product, the code with two points can pass by
the eigenprojections of the swap of the two coordinates, `B_(a a) = (1 + S)/2`, `B_(a b) = (1 - S)/2` for `a ≠ b`.
This passage is a magic array (so unitary), natural for the product and the unit, its blocks commute, and its
block `B_(0 0)` sends the unit `e_0` of the first summand to `(e_0 + e_1)/2`.

* `swapBlock`, `swapPass`: the blocks and the passage.
* `swapPass_magic`, `swapPass_unitary`, `swapBlock_commute`.
* `swapBlock_mul`: naturality for the coordinate product `copyProduct`; `swapBlock_unit`: for the unit.
* `swapBlock_moves_unit`: the block `B_(0 0)` does not fix the first summand unit.

So the passage of a code over the summand units of the grade-zero algebra is literal only with an input beyond the
naturality for the product and unit, such as the transparency of grade zero (the passage of an object of grade zero
commutes with the realisable idempotents of the wires it crosses).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

/-- The blocks: the projection onto the even part of the swap on the diagonal, onto the odd part off it. -/
def swapBlock (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if a = b then 1 / 2 else (if i = j then 1 / 2 else -1 / 2)

/-- The passage of the code with two points through `ℂ²` by the eigenprojections of the swap. -/
def swapPass : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun ya xz => swapBlock ya.2 xz.1 ya.1 xz.2

theorem passageBlock_swapPass (a b : Fin 2) : passageBlock swapPass a b = swapBlock a b := rfl

/-- The coordinate product of `ℂ²`. -/
def copyProduct : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := fun i jk => if i = jk.1 ∧ i = jk.2 then 1 else 0

theorem swapBlock_mul_swapBlock (a b c d : Fin 2) :
    swapBlock a b * swapBlock c d = if (a = b ↔ c = d) then swapBlock a b else 0 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
    norm_num [swapBlock, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The passage is a magic array.** -/
theorem swapPass_magic : CheckerboardBlockProjections swapPass where
  hermitian a x := by
    rw [passageBlock_swapPass]
    ext i j
    fin_cases a <;> fin_cases x <;> fin_cases i <;> fin_cases j <;> simp [swapBlock]
  rowProduct a x z := by
    simp only [passageBlock_swapPass, swapBlock_mul_swapBlock]
    fin_cases a <;> fin_cases x <;> fin_cases z <;> simp
  columnProduct x a c := by
    simp only [passageBlock_swapPass, swapBlock_mul_swapBlock]
    fin_cases a <;> fin_cases x <;> fin_cases c <;> simp
  rowSum a := by
    ext i j
    simp only [passageBlock_swapPass, Fin.sum_univ_two, Matrix.add_apply]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [swapBlock] <;> norm_num
  columnSum x := by
    ext i j
    simp only [passageBlock_swapPass, Fin.sum_univ_two, Matrix.add_apply]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> simp [swapBlock] <;> norm_num

/-- **The passage is unitary.** -/
theorem swapPass_unitary : swapPassᴴ * swapPass = 1 ∧ swapPass * swapPassᴴ = 1 := swapPass_magic.unitary

/-- **The blocks commute.** -/
theorem swapBlock_commute (a b c d : Fin 2) : swapBlock a b * swapBlock c d = swapBlock c d * swapBlock a b := by
  rw [swapBlock_mul_swapBlock, swapBlock_mul_swapBlock]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
  all_goals ext i j; simp [swapBlock]

/-- **The passage is natural for the coordinate product**: `B_(a b) m = m Σ_c B_(a c) ⊗ B_(c b)`. -/
theorem swapBlock_mul (a b : Fin 2) :
    swapBlock a b * copyProduct = copyProduct * ∑ c, swapBlock a c ⊗ₖ swapBlock c b := by
  ext i ⟨j, k⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [swapBlock, copyProduct, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply] <;> norm_num

/-- **The passage is natural for the unit**: each block fixes or kills the unit of `ℂ²`. -/
theorem swapBlock_unit (a b : Fin 2) :
    swapBlock a b *ᵥ (fun _ => (1 : ℂ)) = if a = b then (fun _ => (1 : ℂ)) else (0 : Fin 2 → ℂ) := by
  funext i
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [swapBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- **The diagonal block moves the unit of the first summand.** -/
theorem swapBlock_moves_unit : swapBlock 0 0 *ᵥ (Pi.single 0 1 : Fin 2 → ℂ) ≠ Pi.single 0 1 := by
  intro h
  have h1 := congrFun h 1
  simp [swapBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

end SymPlGH.Paper.Section15
