module

public import SymPlGH.Paper.Section15StepsListFrobenius
public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# Section 15.11: the adjoint of a left multiplication of the list algebra

The list algebra `𝒩 = (F.Tup sort, F.frameMul sort, F.frameUnit sort)` is special dagger Frobenius
(`list_specialDaggerFrobenius`); so the adjoint of the left multiplication by an element is the left
multiplication by another element, its star (`listLeft_star`). With one number the algebra is that
of the functions on the labels, and with none it is the scalars.

* `leftMulM_eq_frobeniusLeftAction`: the left multiplication of an algebra is its left action.
* `listLeft_star`: `(L_η)^* = L_{η'}` for some `η'`, at every number of numbers.
* `listRight_star`: `(R_η)^* = R_{η'}` for some `η'` (from the Frobenius law, `frameMul_star_eq`).
* `adjLeft_star`, `adjRight_star`: the same for the two actions of `𝒩` on a wire with lists adjoined.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder
open SymPlGH.Evaluation.Odd.Opened (cableBlocks)

/-- The left multiplication of an algebra is its left action on itself. -/
theorem leftMulM_eq_frobeniusLeftAction {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (w : X → ℂ) : leftMulM m w = frobeniusLeftAction m (Matrix.of fun x (_ : Unit) => w x) := by
  ext k' k
  rw [frobeniusLeftAction, Matrix.mul_apply, Fintype.sum_prod_type, leftMulM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [insertLeftUnit]
  · intro b _ hb; simp [insertLeftUnit, Matrix.one_apply, hb]
  · simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The adjoint of a left multiplication is a left multiplication**, with at least two numbers. -/
theorem listLeft_star_two {n : ℕ} (sort : Fin (n + 2) → σ) (η : F.Tup sort → ℂ) :
    ∃ η', (listLeft F sort η)ᴴ = listLeft F sort η' := by
  have laws := list_specialDaggerFrobenius F sort
  have h := FrameChain.leftAction_pointAdjoint laws (Matrix.of fun x (_ : Unit) => η x)
  refine ⟨fun x => (((frobeniusLeftAction (F.frameMul sort) (Matrix.of fun x (_ : Unit) => η x))ᴴ *
    listUnitCol F sort) x ()), ?_⟩
  have e1 : listLeft F sort η = frobeniusLeftAction (F.frameMul sort) (Matrix.of fun x (_ : Unit) => η x) :=
    leftMulM_eq_frobeniusLeftAction _ _
  rw [e1, listLeft, leftMulM_eq_frobeniusLeftAction]
  conv_lhs => rw [← h]
  congr 1

/-- With one number the product is the copying product: `m(z; x, y) = [x = z][y = z]`. -/
theorem frameMul_one (sort : Fin 1 → σ) (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = (if x = z then 1 else 0) * (if y = z then 1 else 0) := by
  have hx : (x = z) ↔ x 0 = z 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hy : (y = z) ↔ z 0 = y 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact h.symm⟩
  rw [CodeFamily.frameMul_succ]
  simp only [CodeFamily.headCross, cableBlocks, List.ofFn_zero, List.prod_nil, CodeFamily.frameMul_zero,
    mul_one, Matrix.one_apply]
  have hu : ∀ g : (F.Tup (fun i : Fin 0 => sort i.succ)) → ℂ, ∑ t, g t = g (fun i => i.elim0) := by
    intro g
    rw [Fintype.sum_eq_single (fun i => i.elim0)]
    intro t ht; exact absurd (funext fun i => i.elim0) ht
  rw [hu]
  simp only [propext hx, propext hy]
  split_ifs <;> simp

/-- **The adjoint of a left multiplication of the list algebra is a left multiplication.** -/
theorem listLeft_star {N : ℕ} (sort : Fin N → σ) (η : F.Tup sort → ℂ) :
    ∃ η', (listLeft F sort η)ᴴ = listLeft F sort η' := by
  match N, sort with
  | 0, sort =>
    refine ⟨fun x => star (η x), ?_⟩
    have uniq : ∀ c c' : F.Tup sort, c = c' := fun c c' => funext fun i => i.elim0
    ext k' k
    simp only [listLeft, leftMulM, Matrix.conjTranspose_apply, Matrix.of_apply, CodeFamily.frameMul_zero,
      one_mul, star_sum]
  | 1, sort =>
    refine ⟨fun x => star (η x), ?_⟩
    ext k' k
    simp only [listLeft, leftMulM, Matrix.conjTranspose_apply, Matrix.of_apply, frameMul_one, star_sum,
      star_mul', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star,
      star_one, star_zero]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  | n + 2, sort => exact listLeft_star_two F sort η

/-- **The Frobenius law read on a product**: `conj m(k'; k, s) = ∑_t m(k; k', t) ∑_y conj m(y; t, s)`. -/
theorem frameMul_star_eq {n : ℕ} (sort : Fin (n + 2) → σ) (k k' s : F.Tup sort) :
    star (F.frameMul sort k' (k, s)) =
      ∑ t, F.frameMul sort k (k', t) * ∑ y, star (F.frameMul sort y (t, s)) := by
  have h := fun y => list_frobenius_apply F sort k s k' y
  calc star (F.frameMul sort k' (k, s))
      = ∑ c, star (F.frameMul sort c (k, s)) * ∑ y, F.frameMul sort c (k', y) := by
        simp only [CodeFamily.frame_mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    _ = ∑ y, ∑ c, star (F.frameMul sort c (k, s)) * F.frameMul sort c (k', y) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ y, ∑ t, F.frameMul sort k (k', t) * star (F.frameMul sort y (t, s)) := by
        simp only [h]
    _ = _ := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- **The adjoint of a right multiplication is a right multiplication**, with at least two numbers. -/
theorem listRight_star_two {n : ℕ} (sort : Fin (n + 2) → σ) (η : F.Tup sort → ℂ) :
    ∃ η', (listRight F sort η)ᴴ = listRight F sort η' := by
  refine ⟨fun t => ∑ s, (∑ y, star (F.frameMul sort y (t, s))) * star (η s), ?_⟩
  ext k k'
  simp only [listRight, rightMulM, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul',
    frameMul_star_eq F sort k k']
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of a right multiplication of the list algebra is a right multiplication.** -/
theorem listRight_star {N : ℕ} (sort : Fin N → σ) (η : F.Tup sort → ℂ) :
    ∃ η', (listRight F sort η)ᴴ = listRight F sort η' := by
  match N, sort with
  | 0, sort =>
    refine ⟨fun x => star (η x), ?_⟩
    have uniq : ∀ c c' : F.Tup sort, c = c' := fun c c' => funext fun i => i.elim0
    ext k' k
    simp only [listRight, rightMulM, Matrix.conjTranspose_apply, Matrix.of_apply, CodeFamily.frameMul_zero,
      one_mul, star_sum]
  | 1, sort =>
    refine ⟨fun x => star (η x), ?_⟩
    ext k' k
    simp only [listRight, rightMulM, Matrix.conjTranspose_apply, Matrix.of_apply, frameMul_one, star_sum,
      star_mul', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, apply_ite star, star_one, star_zero]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  | n + 2, sort => exact listRight_star_two F sort η

/-- **The adjoint of the left action on a wire with lists adjoined is a left action.** -/
theorem adjLeft_star {N : ℕ} (sort : Fin N → σ) {Y : Type} [Fintype Y] [DecidableEq Y] (η : F.Tup sort → ℂ) :
    ∃ η', (listLeft F sort η)ᴴ = listLeft F sort η' ∧ (adjLeft (Y := Y) F sort η)ᴴ = adjLeft F sort η' := by
  obtain ⟨η', h⟩ := listLeft_star F sort η
  exact ⟨η', h, by rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]⟩

/-- **The adjoint of the right action on a wire with lists adjoined is a right action.** -/
theorem adjRight_star {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : F.Carrier Y) (η : F.Tup sort → ℂ) : ∃ η', (adjRight F sort P η)ᴴ = adjRight F sort P η' := by
  obtain ⟨η', h⟩ := listRight_star F sort η
  refine ⟨η', ?_⟩
  rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
