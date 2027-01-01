module

public import SymPlGH.Paper.Section13CoordinatesMoves

/-!
# The exchange has the properties (S1)–(S3) (Theorem 13.16)

The exchange `σ₀` of two factors is the permutation matrix of the transposition of the two places.
It satisfies `IsSymmetry S σ₀` for every set `S` of labels (`isSymmetry_exchM`); a self-passage
that fixes the copying tensor satisfies it for the labels whose basis vectors are transparent
(`IsSelfPassage.isSymmetry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

section Perm

variable {n n' n'' : ℕ}

/-- The permutation matrix of a bijection of places. -/
def permOp (I : Type) [DecidableEq I] (e : Fin n ≃ Fin n') : Mat I n' n := Op.map e (Equiv.refl _) 1

theorem permOp_mul {j : ℕ} (e : Fin n ≃ Fin n') (M : Mat I n j) :
    permOp I e * M = Op.map e (Equiv.refl _) M := by
  have := Op.map_mul (I := I) e (Equiv.refl (Fin n)) (Equiv.refl (Fin j)) (1 : Mat I n n) M
  rw [Matrix.one_mul] at this
  exact this.symm

theorem permOp_trans (e : Fin n ≃ Fin n') (e' : Fin n' ≃ Fin n'') :
    permOp I e' * permOp I e = permOp I (e.trans e') := by
  rw [permOp_mul]; rfl

theorem map_one_eq_permOp {α : Type} [Fintype α] [DecidableEq α] (A : α ≃ Fin n') (B : α ≃ Fin n'') :
    Op.map A B (1 : Op I α α) = permOp I (B.symm.trans A) := by
  rw [permOp, ← Op.map_one (I := I) B, Op.map_map, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans, Equiv.trans_refl]

theorem juxt_permOp {m m' : ℕ} (e : Fin n ≃ Fin n') (e' : Fin m ≃ Fin m') :
    juxt (permOp I e) (permOp I e') =
      permOp I (finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv)) := by
  show juxt (Op.map e (Equiv.refl _) 1) (Op.map e' (Equiv.refl _) 1) = _
  simp only [juxt]
  rw [map_tens, Op.map_map, tens_one, map_one_eq_permOp]
  refine congrArg (permOp I) (Equiv.ext fun x => ?_)
  rcases finSumFinEquiv.surjective x with ⟨x | x, rfl⟩ <;> simp

theorem permOp_refl : permOp I (Equiv.refl (Fin n)) = 1 :=
  Op.map_one (I := I) (Equiv.refl (Fin n))

theorem permOp_conjTranspose (e : Fin n ≃ Fin n') : (permOp I e)ᴴ = permOp I e.symm := by
  rw [permOp, Op.map_conjTranspose, Matrix.conjTranspose_one, map_one_eq_permOp]
  simp

/-- The exchange is the permutation matrix of the transposition. -/
theorem exchM_eq : exchM I = permOp I (Equiv.swap (0 : Fin 2) 1) := by
  refine Matrix.ext fun y x => ?_
  simp only [exchM, permOp, Matrix.of_apply, Op.map_apply, Matrix.one_apply, funext_iff,
    Fin.forall_fin_two, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h : y 0 = x 1 ∧ y 1 = x 0
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]

end Perm

section Natural

theorem mul_permOp {n n' j : ℕ} (e : Fin n ≃ Fin n') (M : Mat I j n') :
    M * permOp I e = Op.map (Equiv.refl _) e.symm M := by
  set X := Op.map (Equiv.refl (Fin j)) e.symm M
  have hM : M = Op.map (Equiv.refl (Fin j)) e X := by
    simp only [X, Op.map_map, Equiv.symm_trans_self, Equiv.trans_refl]; rfl
  have := Op.map_mul (I := I) (Equiv.refl (Fin j)) e (Equiv.refl (Fin n)) X (1 : Mat I n n)
  rw [Matrix.mul_one] at this
  rw [hM]; exact this.symm

@[simp] theorem bm_castAdd (k l : ℕ) (i : Fin k) : bm k l (Fin.castAdd l i) = Fin.natAdd l i := by
  simp [bm]

@[simp] theorem bm_natAdd (k l : ℕ) (i : Fin l) : bm k l (Fin.natAdd k i) = Fin.castAdd k i := by
  simp [bm]

@[simp] theorem bm_symm_castAdd (k l : ℕ) (i : Fin l) : (bm k l).symm (Fin.castAdd k i) = Fin.natAdd k i := by
  rw [Equiv.symm_apply_eq, bm_natAdd]

@[simp] theorem bm_symm_natAdd (k l : ℕ) (i : Fin k) : (bm k l).symm (Fin.natAdd l i) = Fin.castAdd l i := by
  rw [Equiv.symm_apply_eq, bm_castAdd]

/-- The exchange of two groups of places is natural. -/
theorem permOp_bm_juxt {k k' j j' : ℕ} (M : Mat I k j) (N : Mat I k' j') :
    permOp I (bm k k') * juxt M N = juxt N M * permOp I (bm j j') := by
  rw [permOp_mul, mul_permOp]
  refine Matrix.ext fun y x => ?_
  simp only [Op.map_apply, juxt_apply, Function.comp_apply, bm_castAdd, bm_natAdd, bm_symm_castAdd,
    bm_symm_natAdd, Equiv.refl_apply, Function.comp_id]
  ring

end Natural

/-- **The exchange has the properties (S1)–(S3)**, for every set of labels. -/
theorem isSymmetry_exchM (S : Set I) : IsSymmetry S (exchM I) := by
  have e11 : exchM I = permOp I (bm 1 1) := by rw [exchM_eq]; congr 1; decide
  have e01 : permOp I (bm 0 1) = 1 := by
    rw [show bm 0 1 = Equiv.refl (Fin 1) by decide, permOp_refl]
  have j1 : juxt (exchM I) (1 : Mat I 1 1) = permOp I (finSumFinEquiv.symm.trans
      (((Equiv.swap (0 : Fin 2) 1).sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)) := by
    rw [exchM_eq, ← permOp_refl (n := 1), juxt_permOp]
  have j2 : juxt (1 : Mat I 1 1) (exchM I) = permOp I (finSumFinEquiv.symm.trans
      (((Equiv.refl (Fin 1)).sumCongr (Equiv.swap (0 : Fin 2) 1)).trans finSumFinEquiv)) := by
    rw [exchM_eq, ← permOp_refl (n := 1), juxt_permOp]
  have j21 : juxt (exchM I) (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) (exchM I) = permOp I (bm 2 1) := by
    rw [j1, j2, permOp_trans]; congr 1; ext x; fin_cases x <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exchM_eq, permOp_trans, show (Equiv.swap (0 : Fin 2) 1).trans (Equiv.swap 0 1) = Equiv.refl _
      by ext x; simp [Equiv.swap_apply_self], permOp_refl]
  · rw [exchM_eq, permOp_conjTranspose, Equiv.symm_swap]
  · rw [j1, j2, permOp_trans, permOp_trans, permOp_trans, permOp_trans]
    congr 1; ext x; fin_cases x <;> rfl
  · rw [e11, permOp_bm_juxt, e01, Matrix.mul_one]
  · rw [Matrix.mul_assoc, j21, e11, permOp_bm_juxt]
  · rw [exchM_eq, permOp_mul]
    refine Matrix.ext fun y x => ?_
    simp only [Op.map_apply, cpM, Matrix.of_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.refl_apply, Function.comp_id]
    exact if_congr and_comm rfl rfl
  · intro a _
    rw [e11, permOp_bm_juxt, e01, Matrix.mul_one]

end SymPlGH.Paper.Coordinates
