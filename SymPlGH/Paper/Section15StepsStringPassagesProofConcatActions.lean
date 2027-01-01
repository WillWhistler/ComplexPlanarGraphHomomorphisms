module

public import SymPlGH.Paper.Section15StepsStringPassagesProofConcat
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsTraces

/-!
# Section 15.11, Lemma 15.38 (7g): the concatenation of a wire and any second wire, and the actions

For a wire `X` with a carrier `P` and any wire `Y`, the concatenation `ε` of `𝒩 ⊗ X` and `𝒩 ⊗ Y`
(`concatGen`) is the right action of the second list on the first factor beside `Y`
(`concatGen_eq_submatrix`). Hence it balances the two actions, commutes with the left action, vanishes off
the product over `𝒩`, and carries the right action of a central element on the first factor to the action
at the junction (`concatGen_balance`, `concatGen_adjLeft`, `concatGen_mul_balance`, `concatGen_junction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section ConcatGen

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X)

/-- The regrouping `𝒩 ⊗ (X ⊗ Y) = (𝒩 ⊗ X) ⊗ Y`. -/
def genSplit : (F.Tup sort × (X × Y)) ≃ (F.Tup sort × X) × Y := (Equiv.prodAssoc _ _ _).symm

/-- **The action at the junction after `X`** of `𝒩 ⊗ X ⊗ Y`: the right action of `η` on `𝒩 ⊗ X`, beside `Y`. -/
def junctionGen (η : F.Tup sort → ℂ) : Matrix (F.Tup sort × (X × Y)) (F.Tup sort × (X × Y)) ℂ :=
  (adjRight F sort Pc η ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (genSplit sort) (genSplit sort)

theorem adjLeft_genSplit (η : F.Tup sort → ℂ) :
    adjLeft (Y := X × Y) F sort η =
      (adjLeft (Y := X) F sort η ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (genSplit sort) (genSplit sort) := by
  ext ⟨z, t, u⟩ ⟨z', t', u'⟩
  simp only [adjLeft, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, genSplit,
    Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : t = t' <;> by_cases h2 : u = u' <;> simp [h1, h2]

/-- The concatenation in the coordinates `(𝒩 ⊗ X) ⊗ Y`: the right action of the second list on the
first factor, beside the second factor. -/
def concatSplitGen :
    Matrix ((F.Tup sort × X) × Y) ((F.Tup sort × X) × (F.Tup sort × Y)) ℂ :=
  Matrix.of fun p r => adjRight F sort Pc (Pi.single r.2.1 1) p.1 r.1 * if p.2 = r.2.2 then 1 else 0

/-- **The concatenation is the right action of the second list on the first factor.** -/
theorem concatGen_eq_submatrix :
    concatGen sort Pc (Y := Y) = (concatSplitGen sort Pc (Y := Y)).submatrix (genSplit sort (X := X) (Y := Y)) id := by
  ext ⟨g, t, u⟩ ⟨⟨a, s⟩, ⟨b, s'⟩⟩
  simp only [concatGen, concatSplitGen, genSplit, adjRight, rightActM, Matrix.of_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id_eq, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : u = s' <;> simp [h]

variable {sort Pc}

theorem concatSplitGen_apply (p : (F.Tup sort × X) × Y)
    (r : (F.Tup sort × X) × (F.Tup sort × Y)) :
    concatSplitGen sort Pc (Y := Y) p r =
      adjRight F sort Pc (Pi.single r.2.1 1) p.1 r.1 * if p.2 = r.2.2 then 1 else 0 := rfl

/-- `Φ (A ⊗ 1)`: a map of the first factor, then the concatenation. -/
theorem concatSplitGen_mul_left (A : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) :
    concatSplitGen sort Pc (Y := Y) * (A ⊗ₖ (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) =
      Matrix.of fun p r => (adjRight F sort Pc (Pi.single r.2.1 1) * A :
        Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  by_cases h : s0 = s' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplitGen_apply, Matrix.one_apply, h, Finset.sum_mul]

/-- `(A ⊗ 1) Φ`: the concatenation, then a map of `𝒩 ⊗ X` beside `Y`. -/
theorem mul_concatSplitGen_left (A : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) :
    (A ⊗ₖ (1 : Matrix (Y) (Y) ℂ)) * concatSplitGen sort Pc (Y := Y) =
      Matrix.of fun p r => (A * adjRight F sort Pc (Pi.single r.2.1 1) :
        Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  by_cases h : s0 = s' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplitGen_apply, Matrix.one_apply, h, Finset.sum_mul]

/-- `Φ (1 ⊗ l(η))`: the left action on the second factor, then the concatenation. -/
theorem concatSplitGen_mul_adjLeft (η : F.Tup sort → ℂ) :
    concatSplitGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
      adjLeft (Y := Y) F sort η) =
      Matrix.of fun p r => adjRight F sort Pc (F.frameProd sort η (Pi.single r.2.1 1)) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  have hexp := (isRightActionOf_adjRight (Y := X) (sort := sort) Pc).expand
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  rw [Matrix.of_apply, hexp (F.frameProd sort η (Pi.single b 1))]
  obtain ⟨a, s⟩ := q1
  by_cases h : s0 = s'
  · subst h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, concatSplitGen_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, adjLeft, listLeft, leftMulM,
      Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, concatSplitGen_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, Matrix.of_apply, ite_false, mul_zero, mul_ite, mul_one, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq', h]

theorem concatGen_submatrix_mul {A : Type} [Fintype A] [DecidableEq A] 
    (W : Matrix ((F.Tup sort × X) × (F.Tup sort × Y)) A ℂ) :
    concatGen sort Pc (Y := Y) * W = (concatSplitGen sort Pc (Y := Y) * W).submatrix (genSplit sort (X := X) (Y := Y)) id := by
  rw [concatGen_eq_submatrix, Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]

theorem submatrix_mul_concatGen 
    (W : Matrix ((F.Tup sort × X) × Y) ((F.Tup sort × X) × Y) ℂ) :
    W.submatrix (genSplit sort (X := X) (Y := Y)) (genSplit sort (X := X) (Y := Y)) * concatGen sort Pc (Y := Y) =
      (W * concatSplitGen sort Pc (Y := Y)).submatrix (genSplit sort (X := X) (Y := Y)) id := by
  rw [concatGen_eq_submatrix, Matrix.submatrix_mul _ _ _ _ id (genSplit sort (X := X) (Y := Y)).bijective]

/-- **The concatenation balances the two actions**: `ε (r(η) ⊗ 1) = ε (1 ⊗ l(η))`. -/
theorem concatGen_balance (η : F.Tup sort → ℂ) :
    concatGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
      adjLeft (Y := Y) F sort η) =
    concatGen sort Pc (Y := Y) * (adjRight F sort Pc η ⊗ₖ
      (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) := by
  rw [concatGen_submatrix_mul, concatGen_submatrix_mul, concatSplitGen_mul_adjLeft, concatSplitGen_mul_left]
  congr 1
  ext p r
  simp only [Matrix.of_apply]
  rw [(isRightActionOf_adjRight (Y := X) (sort := sort) Pc).mul]

/-- **The concatenation commutes with the left action.** -/
theorem concatGen_adjLeft (η : F.Tup sort → ℂ) :
    concatGen sort Pc (Y := Y) * (adjLeft (Y := X) F sort η ⊗ₖ
      (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) =
    adjLeft (Y := (X × Y)) F sort η * concatGen sort Pc (Y := Y) := by
  rw [concatGen_submatrix_mul, adjLeft_genSplit, submatrix_mul_concatGen, concatSplitGen_mul_left,
    mul_concatSplitGen_left]
  congr 1
  ext p r
  simp only [Matrix.of_apply]
  rw [adjLeft_adjRight_comm]

/-- **The action at the junction after `S` of a central element is its right action on `𝒩 ⊗ S`**,
through the concatenation: `r_{|S|}(y) ε = ε (r(y) ⊗ 1)`. -/
theorem concatGen_junction (y : F.Tup sort → ℂ)
    (hy : ∀ η, F.frameProd sort y η = F.frameProd sort η y) :
    junctionGen sort Pc (Y := Y) y * concatGen sort Pc (Y := Y) =
    concatGen sort Pc (Y := Y) * (adjRight F sort Pc y ⊗ₖ
      (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) := by
  have hr := isRightActionOf_adjRight (Y := X) (sort := sort) Pc
  have e : ∀ b : F.Tup sort, adjRight F sort Pc y * adjRight F sort Pc (Pi.single b 1) =
      adjRight F sort Pc (Pi.single b 1) * adjRight F sort Pc y := by
    intro b
    rw [← hr.mul, ← hr.mul, hy]
  rw [junctionGen, submatrix_mul_concatGen, concatGen_submatrix_mul, concatSplitGen_mul_left,
    mul_concatSplitGen_left]
  simp only [e]

/-- **The concatenation vanishes off the product over `𝒩`**: `ε B = ε`. -/
theorem concatGen_mul_balance :
    concatGen sort Pc (Y := Y) * balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) =
      concatGen sort Pc (Y := Y) := by
  have hl := isLeftActionOf_adjLeft (Y := Y) (F := F) (sort := sort)
  have key : ∀ a b : F.Tup sort, concatGen sort Pc (Y := Y) * (adjRight F sort Pc (Pi.single a 1) ⊗ₖ
      adjLeft (Y := Y) F sort (Pi.single b 1)) =
      concatGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
        adjLeft (Y := Y) F sort (fun z => F.frameMul sort z (a, b))) := by
    intro a b
    rw [show adjRight F sort Pc (Pi.single a 1) ⊗ₖ adjLeft (Y := Y) F sort (Pi.single b 1) =
        (adjRight F sort Pc (Pi.single a 1) ⊗ₖ
          (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) *
        ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
          adjLeft (Y := Y) F sort (Pi.single b 1)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, ← concatGen_balance, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← adjLeft_mul, frameProd_single]
  have hu : ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
      (fun z => F.frameMul sort z p) = F.frameUnit sort := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [coUnit_prod]; rfl
  calc concatGen sort Pc (Y := Y) * balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort)
      = ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
          (concatGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
            adjLeft (Y := Y) F sort (fun z => F.frameMul sort z p))) := by
        simp only [balanceWith, Matrix.mul_sum, Matrix.mul_smul, key]
    _ = concatGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
          adjLeft (Y := Y) F sort (∑ p : F.Tup sort × F.Tup sort,
            coUnit (F.frameMul sort) (F.frameUnit sort) p • (fun z => F.frameMul sort z p))) := by
        rw [IsLeftActionOf.sum_smul hl, sum_smul_kronecker_right, Matrix.mul_sum]
        simp only [Matrix.mul_smul]
    _ = concatGen sort Pc (Y := Y) := by rw [hu, adjLeft_unit, Matrix.one_kronecker_one, Matrix.mul_one]

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- An element of the list algebra carried back through `Y` between the coordinates `y`, `y'`. -/
def backGen (Qc : F.Carrier Y) (y y' : Y) (η : F.Tup sort → ℂ) : F.Tup sort → ℂ :=
  fun H => ∑ c, star (F.framePassage Qc sort (y', c) (H, y)) * η c

/-- **The right action on `𝒩 ⊗ X ⊗ Y`, in the coordinates of `Y`**: the right action on `𝒩 ⊗ X` of the element
carried back through `Y`. -/
theorem adjRight_tensorGen_apply (Qc : F.Carrier Y) (η : F.Tup sort → ℂ) (g : F.Tup sort) (x : X) (y : Y)
    (g' : F.Tup sort) (x' : X) (y' : Y) :
    adjRight F sort (Pc.tensor Qc) η (g, (x, y)) (g', (x', y')) =
      adjRight F sort Pc (backGen (sort := sort) Qc y y' η) (g, x) (g', x') := by
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, backGen]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [framePassage_tensor_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The concatenation commutes with the right action**: `ε (1 ⊗ r_Y(η)) = r_{X Y}(η) ε`. -/
theorem concatGen_adjRight (Qc : F.Carrier Y) (η : F.Tup sort → ℂ) :
    concatGen sort Pc (Y := Y) * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ adjRight F sort Qc η) =
      adjRight F sort (Pc.tensor Qc) η * concatGen sort Pc (Y := Y) := by
  have hr := isRightActionOf_adjRight (Y := X) (sort := sort) Pc
  rw [concatGen_eq_submatrix]
  ext ⟨g, x, y⟩ ⟨⟨n, s⟩, ⟨n', t'⟩⟩
  set rS := adjRight F sort Pc with hrS
  set β := backGen (sort := sort) Qc y t' η with hβ
  set γ := F.frameProd sort (Pi.single n' 1) β with hγ
  have hT : ∀ n₂, adjRight F sort Qc η (n₂, y) (n', t') = γ n₂ := by
    intro n₂
    simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hγ, hβ, backGen,
      CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have lhs : ((concatSplitGen sort Pc (Y := Y)).submatrix (genSplit sort) id *
      ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ adjRight F sort Qc η))
      (g, (x, y)) ((n, s), (n', t')) = ∑ c, rS (Pi.single c 1) (g, x) (n, s) * γ c := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, s) : F.Tup sort × X) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y (fun t₂ _ ht => by
      simp [Matrix.kroneckerMap_apply, concatSplitGen_apply, Matrix.submatrix_apply, genSplit, Ne.symm ht])
      (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.submatrix_apply, id_eq,
      concatSplitGen_apply, genSplit, Equiv.prodAssoc_symm_apply, if_true, mul_one]
    rw [hT]
  have rhs : (adjRight F sort (Pc.tensor Qc) η * (concatSplitGen sort Pc (Y := Y)).submatrix (genSplit sort) id)
      (g, (x, y)) ((n, s), (n', t')) = (rS β * rS (Pi.single n' 1)) (g, x) (n, s) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, id_eq, concatSplitGen_apply, genSplit, Equiv.prodAssoc_symm_apply,
      adjRight_tensorGen_apply]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_eq_single t' (fun t₂ _ ht => by simp [ht]) (by simp)]
    rw [if_pos rfl, mul_one]
  rw [lhs, rhs, ← hr.mul, ← hγ]
  conv_rhs => rw [hr.expand γ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end ConcatGen

end SymPlGH.Paper.Section15Steps
