module

public import SymPlGH.Paper.Section15StepsLiftsPadGram

/-!
# Section 15.11: the passage through a juxtaposition of strings

The passage of the coarse label wires through the string `S S'` is the passage through `S` followed by
the passage through `S'` (`framePassage_append`). Hence the right action on `𝒩 ⊗ S S'`, read in the
coordinates of `S'`, is the right action on `𝒩 ⊗ S` of the element carried back through `S'`
(`adjRight_append_apply`), and the concatenation of strings commutes with the right action
(`strConcat_adjRight`): `ε_{S,S'} (1 ⊗ r_{S'}(η)) = r_{S S'}(η) ε_{S,S'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The passage through `S S'` is the passage through `S`, then through `S'`.** -/
theorem framePassage_append : ∀ (S S' : List Bool) (y : strType q (S ++ S')) (A C : G) (y' : strType q (S ++ S')),
    F.framePassage (K.strCarrier (S ++ S')) sort (y, A) (C, y') =
      ∑ H : G, F.framePassage (K.strCarrier S) sort ((strAppendEquiv S S' y).1, H) (C, (strAppendEquiv S S' y').1) *
        F.framePassage (K.strCarrier S') sort ((strAppendEquiv S S' y).2, A) (H, (strAppendEquiv S S' y').2)
  | [], S', y, A, C, y' => by
    have hu : ∀ H : G, F.framePassage (K.strCarrier []) sort ((strAppendEquiv [] S' y).1, H)
        (C, (strAppendEquiv [] S' y').1) = if H = C then 1 else 0 := by
      intro H
      change cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) H C _ _ = _
      rw [cableBlocks_unitC]
      split_ifs
      · rfl
      · rfl
    simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  | b :: S, S', y, A, C, y' => by
    obtain ⟨x, y₀⟩ := y
    obtain ⟨x', y₀'⟩ := y'
    have ih := framePassage_append S S' y₀
    change F.framePassage ((K.legCarrier b).tensor (K.strCarrier (S ++ S'))) sort ((x, y₀), A) (C, (x', y₀')) = _
    rw [framePassage_tensor_apply]
    simp only [ih]
    change _ = ∑ H : G, F.framePassage ((K.legCarrier b).tensor (K.strCarrier S)) sort
        ((x, (strAppendEquiv S S' y₀).1), H) (C, (x', (strAppendEquiv S S' y₀').1)) *
      F.framePassage (K.strCarrier S') sort ((strAppendEquiv S S' y₀).2, A) (H, (strAppendEquiv S S' y₀').2)
    simp only [framePassage_tensor_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The right action on `𝒩 ⊗ S S'`, in the coordinates of `S'`**: the right action on `𝒩 ⊗ S` of the
element carried back through `S'`. -/
theorem adjRight_append_apply (S S' : List Bool) (η : G → ℂ) (g : G) (y : strType q (S ++ S')) (g' : G)
    (y' : strType q (S ++ S')) :
    adjRight F sort (K.strCarrier (S ++ S')) η (g, y) (g', y') =
      adjRight F sort (K.strCarrier S) (backThrough K sort S' (strAppendEquiv S S' y).2 (strAppendEquiv S S' y').2 η)
        (g, (strAppendEquiv S S' y).1) (g', (strAppendEquiv S S' y').1) := by
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, backThrough]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [framePassage_append, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The concatenation commutes with the right action**: `ε_{S,S'} (1 ⊗ r_{S'}(η)) = r_{S S'}(η) ε_{S,S'}`. -/
theorem strConcat_adjRight (S S' : List Bool) (η : G → ℂ) :
    strConcat K sort S S' * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier S') η) =
    adjRight F sort (K.strCarrier (S ++ S')) η * strConcat K sort S S' := by
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  rw [strConcat_eq_submatrix]
  ext ⟨g, y⟩ ⟨⟨n, s⟩, ⟨n', t'⟩⟩
  set rS := adjRight F sort (K.strCarrier S) with hrS
  set y₁ := (strAppendEquiv S S' y).1
  set y₂ := (strAppendEquiv S S' y).2
  set β := backThrough K sort S' y₂ t' η with hβ
  set γ := F.frameProd sort (Pi.single n' 1) β with hγ
  have hT : ∀ n₂, adjRight F sort (K.strCarrier S') η (n₂, y₂) (n', t') = γ n₂ := by
    intro n₂
    simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hγ, hβ, backThrough,
      CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hsplit : ∀ (g' : G) (y'' : strType q (S ++ S')), strSplit sort S S' (g', y'') =
      ((g', (strAppendEquiv S S' y'').1), (strAppendEquiv S S' y'').2) := fun _ _ => rfl
  have lhs : ((concatSplit K sort S S').submatrix (strSplit sort S S') id *
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ adjRight F sort (K.strCarrier S') η))
      (g, y) ((n, s), (n', t')) = ∑ c, rS (Pi.single c 1) (g, y₁) (n, s) * γ c := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, s) : G × strType q S) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y₂ (fun t₂ _ ht => by
      simp [Matrix.kroneckerMap_apply, concatSplit_apply, Matrix.submatrix_apply, hsplit, y₂, Ne.symm ht]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.submatrix_apply, id_eq,
      concatSplit_apply, hsplit, if_true, mul_one]
    rw [if_pos rfl, mul_one, hT]
  have rhs : (adjRight F sort (K.strCarrier (S ++ S')) η * (concatSplit K sort S S').submatrix (strSplit sort S S') id)
      (g, y) ((n, s), (n', t')) = (rS β * rS (Pi.single n' 1)) (g, y₁) (n, s) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [← (strAppendEquiv S S').symm.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, id_eq, concatSplit_apply, hsplit, adjRight_append_apply,
      Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_eq_single t' (fun t₂ _ ht => by simp [ht]) (by simp)]
    rw [if_pos rfl, mul_one]
  rw [lhs, rhs, ← hr.mul, ← hγ]
  conv_rhs => rw [hr.expand γ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Paper.Section15Steps
