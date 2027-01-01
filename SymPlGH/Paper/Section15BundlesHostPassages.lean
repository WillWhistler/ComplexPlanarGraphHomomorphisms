module

public import SymPlGH.Paper.Section15BundlesHostStrings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapTransport
public import SymPlGH.Paper.Section15StepsLiftsCross
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLiftRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead

/-!
# Section 15.11: the tensor rule of the maps of strings, and the passages of the host of the cell (Lemma 15.43)

* `ltensor_adjRight_expand`, `concat_tensor_unitIns`, `concat_tensor_eq`: **the product over `𝒩` of two maps of
  strings**, `ε' (A ⊗ B) ε^*`, for `A` commuting with the right actions and `B` with the left actions, is the left
  tensor rule of `B` through the passage of `𝒩` past the target of `A`, after the right tensor rule of `A`
  (the form of the reading of a tensor product at the cell, `cellLastReadY_tensorHom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Concat

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The column of a map out of `𝒩 ⊗ T` at the unit of `𝒩`. -/
def unitColOf {T T' : List Bool} (B : Matrix (G × strType q T') (G × strType q T) ℂ) :
    Matrix (G × strType q T') (strType q T) ℂ :=
  Matrix.of fun p y => ∑ ξ, B p (ξ, y) * (shoreFamily M).frameUnit sort ξ

/-- The right action of a point of the list on strings, entrywise. -/
theorem adjRight_single_apply {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y) (c : G)
    (p p' : G × Y) :
    adjRight (shoreFamily M) sort Pc (Pi.single c 1) p p' =
      ∑ s, (shoreFamily M).frameMul sort p.1 (p'.1, s) * ((shoreFamily M).framePassage Pc sort)ᴴ (s, p.2) (p'.2, c) := by
  simp only [adjRight, rightActM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The right multiplication by a point of the list, entrywise. -/
theorem listRight_point_apply (c a b : G) :
    listRight (shoreFamily M) sort (Pi.single c 1) a b = (shoreFamily M).frameMul sort a (b, c) := by
  simp only [listRight, rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The right unit law of the list, entrywise. -/
theorem frameMul_unit_right (k a : G) :
    ∑ s, (shoreFamily M).frameMul sort k (a, s) * (shoreFamily M).frameUnit sort s = if k = a then 1 else 0 := by
  have e := congrFun (congrFun (listRight_unit (shoreFamily M) sort) k) a
  simpa [listRight, rightMulM, Matrix.one_apply] using e

/-- **A map commuting with the left actions is determined by its column at the unit**:
`B (ξ ⊗ y) = ξ · B (1 ⊗ y)`. -/
theorem left_expand {T T' : List Bool} (B : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hB : ∀ g, B * adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single g 1) =
      adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1) * B) (p : G × strType q T') (ξ : G)
    (y : strType q T) :
    B p (ξ, y) = ∑ c, (shoreFamily M).frameMul sort p.1 (ξ, c) * unitColOf M sort B (c, p.2) y := by
  have h : ∀ ξ₂, (B * adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single ξ 1)) p (ξ₂, y) =
      ∑ k, B p (k, y) * (shoreFamily M).frameMul sort k (ξ, ξ₂) := by
    intro ξ₂
    simp only [Matrix.mul_apply, adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h' : ∀ ξ₂, (adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single ξ 1) * B) p (ξ₂, y) =
      ∑ k, (shoreFamily M).frameMul sort p.1 (ξ, k) * B (k, p.2) (ξ₂, y) := by
    intro ξ₂
    simp only [Matrix.mul_apply, adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hs : ∑ ξ₂, (B * adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single ξ 1)) p (ξ₂, y) *
      (shoreFamily M).frameUnit sort ξ₂ = B p (ξ, y) := by
    simp only [h, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, frameMul_unit_right, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [← hs, hB]
  simp only [h', unitColOf, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **A map commuting with the left actions is the sum of the right multiplications by the points of `𝒩` beside
its column at the unit.** -/
theorem left_sum_expand {T T' : List Bool} (B : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hB : ∀ g, B * adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single g 1) =
      adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g 1) * B) :
    B = ∑ c, listRight (shoreFamily M) sort (Pi.single c 1) ⊗ₖ
      (Matrix.of fun y' y => unitColOf M sort B (c, y') y) := by
  ext ⟨ξ₃, y'⟩ ⟨ξ'', y⟩
  rw [left_expand M sort B hB]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, listRight_point_apply, Matrix.of_apply]

/-- The insertion of the unit of `𝒩` at the second string, in the split coordinates. -/
def unitInsSplit (T₁ T₂ : List Bool) :
    Matrix ((G × strType q T₁) × (G × strType q T₂)) ((G × strType q T₁) × strType q T₂) ℂ :=
  Matrix.of fun r p => if r.1 = p.1 ∧ r.2.2 = p.2 then (shoreFamily M).frameUnit sort r.2.1 else 0

/-- **The concatenation after the insertion of the unit is the identity**, in the split coordinates. -/
theorem concatSplit_unitIns (T₁ T₂ : List Bool) :
    concatSplit (shoreKindCharts M) sort T₁ T₂ * unitInsSplit M sort T₁ T₂ = 1 := by
  ext ⟨⟨ξ, y₁⟩, y₂⟩ ⟨⟨ξ', y₁'⟩, y₂'⟩
  have hu := congrFun (congrFun (adjRight_unit sort ((shoreKindCharts M).strCarrier T₁)) (ξ, y₁)) (ξ', y₁')
  simp only [adjRight, rightActM, Matrix.of_apply] at hu
  simp only [Matrix.mul_apply, concatSplit, unitInsSplit, Matrix.of_apply, Fintype.sum_prod_type, adjRight,
    rightActM, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply, ← hu]
  by_cases h : y₂ = y₂'
  · simp only [h, ite_true]
    have e : (1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) (ξ, y₁) (ξ', y₁') =
        if ξ = ξ' then if y₁ = y₁' then 1 else 0 else 0 := by
      simp [Matrix.one_apply, Prod.mk.injEq, ite_and]
    rw [← e, ← hu]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp [h]


/-- The column of a map at the unit, as a matrix of the strings. -/
abbrev unitColAt {T T' : List Bool} (B : Matrix (G × strType q T') (G × strType q T) ℂ) (c : G) :
    Matrix (strType q T') (strType q T) ℂ :=
  Matrix.of fun y' y => unitColOf M sort B (c, y') y

/-- **The product over `𝒩` of two maps after the insertion of the unit, in the split coordinates**: the right actions
of the points of `𝒩` after the first map, beside the columns of the second at the unit. -/
theorem concatSplit_tensor_unitIns {T₁ T₁' T₂ T₂' : List Bool} (A : Matrix (G × strType q T₁') (G × strType q T₁) ℂ)
    (B : Matrix (G × strType q T₂') (G × strType q T₂) ℂ) :
    concatSplit (shoreKindCharts M) sort T₁' T₂' * (A ⊗ₖ B) * unitInsSplit M sort T₁ T₂ =
      ∑ c, (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁') (Pi.single c 1) * A) ⊗ₖ
        unitColAt M sort B c := by
  ext ⟨⟨ξ₄, y₄⟩, y₂'⟩ ⟨⟨ξ, y₁⟩, y₂⟩
  simp only [Matrix.mul_apply, concatSplit, unitInsSplit, unitColAt, unitColOf, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.sum_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x₁; arg 2; ext x₂; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext c; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext c; arg 2; ext x₂; rw [Finset.sum_comm]

/-- **The tensor rules of the reading at the cell, for maps commuting with the actions**: the left tensor rule of `B`
through the passage of `𝒩` past `T₁'` after the right tensor rule of `A` is the sum of the right actions of the
points of `𝒩` after `A` beside the columns of `B` at the unit. -/
theorem ltensor_rtensor_eq {T₁ T₁' T₂ T₂' : List Bool} (A : Matrix (G × strType q T₁') (G × strType q T₁) ℂ)
    (B : Matrix (G × strType q T₂') (G × strType q T₂) ℂ)
    (hB : ∀ g, B * adjLeft (Y := strType q T₂) (shoreFamily M) sort (Pi.single g 1) =
      adjLeft (Y := strType q T₂') (shoreFamily M) sort (Pi.single g 1) * B) :
    ltensorMat ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₁') sort) B *
        rtensorMat A (strType q T₂) =
      (∑ c, (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁') (Pi.single c 1) * A) ⊗ₖ
        unitColAt M sort B c).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨ξ₄, y₄, y₂'⟩ ⟨ξ, y₁, y₂⟩
  simp only [adjRight_eq_conj, ltensorMat, rtensorMat, passInMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, listRight_point_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sum_apply, unitColAt, left_expand M sort B hB]
  simp only [star_mul', apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
    mul_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; arg 2; ext d; rw [Finset.sum_comm]
  repeat (refine Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-- **The product over `𝒩` of two maps of strings is read by the tensor rules** (Lemma 13.17 at the place): for `A`
commuting with the right actions and `B` with the left actions, `ε' (A ⊗ B) ε^*` is the left tensor rule of `B`
through the passage of `𝒩` past `T₁'` after the right tensor rule of `A`, on the coordinates of the concatenations. -/
theorem concat_tensor_eq {T₁ T₁' T₂ T₂' : List Bool} (A : Matrix (G × strType q T₁') (G × strType q T₁) ℂ)
    (B : Matrix (G × strType q T₂') (G × strType q T₂) ℂ)
    (hA : ∀ g, A * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single g 1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁') (Pi.single g 1) * A)
    (hB : ∀ g, B * adjLeft (Y := strType q T₂) (shoreFamily M) sort (Pi.single g 1) =
      adjLeft (Y := strType q T₂') (shoreFamily M) sort (Pi.single g 1) * B) :
    strConcat (shoreKindCharts M) sort T₁' T₂' * (A ⊗ₖ B) * (strConcat (shoreKindCharts M) sort T₁ T₂)ᴴ =
      (ltensorMat ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₁') sort) B *
        rtensorMat A (strType q T₂)).submatrix (Prod.map id (strAppendEquiv T₁' T₂'))
        (Prod.map id (strAppendEquiv T₁ T₂)) := by
  set J := strConcat (shoreKindCharts M) sort T₁ T₂ with hJ
  set J' := strConcat (shoreKindCharts M) sort T₁' T₂' with hJ'
  have hB' : (A ⊗ₖ B) * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁))
      (adjLeft (Y := strType q T₂) (shoreFamily M) sort) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁'))
        (adjLeft (Y := strType q T₂') (shoreFamily M) sort) * (A ⊗ₖ B) := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, hA, hB]
  have hX : J' * (A ⊗ₖ B) * Jᴴ * J = J' * (A ⊗ₖ B) := by
    rw [Matrix.mul_assoc _ Jᴴ, hJ, strConcat_adjoint_mul_succ, Matrix.mul_assoc, hB', ← Matrix.mul_assoc, hJ',
      strConcat_mul_balance']
  have hι : J * (unitInsSplit M sort T₁ T₂).submatrix id (strSplit sort T₁ T₂) = 1 := by
    rw [hJ, strConcat_eq_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, concatSplit_unitIns,
      Matrix.submatrix_one_equiv]
  calc J' * (A ⊗ₖ B) * Jᴴ = J' * (A ⊗ₖ B) * Jᴴ * (J * (unitInsSplit M sort T₁ T₂).submatrix id
        (strSplit sort T₁ T₂)) := by rw [hι, Matrix.mul_one]
    _ = J' * (A ⊗ₖ B) * (unitInsSplit M sort T₁ T₂).submatrix id (strSplit sort T₁ T₂) := by
        rw [← Matrix.mul_assoc, hX]
    _ = (concatSplit (shoreKindCharts M) sort T₁' T₂' * (A ⊗ₖ B) * unitInsSplit M sort T₁ T₂).submatrix
        (strSplit sort T₁' T₂') (strSplit sort T₁ T₂) := by
        rw [hJ', strConcat_eq_submatrix]
        rw [show ∀ {X Z : Type} [Fintype X] [Fintype Z] (Xm : Matrix X ((G × strType q T₁') × (G × strType q T₂')) ℂ)
            (Zm : Matrix ((G × strType q T₁') × (G × strType q T₂')) Z ℂ) (r : _ → X),
            Xm.submatrix r id * Zm = (Xm * Zm).submatrix r id from fun Xm Zm r => by
              rw [Matrix.submatrix_mul Xm Zm r id id Function.bijective_id, Matrix.submatrix_id_id]]
        rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    _ = _ := by
        rw [concatSplit_tensor_unitIns, ltensor_rtensor_eq M sort A B hB, Matrix.submatrix_submatrix]
        rfl

/-- The right actions of the points of `𝒩` weighted by the unit are the identity. -/
theorem sum_adjRight_single_unit {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (p p' : G × Y) :
    ∑ c, adjRight (shoreFamily M) sort Pc (Pi.single c 1) p p' * (shoreFamily M).frameUnit sort c =
      (1 : Matrix (G × Y) (G × Y) ℂ) p p' := by
  rw [← adjRight_unit sort Pc]
  simp only [adjRight, rightActM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- **The product over `𝒩` of a map with an insertion** is the map beside the inserted vector. -/
theorem concatMaps_insertVec {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ) (v : strType q T₂ → ℂ)
    (a : G × strType q (T₁ ++ T₂)) (η : G) :
    concatMaps g₁ (insertVec (shoreFamily M) sort v) a η =
      g₁ (a.1, (strAppendEquiv T₁ T₂ a.2).1) η * v (strAppendEquiv T₁ T₂ a.2).2 := by
  have hJ := strConcat_eq_submatrix (shoreKindCharts M) sort T₁ T₂
  have e : ∀ b c, strConcat (shoreKindCharts M) sort T₁ T₂ a (b, c) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single c.1 1)
        (a.1, (strAppendEquiv T₁ T₂ a.2).1) b * if (strAppendEquiv T₁ T₂ a.2).2 = c.2 then 1 else 0 := by
    intro b c
    rw [hJ]
    rfl
  simp only [concatMaps, Matrix.of_apply, e, insertVec, Matrix.mulVec, dotProduct, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_prod_type, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  have key : ∀ x x₁, ∑ x₂, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single x₂ 1)
        (a.1, (strAppendEquiv T₁ T₂ a.2).1) (x, x₁) * g₁ (x, x₁) η *
        (v (strAppendEquiv T₁ T₂ a.2).2 * (shoreFamily M).frameUnit sort x₂) =
      (∑ x₂, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single x₂ 1)
        (a.1, (strAppendEquiv T₁ T₂ a.2).1) (x, x₁) * (shoreFamily M).frameUnit sort x₂) *
        (g₁ (x, x₁) η * v (strAppendEquiv T₁ T₂ a.2).2) := by
    intro x x₁
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [key, sum_adjRight_single_unit, Matrix.one_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]

/-- **The product over `𝒩` of a nonzero map with a nonzero insertion is nonzero.** -/
theorem concatMaps_insertVec_ne_zero {T₁ T₂ : List Bool} {g₁ : Matrix (G × strType q T₁) G ℂ}
    {v : strType q T₂ → ℂ} (hg : g₁ ≠ 0) (hv : v ≠ 0) :
    concatMaps g₁ (insertVec (shoreFamily M) sort v) ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
  apply hg
  ext ⟨ξ, y⟩ η
  have e := congrFun (congrFun h0 (ξ, (strAppendEquiv T₁ T₂).symm (y, t))) η
  rw [concatMaps_insertVec] at e
  simp only [Equiv.apply_symm_apply, Matrix.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_right ht

end Concat

/-! ### The tensor rules on new coordinates -/

section Reindex

variable {X Z Z' Y Y' W W' V V' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z'] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W'] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

theorem passInMat_reindex (c : Matrix (Z × X) (X × Z) ℂ) (e : Z' ≃ Z) (e₂ : Y' ≃ Y) :
    passInMat (c.submatrix (e.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr e)) Y' =
      (passInMat c Y).submatrix (e.prodCongr ((Equiv.refl X).prodCongr e₂)) ((Equiv.refl X).prodCongr (e.prodCongr e₂)) := by
  ext ⟨z, x, y⟩ ⟨x', z', y'⟩
  simp [passInMat, Matrix.one_apply, e₂.injective.eq_iff]

theorem one_kron_reindex (B : Matrix (X × W') (X × W) ℂ) (e : Z' ≃ Z) (e₂' : V' ≃ W') (e₂ : V ≃ W) :
    (1 : Matrix Z' Z' ℂ) ⊗ₖ B.submatrix ((Equiv.refl X).prodCongr e₂') ((Equiv.refl X).prodCongr e₂) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ B).submatrix (e.prodCongr ((Equiv.refl X).prodCongr e₂'))
        (e.prodCongr ((Equiv.refl X).prodCongr e₂)) := by
  ext ⟨z, x, y⟩ ⟨z', x', y'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-- **The left tensor rule on new coordinates** of the passed word and of the two sides of the map. -/
theorem ltensorMat_reindex (c : Matrix (Z × X) (X × Z) ℂ) (e : Z' ≃ Z) (B : Matrix (X × W') (X × W) ℂ)
    (e₂' : V' ≃ W') (e₂ : V ≃ W) :
    ltensorMat (c.submatrix (e.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr e))
        (B.submatrix ((Equiv.refl X).prodCongr e₂') ((Equiv.refl X).prodCongr e₂)) =
      (ltensorMat c B).submatrix ((Equiv.refl X).prodCongr (e.prodCongr e₂'))
        ((Equiv.refl X).prodCongr (e.prodCongr e₂)) := by
  unfold ltensorMat
  rw [passInMat_reindex c e e₂', passInMat_reindex c e e₂, Matrix.conjTranspose_submatrix, one_kron_reindex B e,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The right tensor rule on new coordinates.** -/
theorem rtensorMat_reindex (A : Matrix (X × W') (X × W) ℂ) (e₂' : V' ≃ W') (e₂ : V ≃ W) (Z Z₀ : Type) [Fintype Z]
    [DecidableEq Z] [Fintype Z₀] [DecidableEq Z₀] (eZ : Z ≃ Z₀) :
    rtensorMat (A.submatrix ((Equiv.refl X).prodCongr e₂') ((Equiv.refl X).prodCongr e₂)) Z =
      (rtensorMat A Z₀).submatrix ((Equiv.refl X).prodCongr (e₂'.prodCongr eZ))
        ((Equiv.refl X).prodCongr (e₂.prodCongr eZ)) := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp [rtensorMat, Matrix.one_apply, eZ.injective.eq_iff]

end Reindex

section Transport

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **The tensor rules read through new coordinates of the strings and the cast of the tuples of the sorts `t`.** -/
theorem tensorRules_transport (t : Fin 2 → Bool) (ht : t = bundleSort) {T₁ T₁' T₂ T₂' : List Bool}
    {Yw Yw' Yu Yu' : Type} [Fintype Yw] [DecidableEq Yw] [Fintype Yw'] [DecidableEq Yw'] [Fintype Yu]
    [DecidableEq Yu] [Fintype Yu'] [DecidableEq Yu'] (Pw : (shoreFamily M).Carrier Yw) (ew : strType q T₁' ≃ Yw)
    (hw : Pw.ofEquiv ew = (shoreKindCharts M).strCarrier T₁') (eu : strType q T₁ ≃ Yu) (ew' : strType q T₂' ≃ Yw')
    (eu' : strType q T₂ ≃ Yu') (Xg : Matrix ((shoreFamily M).Tup t × Yw) ((shoreFamily M).Tup t × Yu) ℂ)
    (Xh : Matrix ((shoreFamily M).Tup t × Yw') ((shoreFamily M).Tup t × Yu') ℂ) :
    ltensorMat ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₁') bundleSort)
        (Xh.submatrix ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr ew')
          ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr eu')) *
      rtensorMat (Xg.submatrix ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr ew)
          ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr eu)) (strType q T₂) =
      (ltensorMat ((shoreFamily M).framePassage Pw t) Xh * rtensorMat Xg Yu').submatrix
        ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr (ew.prodCongr ew'))
        ((Equiv.cast (congrArg (shoreFamily M).Tup ht.symm)).prodCongr (eu.prodCongr eu')) := by
  subst ht
  simp only [Equiv.cast_refl]
  rw [← hw, framePassage_ofEquiv, ltensorMat_reindex, rtensorMat_reindex Xg ew eu (strType q T₂) Yu' eu',
    Matrix.submatrix_mul_equiv]

end Transport

/-! ### The reading of zero -/

section ZeroRead

open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] {P : ∀ a, F.Carrier (Yl a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **A map of opened words with zero transport reads as zero** at the last two slots. -/
theorem pairRead_eq_zero_of_transport (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) (B : FrameBank (sort := sort) (Y := Yl) P)
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v}
    (h0 : Fine.wordTransport R hV hp P pass φ.hom = 0) : Fine.pairRead R hV hp P pass B φ = 0 := by
  unfold Fine.pairRead
  split_ifs with h
  · obtain ⟨M, -, hM, rM, g, hb, hgM, e⟩ := h.choose_spec
    have hg : g = 0 := by
      have e1 := congrArg BimCat.mat e
      rw [h0, BimCat.mat_zero, mat_cmpHom_V] at e1
      rw [← cancel_corner h_vv g, ← e1]
      simp
    have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Yl v) (wordTy Yl v) ℂ)) * M = 0 := by
      rw [← regular_cmp M rM, ← hgM, hg]
      simp
    exact hM.eq_zero_of_regular hcard hA hQ
  · rfl

end ZeroRead

section CellTensor

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.CBaseY RNatCell.Notation.CRY RNatCell.Notation.WAY RNatCell.Notation.ExtCY_2
  RNatCell.Notation.RngY

/-- A cast of a pair along an equality of its second factor. -/
theorem cast_prod_snd {α β β' : Type} (h : (α × β) = (α × β')) (h' : β = β') (p : α × β) :
    cast h p = (p.1, cast h' p.2) := by
  subst h'
  rfl

/-- **The legs of a concatenation of lists of letters of the cell are the concatenation of the legs.** -/
def legsAppend (l₁ l₂ : List Bool) : strType q (cellLegs (l₁ ++ l₂)) ≃ strType q (cellLegs l₁ ++ cellLegs l₂) :=
  Equiv.cast (congrArg (strType q) (List.map_append ..))

/-- The coordinates of the letters of charge `±1` of a concatenation, as legs. -/
theorem appendEquiv_keptStr : ∀ (l₁ l₂ : List Bool) (x : strType q (cellLegs (l₁ ++ l₂))),
    appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l₁) (wireKept period l₂)
        (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
          (wireKept_append period l₁ l₂)) (keptStrEquiv (q := q) period (l₁ ++ l₂) x)) =
      Prod.map ⇑(keptStrEquiv (q := q) period l₁) ⇑(keptStrEquiv (q := q) period l₂)
        (strAppendEquiv (cellLegs l₁) (cellLegs l₂) (legsAppend l₁ l₂ x))
  | [], l₂, x => by
    simp only [Equiv.cast_apply, legsAppend]
    rfl
  | b :: l, l₂, x => by
    obtain ⟨a, x'⟩ := x
    have ih := appendEquiv_keptStr l l₂ x'
    simp only [Equiv.cast_apply, legsAppend] at ih ⊢
    rw [cast_prod_snd _ (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
      (wireKept_append period l l₂)), cast_prod_snd _ (congrArg (strType q) (List.map_append ..))]
    change ((a, (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l) (wireKept period l₂)
        (cast _ (keptStrEquiv (q := q) period (l ++ l₂) x'))).1),
        (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l) (wireKept period l₂)
        (cast _ (keptStrEquiv (q := q) period (l ++ l₂) x'))).2) =
      Prod.map ⇑(keptStrEquiv (q := q) period (b :: l)) ⇑(keptStrEquiv (q := q) period l₂)
        ((a, (strAppendEquiv (cellLegs l) (cellLegs l₂) (cast _ x')).1),
          (strAppendEquiv (cellLegs l) (cellLegs l₂) (cast _ x')).2)
    rw [ih]
    rfl

/-- **The coordinates of the base word of a tensor product of words of the cell, as legs**: the pairs of the
coordinates of the two factors, along the concatenation of the legs. -/
theorem cellAppend_cellBaseStr (U U' : Detectors.Alpha.AWords (LObjY))
    (x : strType q (cellLegs ((AlphY).rword (U ⊗ U')))) :
    RNatCell.cellAppendEquiv Y U U' (cellBaseStrEquiv Y (U ⊗ U') x) =
      Prod.map (cellBaseStrEquiv Y U) (cellBaseStrEquiv Y U')
        (strAppendEquiv _ _ (legsAppend ((AlphY).rword U) ((AlphY).rword U') x)) := by
  have h := RNatCell.wireCoordEquiv_append Y ((AlphY).rword U) ((AlphY).rword U')
    (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
      (wireKept_append period ((AlphY).rword U) ((AlphY).rword U')))
      (keptStrEquiv (q := q) period ((AlphY).rword U ++ (AlphY).rword U') x))
  rw [appendEquiv_keptStr] at h
  simp only [Equiv.cast_apply, cast_cast, cast_eq] at h
  exact h

open scoped RNatCell.Notation.PBY in
/-- **The map of strings of a tensor product of actual maps is the product over `𝒩` of the maps of strings**
(Lemma 13.17 at the cell, through `cellLastReadY_tensorHom`), along the concatenation of the legs. -/
theorem cellHost_stringMap_tensor {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    (cellHost_stringMap Y (g ⊗ₘ h)).submatrix (Prod.map id (legsAppend ((AlphY).rword W) ((AlphY).rword W')).symm)
        (Prod.map id (legsAppend ((AlphY).rword U) ((AlphY).rword U')).symm) =
      strConcat (shoreKindCharts Y.M) bundleSort (cellLegs ((AlphY).rword W)) (cellLegs ((AlphY).rword W')) *
        (cellHost_stringMap Y g ⊗ₖ cellHost_stringMap Y h) *
        (strConcat (shoreKindCharts Y.M) bundleSort (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword U')))ᴴ := by
  rw [concat_tensor_eq Y.M bundleSort _ _ (fun g' => ((cellHost_stringMap_acts Y hg) (Pi.single g' 1)).2)
    (fun g' => ((cellHost_stringMap_acts Y hh) (Pi.single g' 1)).1)]
  have hl := cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec
  have hT := tensorRules_transport Y.M (Fine.lastTwo Y.O.sort) hl (wordCar (PBY) ((CBaseY) W))
    (cellBaseStrEquiv Y W) (wordCar_ofEquiv_cellBase Y W) (cellBaseStrEquiv Y U) (cellBaseStrEquiv Y W')
    (cellBaseStrEquiv Y U') ((CRY) g) ((CRY) h)
  rw [← cellTupEquiv_eq] at hT
  have hg' : cellHost_stringMap Y g = ((CRY) g).submatrix ((cellTupEquiv Y).prodCongr (cellBaseStrEquiv Y W))
      ((cellTupEquiv Y).prodCongr (cellBaseStrEquiv Y U)) := rfl
  have hh' : cellHost_stringMap Y h = ((CRY) h).submatrix ((cellTupEquiv Y).prodCongr (cellBaseStrEquiv Y W'))
      ((cellTupEquiv Y).prodCongr (cellBaseStrEquiv Y U')) := rfl
  rw [hg', hh', hT, ← RNatCell.cellLastReadY_tensorHom Y hg hh, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  unfold cellHost_stringMap
  rw [Matrix.submatrix_submatrix]
  congr 1
  · funext p
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, cellStringEquiv, Equiv.prodCongr_apply, Prod.map_snd, id_eq]
    refine (Equiv.eq_symm_apply _).2 ?_
    refine (cellAppend_cellBaseStr Y _ _ _).trans ?_
    rw [Equiv.apply_symm_apply]
  · funext p
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, cellStringEquiv, Equiv.prodCongr_apply, Prod.map_snd, id_eq]
    refine (Equiv.eq_symm_apply _).2 ?_
    refine (cellAppend_cellBaseStr Y _ _ _).trans ?_
    rw [Equiv.apply_symm_apply]

/-! ### The cup and the cap of the wire -/

/-- **The cup `𝟙 → Wᵛ W` of the wire of the cell is the cup of `Vᵛ V`** (`cupMap`), read on `𝒪 ⊗ ∅`. -/
theorem cellHost_stringMap_cup :
    cellHost_stringMap Y (RNatCell.cellCupW Y) =
      cupMap (shoreFamily Y.M) bundleSort * (emptyIns (M := Y.M) (sort := bundleSort) (q := q))ᴴ := by
  ext ⟨ξ, y, y', u⟩ ⟨ξ', u'⟩
  unfold cellHost_stringMap
  rw [Matrix.submatrix_apply, RNatCell.cellLastRead_cellCupW]
  have hc : RNatCell.wireCoordEquiv Y [true, false] (y, (y', u)) = (y, (y', ())) := by
    rw [RNatCell.wireCoordEquiv_cons_true, RNatCell.wireCoordEquiv_cons_false]
    rfl
  simp only [cellStringEquiv, Equiv.prodCongr_apply, Prod.map, cellBaseStrEquiv, Equiv.trans_apply,
    keptStrEquiv, Equiv.prodCongr_apply, Equiv.refl_apply, RNatCell.cellKeptEquiv]
  erw [hc]
  rw [oneFrame_kron_apply]
  erw [copairing_unitor_apply]
  simp only [Matrix.mul_apply, cupMap, insertVec, legCupVec, emptyIns, Matrix.conjTranspose_apply,
    Matrix.of_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, (cellTupEquiv Y).injective.eq_iff]
  by_cases h : ξ = ξ' <;> by_cases h' : y = y' <;> simp [h, h']

/-- **The cap `W Wᵛ → 𝟙` of the wire of the cell is the cap of `V Vᵛ`** (`cap'`), onto `𝒪 ⊗ ∅`. -/
theorem cellHost_stringMap_cap :
    cellHost_stringMap Y (RNatCell.cellCapW Y) = cap' Y.M bundleSort := by
  ext ⟨ξ, u⟩ ⟨ξ', y, y', u'⟩
  unfold cellHost_stringMap
  rw [Matrix.submatrix_apply, RNatCell.cellLastRead_cellCapW]
  have hc : RNatCell.wireCoordEquiv Y [false, true] (y, (y', u')) = (y, (y', ())) := by
    rw [RNatCell.wireCoordEquiv_cons_false, RNatCell.wireCoordEquiv_cons_true]
    rfl
  simp only [cellStringEquiv, Equiv.prodCongr_apply, Prod.map, cellBaseStrEquiv, Equiv.trans_apply,
    keptStrEquiv, Equiv.prodCongr_apply, Equiv.refl_apply, RNatCell.cellKeptEquiv]
  erw [hc]
  rw [oneFrame_kron_apply]
  have hm := RNatCell.cellCapMat_apply (q := q) y y'
  unfold RNatCell.cellCapMat at hm
  erw [hm]
  simp only [cap', cupMap', insertVec, legCupVec, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, apply_ite star, star_one, star_zero, (cellTupEquiv Y).injective.eq_iff, id]
  by_cases h : ξ = ξ' <;> by_cases h' : y = y' <;> simp [h, h', eq_comm]

open scoped RNatCell.Notation.EDagY RNatCell.Notation.AWY in
/-- **The cup of a letter of the wire and its dual**: `𝟙 → W Wᵛ` (`false`, the adjoint of the cap) and `𝟙 → Wᵛ W`
(`true`, the cup of the wire). -/
def wireCup : (b : Bool) → (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    RNatCell.wireLetterWord Y b ⊗ RNatCell.wireLetterWord Y (!b))
  | false => (AWY).adjoint (RNatCell.cellCapW Y)
  | true => RNatCell.cellCupW Y

open scoped RNatCell.Notation.EDagY RNatCell.Notation.AWY in
/-- The cups of the letters of the wire are actual. -/
theorem wireCup_actual : ∀ b, (wireCup Y b).hom ∈ (EActY).actual
  | false => (EActY).adjoint_mem (ExtCY).cap_actual
  | true => (ExtCY).cup_actual

open scoped RNatCell.Notation.EDagY RNatCell.Notation.AWY in
/-- **The cup of `W Wᵛ` reads as the cup of `V Vᵛ`** (`cupMap'`), on `𝒪 ⊗ ∅`. -/
theorem cellHost_stringMap_wireCup_false :
    cellHost_stringMap Y (wireCup Y false) =
      cupMap' (shoreFamily Y.M) bundleSort * (emptyIns (M := Y.M) (sort := bundleSort) (q := q))ᴴ := by
  have h : cellHost_stringMap Y ((AWY).adjoint (RNatCell.cellCapW Y)) = (cellHost_stringMap Y (RNatCell.cellCapW Y))ᴴ := by
    unfold cellHost_stringMap
    rw [RNatCell.cellLastRead_adjointY Y (show (RNatCell.cellCapW Y).hom ∈ (EActY).actual from (ExtCY).cap_actual),
      Matrix.conjTranspose_submatrix]
  change cellHost_stringMap Y ((AWY).adjoint (RNatCell.cellCapW Y)) = _
  rw [h, cellHost_stringMap_cap]
  ext ⟨ξ, yy⟩ ⟨ξ', u⟩
  simp [cap', cupMap', insertVec, emptyIns, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite star]

/-- **The cup of `Wᵛ W` reads as the cup of `Vᵛ V`** (`cupMap`), on `𝒪 ⊗ ∅`. -/
theorem cellHost_stringMap_wireCup_true :
    cellHost_stringMap Y (wireCup Y true) =
      cupMap (shoreFamily Y.M) bundleSort * (emptyIns (M := Y.M) (sort := bundleSort) (q := q))ᴴ :=
  cellHost_stringMap_cup Y

/-- **The zero map reads as zero.** -/
theorem cellRead_zero {U W : Detectors.Alpha.AWords (LObjY)} : (CRY) (0 : U ⟶ W) = 0 := by
  unfold cellLastRead
  refine pairRead_eq_zero_of_transport (fun s => (Y.O.full s).le) (RNatCell.cellLastTwo_ne Y) Y.h_vv _ ?_
  have h1 : (AlphY).realize (0 : U ⟶ W).hom = 0 := by
    have := (AlphY).realize_smul_map 0 (0 : U ⟶ W).hom
    simpa using this
  rw [h1]
  have h2 := extHom_smul (fun a => ((RngY) a).j) (0 : ℂ) (0 : (ExtCY).wordObj ((AlphY).rword U) ⟶
    (ExtCY).wordObj ((AlphY).rword W))
  simp only [zero_smul] at h2
  rw [h2]
  unfold Fine.wordTransport
  simp

/-- **The zero map has the zero map of strings.** -/
theorem cellHost_stringMap_zero {U W : Detectors.Alpha.AWords (LObjY)} :
    cellHost_stringMap Y (0 : U ⟶ W) = 0 := by
  unfold cellHost_stringMap
  rw [cellRead_zero]
  rfl

open scoped RNatCell.Notation.HostY in
/-- The column of the host unit at the place, `ū`, commutes with the right actions. -/
theorem hostUnitCol_right (η : (shoreFamily Y.M).Tup bundleSort → ℂ) :
    cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y *
        listRight (shoreFamily Y.M) bundleSort η =
      adjRight (shoreFamily Y.M) bundleSort ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword (HostY).obj))) η *
        (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y) := by
  rw [Matrix.mul_assoc, cellUnitIns_right, ← Matrix.mul_assoc,
    ((cellHost_stringMap_acts Y (RNatCell.wholeHostCode Y).hu) η).2, Matrix.mul_assoc]

/-- The column of the host unit at the place is not zero. -/
theorem hostUnitCol_ne_zero :
    cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y ≠ 0 := fun h0 =>
  cellHostUnit_ne_zero Y (eq_zero_of_cellHost_stringMap Y (RNatCell.wholeHostCode Y).hu
    (eq_zero_of_mul_cellUnitIns Y h0))

/-- **The unit of the host beside the cup of a letter and its dual is not zero.** -/
theorem hostUnit_tensor_cup_ne_zero (b : Bool) :
    RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ⊗ₘ wireCup Y b ≠ 0 := by
  intro h0
  have hS := cellHost_stringMap_tensor Y (RNatCell.wholeHostCode Y).hu (wireCup_actual Y b)
  rw [h0, cellHost_stringMap_zero] at hS
  have hu : cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) =
      cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) * cellUnitIns Y *
        (emptyIns (M := Y.M) (sort := bundleSort) (q := q))ᴴ := by
    rw [Matrix.mul_assoc, emptyIns_mul_adjoint (M := Y.M) (sort := bundleSort), Matrix.mul_one]
  have hq : (q : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp Y.positive
  cases b
  · rw [hu, cellHost_stringMap_wireCup_false] at hS
    erw [concat_kron_eq (M := Y.M) (sort := bundleSort) _ _ (hostUnitCol_right Y) (fun η => cupMap'_adjLeft bundleSort η)] at hS
    have e := congrArg (fun X => X * (Matrix.of fun (a : (shoreFamily Y.M).Tup bundleSort ×
        strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ++
          cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
        (η : (shoreFamily Y.M).Tup bundleSort) => if a.1 = η then (1 : ℂ) else 0)) hS
    simp only [Matrix.submatrix_zero, Matrix.zero_mul] at e
    rw [Matrix.mul_assoc (concatMaps _ _ * _) (strConcatTo _ _ _ _ _ _)] at e
    erw [strConcatTo_coisometry, Matrix.mul_one, Matrix.mul_assoc, emptyIns_adjoint_mul, Matrix.mul_one] at e
    refine concatMaps_insertVec_ne_zero Y.M bundleSort (hostUnitCol_ne_zero Y) ?_ (e.symm.trans (by ext i j; simp [Matrix.mul_apply]))
    intro hv
    have := congrFun hv ((⟨0, Y.positive⟩ : Fin q), ((⟨0, Y.positive⟩ : Fin q), ()))
    simp [legCupVec] at this
  · rw [hu, cellHost_stringMap_wireCup_true] at hS
    erw [concat_kron_eq (M := Y.M) (sort := bundleSort) _ _ (hostUnitCol_right Y) (fun η => cupMap_adjLeft bundleSort η)] at hS
    have e := congrArg (fun X => X * (Matrix.of fun (a : (shoreFamily Y.M).Tup bundleSort ×
        strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ++
          cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
        (η : (shoreFamily Y.M).Tup bundleSort) => if a.1 = η then (1 : ℂ) else 0)) hS
    simp only [Matrix.submatrix_zero, Matrix.zero_mul] at e
    rw [Matrix.mul_assoc (concatMaps _ _ * _) (strConcatTo _ _ _ _ _ _)] at e
    erw [strConcatTo_coisometry, Matrix.mul_one, Matrix.mul_assoc, emptyIns_adjoint_mul, Matrix.mul_one] at e
    refine concatMaps_insertVec_ne_zero Y.M bundleSort (hostUnitCol_ne_zero Y) ?_ (e.symm.trans (by ext i j; simp [Matrix.mul_apply]))
    intro hv
    have := congrFun hv ((⟨0, Y.positive⟩ : Fin q), ((⟨0, Y.positive⟩ : Fin q), ()))
    simp [legCupVec] at this

/-! ### The passages of the host through a letter beside its dual -/

open scoped RNatCell.Notation.HostY

/-- **The anchor of a passage of the host**: the unit of the host beside the cup of the letter and its dual,
`(u ⊗ cup) ≫ α⁻¹ : 𝟙 ⊗ 𝟙 → (H ⊗ L) ⊗ L̄`. -/
abbrev hostCupAnchor (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    ((HostY).obj ⊗ RNatCell.wireLetterWord Y b) ⊗ RNatCell.wireLetterWord Y (!b) :=
  (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ⊗ₘ wireCup Y b) ≫ (α_ _ _ _).inv

/-- The anchor of a passage of the host is actual. -/
theorem hostCupAnchor_actual (b : Bool) : (hostCupAnchor Y b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) (RNatCell.wholeHostCode Y).hu (wireCup_actual Y b))
    (Detectors.actual_associator_inv' _ _ _)

/-- **The passage of the host through a letter, beside the dual letter**, `p_b ▷ L̄ : (H ⊗ L) ⊗ L̄ → (L ⊗ H) ⊗ L̄`. -/
abbrev hostPassBeside (b : Bool) : ((HostY).obj ⊗ RNatCell.wireLetterWord Y b) ⊗ RNatCell.wireLetterWord Y (!b) ⟶
    (RNatCell.wireLetterWord Y b ⊗ (HostY).obj) ⊗ RNatCell.wireLetterWord Y (!b) :=
  RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b ▷ _

/-- The passage beside the dual letter is actual. -/
theorem hostPassBeside_actual (b : Bool) : (hostPassBeside Y b).hom ∈ (EActY).actual :=
  (EActY).whiskerRight_mem _ (RNatCell.cellPassMap_actual Y (RNatCell.wholeHostCode Y)
    (RNatCell.hostLetterPassesWhole Y) b)

/-- **The insertion `𝒪 → 𝒪 ⊗ ∅` at the word `𝟙 ⊗ 𝟙`.** -/
abbrev cellUnitIns₂ : Matrix ((shoreFamily Y.M).Tup bundleSort ×
    strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    ((shoreFamily Y.M).Tup bundleSort) ℂ :=
  Matrix.of fun a η => if a.1 = η then 1 else 0

theorem cellUnitIns₂_left (η : (shoreFamily Y.M).Tup bundleSort → ℂ) :
    cellUnitIns₂ Y * listLeft (shoreFamily Y.M) bundleSort η =
      adjLeft (Y := strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗
        𝟙_ (Detectors.Alpha.AWords (LObjY)))))) (shoreFamily Y.M) bundleSort η * cellUnitIns₂ Y :=
  emptyIns_listLeft (M := Y.M) (sort := bundleSort) η

theorem cellUnitIns₂_right (η : (shoreFamily Y.M).Tup bundleSort → ℂ) :
    cellUnitIns₂ Y * listRight (shoreFamily Y.M) bundleSort η =
      adjRight (shoreFamily Y.M) bundleSort ((shoreKindCharts Y.M).strCarrier (cellLegs ((AlphY).rword
        (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY)))))) η * cellUnitIns₂ Y :=
  nilIns_listRight (K := shoreKindCharts Y.M) (sort := bundleSort) η

theorem eq_zero_of_mul_cellUnitIns₂ {Z : Type} [Fintype Z] [DecidableEq Z]
    {A : Matrix Z ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword
      (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY)))))) ℂ}
    (h : A * cellUnitIns₂ Y = 0) : A = 0 := by
  have e := congrArg (· * (cellUnitIns₂ Y)ᴴ) h
  simp only [Matrix.zero_mul, Matrix.mul_assoc] at e
  rwa [show cellUnitIns₂ Y * (cellUnitIns₂ Y)ᴴ = 1 from emptyIns_mul_adjoint (M := Y.M) (sort := bundleSort),
    Matrix.mul_one] at e

/-- **An actual map out of `𝟙 ⊗ 𝟙` anchors every actual map out of its target that it does not kill.** -/
theorem cellHost_anchored₂ {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {h : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (hh : h.hom ∈ (EActY).actual) (hne : h ≫ g ≠ 0) :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword W)) (cellHost_stringMap Y g)
      (some (cellHost_stringMap Y h * cellUnitIns₂ Y)) := by
  refine AnchoredStringMap.anchored _ _ (cellHost_stringMap_realisable Y hg) (cellHost_stringMap_acts Y hg)
    (fun η => ?_) (fun η => ?_) ?_
  · rw [Matrix.mul_assoc, cellUnitIns₂_left, ← Matrix.mul_assoc, ((cellHost_stringMap_acts Y hh) η).1,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, cellUnitIns₂_right, ← Matrix.mul_assoc]
    erw [((cellHost_stringMap_acts Y hh) η).2]
    rw [Matrix.mul_assoc]
  · intro h0
    rw [← Matrix.mul_assoc, ← cellHost_stringMap_comp Y hh hg] at h0
    exact hne (eq_zero_of_cellHost_stringMap Y ((EActY).comp_mem hh hg) (eq_zero_of_mul_cellUnitIns₂ Y h0))

open scoped RNatCell.Notation.EDagY RNatCell.Notation.AWY in
/-- **The anchor is not killed by the passage beside the dual letter**: the passage is unitary. -/
theorem hostCupAnchor_pass_ne_zero (b : Bool) : hostCupAnchor Y b ≫ hostPassBeside Y b ≠ 0 := by
  intro h0
  have hinv : hostPassBeside Y b ≫ ((AWY).adjoint (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b) ▷
      RNatCell.wireLetterWord Y (!b)) = 𝟙 _ := by
    rw [← comp_whiskerRight, RNatCell.cellPassMap_comp_adjoint Y (RNatCell.wholeHostCode Y)
      (RNatCell.hostLetterPassesWhole Y) b]
    change ((𝟙 _) ⊗ₘ (𝟙 _)) ▷ _ = _
    rw [tensorHom_id, id_whiskerRight, id_whiskerRight]
  have h1 : hostCupAnchor Y b = 0 := by
    have e := congrArg (· ≫ ((AWY).adjoint (RNatCell.cellPassMap Y (RNatCell.hostLetterPassesWhole Y) b) ▷
      RNatCell.wireLetterWord Y (!b))) h0
    simp only [Category.assoc, hinv, Category.comp_id, Limits.zero_comp] at e
    exact e
  apply hostUnit_tensor_cup_ne_zero Y b
  have e := congrArg (· ≫ (α_ _ _ _).hom) h1
  simpa using e

/-- **The passage of the host through a letter, beside the dual letter, is anchored** (Lemma 15.43, rule (L5)): the
anchor is the map of strings of `(u ⊗ cup) ≫ α⁻¹`, after the insertion `𝒪 → 𝒪 ⊗ ∅`. -/
theorem cellHost_stringMap_passBeside (b : Bool) :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword (((HostY).obj ⊗ RNatCell.wireLetterWord Y b) ⊗
        RNatCell.wireLetterWord Y (!b))))
      (cellLegs ((AlphY).rword ((RNatCell.wireLetterWord Y b ⊗ (HostY).obj) ⊗ RNatCell.wireLetterWord Y (!b))))
      (cellHost_stringMap Y (hostPassBeside Y b)) (some (cellHost_stringMap Y (hostCupAnchor Y b) * cellUnitIns₂ Y)) :=
  cellHost_anchored₂ Y (hostPassBeside_actual Y b) (hostCupAnchor_actual Y b) (hostCupAnchor_pass_ne_zero Y b)

end CellTensor

end SymPlGH.Paper.Section15Steps
