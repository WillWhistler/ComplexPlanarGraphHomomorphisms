module

public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsCups
public import SymPlGH.Paper.Section15StepsLiftsPlaces

/-!
# Section 15.11, group D8: the rule (L1) on the whole space, and passages of concatenated maps

The rule (L1) is stated on the product `X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')`. Since the passage of a lift vanishes off
the product over `𝒩` and the concatenation already lands in it, (L1) holds without the domain:
`R_{X,TT'} (1 ⊗ ε) = (ε ⊗ 1)(1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)` (`liftR_concat`).

* `kron_one_submatrix_mul_kron`: a passage carried past the right action, beside a third wire.
* `liftR_concat`: (L1) on the whole space.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A S S' : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

/-- **A passage carried past the right action, beside a third wire**: if `R (1 ⊗ X) = (1 ⊗ Y) R`, then
`(R ⊗ 1)(1 ⊗ X ⊗ W) = (1 ⊗ Y ⊗ W)(R ⊗ 1)`. -/
theorem kron_one_submatrix_mul_kron (R : Matrix (S × A) (A × S) ℂ) (X : Matrix S S ℂ) (Yr : Matrix A A ℂ)
    (W : Matrix S' S' ℂ) (h : R * ((1 : Matrix A A ℂ) ⊗ₖ X) = ((1 : Matrix S S ℂ) ⊗ₖ Yr) * R) :
    (R ⊗ₖ (1 : Matrix S' S' ℂ)).submatrix id (Equiv.prodAssoc A S S').symm * ((1 : Matrix A A ℂ) ⊗ₖ (X ⊗ₖ W)) =
      ((1 : Matrix S S ℂ) ⊗ₖ (Yr ⊗ₖ W)).submatrix (Equiv.prodAssoc S A S') (Equiv.prodAssoc S A S') *
        (R ⊗ₖ (1 : Matrix S' S' ℂ)).submatrix id (Equiv.prodAssoc A S S').symm := by
  rw [← kronecker_assoc' (1 : Matrix A A ℂ) X W, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, h, ← kronecker_assoc' (1 : Matrix S S ℂ) Yr W, Matrix.submatrix_submatrix]
  rw [show ((1 : Matrix S S ℂ) ⊗ₖ Yr * R) ⊗ₖ W = (((1 : Matrix S S ℂ) ⊗ₖ Yr) ⊗ₖ W) * (R ⊗ₖ (1 : Matrix S' S' ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]
  exact (mul_submatrix_id_right _ _ _).symm

end Generic

section Reassoc

variable {A B B' C C' P P' Rr : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B']
  [DecidableEq B'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype P] [DecidableEq P]
  [Fintype P'] [DecidableEq P'] [Fintype Rr] [DecidableEq Rr]

theorem kron_sub_mul_one_kron (X : Matrix Rr (A × B) ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C C' ℂ) :
    (X ⊗ₖ (1 : Matrix C C ℂ)).submatrix id (Equiv.prodAssoc A B C).symm * ((1 : Matrix A A ℂ) ⊗ₖ (Y ⊗ₖ Z)) =
      ((X * ((1 : Matrix A A ℂ) ⊗ₖ Y)) ⊗ₖ Z).submatrix id (Equiv.prodAssoc A B' C').symm := by
  rw [← kronecker_assoc' (1 : Matrix A A ℂ) Y Z, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem kron_mul_sub_eq {Q : Type} [Fintype Q] [DecidableEq Q] (Y : Matrix Rr Q ℂ) (X : Matrix Q (A × B') ℂ)
    (Z : Matrix C C' ℂ) :
    ((Y * X) ⊗ₖ Z).submatrix id (Equiv.prodAssoc A B' C').symm =
      (Y ⊗ₖ Z) * (X ⊗ₖ (1 : Matrix C' C' ℂ)).submatrix id (Equiv.prodAssoc A B' C').symm := by
  rw [mul_submatrix_id_right, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem one_kron_sub_mul_kron (X : Matrix Rr (A × C) ℂ) (Y : Matrix P P' ℂ) (Z : Matrix C C' ℂ) :
    ((1 : Matrix P P ℂ) ⊗ₖ X).submatrix id (Equiv.prodAssoc P A C) * ((Y ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ Z) =
      (Y ⊗ₖ (X * ((1 : Matrix A A ℂ) ⊗ₖ Z))).submatrix id (Equiv.prodAssoc P' A C') := by
  ext ⟨p, r⟩ ⟨⟨p', a⟩, c'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, id, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mul_one_kron_sub {Q : Type} [Fintype Q] [DecidableEq Q] (Y : Matrix P P' ℂ) (Z : Matrix Rr Q ℂ)
    (X : Matrix Q (A × C') ℂ) :
    (Y ⊗ₖ (Z * X)).submatrix id (Equiv.prodAssoc P' A C') =
      (Y ⊗ₖ Z) * ((1 : Matrix P' P' ℂ) ⊗ₖ X).submatrix id (Equiv.prodAssoc P' A C') := by
  rw [mul_submatrix_id_right, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem kron_one_sub_mul_kron_kron (E : Matrix Rr (P × C) ℂ) (Y : Matrix P P' ℂ) (Z : Matrix C C' ℂ) :
    (E ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc P C A).symm * (Y ⊗ₖ (Z ⊗ₖ (1 : Matrix A A ℂ))) =
      ((E * (Y ⊗ₖ Z)) ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc P' C' A).symm := by
  rw [← kronecker_assoc' Y Z (1 : Matrix A A ℂ), Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

end Reassoc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The concatenation is fixed by the product over `𝒩` of its two strings. -/
theorem strConcat_mul_balance' (T T' : List Bool) :
    strConcat (shoreKindCharts M) sort T T' *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q T') (shoreFamily M) sort) =
      strConcat (shoreKindCharts M) sort T T' := by
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) sort T T', ← Matrix.mul_assoc,
    strConcatTo_coisometry, Matrix.one_mul]

set_option maxHeartbeats 1600000 in
/-- **(L1) on the whole space**: `R_{X,TT'} (1 ⊗ ε) = (ε ⊗ 1)(1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)`. -/
theorem liftR_concat (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y) (T T' : List Bool) :
    Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') =
      (strConcat (shoreKindCharts M) sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
          (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
        (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
          (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm := by
  set ε := strConcat (shoreKindCharts M) sort T T' with hε
  set Bp := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
    (adjLeft (Y := strType q T') (shoreFamily M) sort) with hBp
  set B₁ := balanceWith sort Y.Λ.bim.r
    (fun η => adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ
      (1 : Matrix (G × strType q T') (G × strType q T') ℂ)) with hB₁
  have hεB : ε * Bp = ε := strConcat_mul_balance' T T'
  have hA : balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (T ++ T')) (shoreFamily M) sort) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * B₁ :=
    (balanceWith_intertwine_right Y.Λ.bim.r _ _ ε fun g => strConcat_adjLeft T T' _).symm
  have hdom : liftDom Y T T' = B₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp) := by
    unfold liftDom
    rw [balanceWith_kron_one_assoc]
  have e1 : Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) =
      Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * liftDom Y T T' := by
    rw [hdom]
    calc Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε)
        = Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hεB]
      _ = Y.R (T ++ T') * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (T ++ T')) (shoreFamily M) sort) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp) := by
          rw [liftR_mul_balance]
      _ = _ := by rw [Matrix.mul_assoc (Y.R (T ++ T')), hA]; simp only [Matrix.mul_assoc]
  rw [e1, ← hL1 T T', hdom]
  -- the domain is absorbed
  have hM1B : (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm * B₁ =
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm := by
    rw [hB₁, ← balanceWith_kron_one_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      liftR_mul_balance]
  obtain ⟨-, -, -, hRr, -⟩ := Y.isPass T
  have hM1P : (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
          balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T') (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T'))
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm := by
    rw [hBp]
    unfold balanceWith
    rw [sum_smul_kronecker_right, sum_smul_kronecker_right, submatrix_sum_smul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kron_one_submatrix_mul_kron _ _ _ _ (hRr _)]
  have hM2 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
          balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T') (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T'))
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, liftR_mul_balance]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ B₁, hM1B, Matrix.mul_assoc _ _ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp),
    hM1P]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix _ _), hM2]

/-- **The passage through a concatenation, on the whole space**:
`R_{X,TT'} = (ε ⊗ 1)(1 ⊗ R_{X,T'})(R_{X,T} ⊗ 1)(1 ⊗ ε^*)`. -/
theorem liftR_concat_full (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (T T' : List Bool) :
    Y.R (T ++ T') =
      (strConcat (shoreKindCharts M) sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
          (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
        (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
          (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (strConcat (shoreKindCharts M) sort T T')ᴴ) := by
  rw [← liftR_concat Y hL1 T T', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    strConcatTo_coisometry, Matrix.one_kronecker_one, Matrix.mul_one]

set_option maxHeartbeats 1600000 in
/-- **The anchor rule for concatenated maps** (by (L1)): if the passages respect `f₁ : 𝒩 ⊗ T₁ → 𝒩 ⊗ T₁'` and
`f₂ : 𝒩 ⊗ T₂ → 𝒩 ⊗ T₂'`, the first commuting with the right action and the second with the left action, then
they respect `ε (f₁ ⊗ f₂) ε^* : 𝒩 ⊗ T₁ T₂ → 𝒩 ⊗ T₁' T₂'`. -/
theorem anchor_concat (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    {T₁ T₁' T₂ T₂' : List Bool} (f₁ : Matrix (G × strType q T₁') (G × strType q T₁) ℂ)
    (f₂ : Matrix (G × strType q T₂') (G × strType q T₂) ℂ) (h₁ : anchorRule Y T₁ T₁' f₁)
    (h₂ : anchorRule Y T₂ T₂' f₂)
    (hr₁ : ∀ g, f₁ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single g 1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁') (Pi.single g 1) * f₁)
    (hl₂ : ∀ g, f₂ * adjLeft (Y := strType q T₂) (shoreFamily M) sort (Pi.single g 1) =
      adjLeft (Y := strType q T₂') (shoreFamily M) sort (Pi.single g 1) * f₂) :
    anchorRule Y (T₁ ++ T₂) (T₁' ++ T₂')
      (strConcat (shoreKindCharts M) sort T₁' T₂' * (f₁ ⊗ₖ f₂) * (strConcat (shoreKindCharts M) sort T₁ T₂)ᴴ) := by
  unfold anchorRule at h₁ h₂ ⊢
  set ε := strConcat (shoreKindCharts M) sort T₁ T₂ with hε
  set ε' := strConcat (shoreKindCharts M) sort T₁' T₂' with hε'
  have hB : (f₁ ⊗ₖ f₂) * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁))
      (adjLeft (Y := strType q T₂) (shoreFamily M) sort) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁'))
        (adjLeft (Y := strType q T₂') (shoreFamily M) sort) * (f₁ ⊗ₖ f₂) := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, hr₁, hl₂]
  have hX : ε' * (f₁ ⊗ₖ f₂) * εᴴ * ε = ε' * (f₁ ⊗ₖ f₂) := by
    rw [Matrix.mul_assoc _ εᴴ, hε, strConcat_adjoint_mul_succ, Matrix.mul_assoc, hB, ← Matrix.mul_assoc,
      strConcat_mul_balance']
  rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ε' * (f₁ ⊗ₖ f₂) * εᴴ) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (f₁ ⊗ₖ f₂)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ εᴴ) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul],
    liftR_concat_full Y hL1 T₁ T₂]
  simp only [← Matrix.mul_assoc]
  rw [liftR_concat Y hL1 T₁' T₂']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Y.R T₁' ⊗ₖ _).submatrix _ _), kron_sub_mul_one_kron, h₁, kron_mul_sub_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((1 : Matrix (G × strType q T₁') (G × strType q T₁') ℂ) ⊗ₖ Y.R T₂').submatrix _ _),
    one_kron_sub_mul_kron, h₂, kron_mul_one_kron_sub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((ε' ⊗ₖ _).submatrix _ _), kron_one_sub_mul_kron_kron,
    ← Matrix.mul_assoc _ ((strConcat (shoreKindCharts M) sort T₁ T₂ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix _ _),
    kron_one_mul_submatrix, show ε' * ((f₁ ⊗ₖ f₂) * εᴴ) * strConcat (shoreKindCharts M) sort T₁ T₂ =
      ε' * (f₁ ⊗ₖ f₂) by rw [← hX]; simp only [Matrix.mul_assoc]; rfl]

theorem emptyIns_mul_adjoint :
    emptyIns (M := M) (sort := sort) (q := q) * (emptyIns (M := M) (sort := sort) (q := q))ᴴ = 1 := by
  ext ⟨g, u⟩ ⟨g', u'⟩
  simp only [emptyIns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Prod.mk.injEq, Subsingleton.elim u u', and_true]

theorem emptyIns_listLeft (η : G → ℂ) :
    emptyIns (M := M) (sort := sort) (q := q) * listLeft (shoreFamily M) sort η =
      adjLeft (Y := strType q []) (shoreFamily M) sort η * emptyIns (M := M) (sort := sort) (q := q) := by
  ext ⟨g, u⟩ η'
  simp only [emptyIns, adjLeft, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  simp [Subsingleton.elim u default]

theorem emptyIns_adjoint_adjLeft (η : G → ℂ) :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjLeft (Y := strType q []) (shoreFamily M) sort η =
      listLeft (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
  calc (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjLeft (Y := strType q []) (shoreFamily M) sort η
      = (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjLeft (Y := strType q []) (shoreFamily M) sort η *
          (emptyIns (M := M) (sort := sort) (q := q) * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) := by
        rw [emptyIns_mul_adjoint, Matrix.mul_one]
    _ = (emptyIns (M := M) (sort := sort) (q := q))ᴴ * emptyIns (M := M) (sort := sort) (q := q) *
          listLeft (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
        rw [Matrix.mul_assoc (emptyIns (M := M) (sort := sort) (q := q))ᴴ (emptyIns (M := M) (sort := sort) (q := q)),
          emptyIns_listLeft]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [emptyIns_iso, Matrix.one_mul]

set_option maxHeartbeats 800000 in
/-- **A map passed unchanged gives an anchor from the empty string**: if the lift passes `g : 𝒩 → 𝒩 ⊗ T`, which
commutes with the left action, then the passages respect `g ι^* : 𝒩 ⊗ ∅ → 𝒩 ⊗ T`, `R_{X,∅}` passing the
identification `ι : 𝒩 → 𝒩 ⊗ ∅`. -/
theorem anchor_of_passes (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hR0 : liftPassage_empty_statement Y) {T : List Bool} (g : Matrix (G × strType q T) G ℂ)
    (hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g)
    (hg : LiftPassesUnchanged Y T g) :
    anchorRule Y [] T (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) := by
  unfold anchorRule
  have hR0' := hR0
  unfold liftPassage_empty_statement LiftPassesUnchanged at hR0'
  have hg' := hg
  unfold LiftPassesUnchanged at hg'
  set e₀ := emptyIns (M := M) (sort := sort) (q := q) with he₀
  set ιA := Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then (1 : ℂ) else 0 with hιA
  set Q := balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
    (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0) with hQ
  have hJ : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ e₀) * ιA = emptyInR Y.Λ := by
    ext ⟨x, p⟩ x'
    simp only [he₀, hιA, emptyIns, emptyInR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hPJA := liftSrcProj_in_act Y.Λ
  have hP : liftSrcProj Y.Λ = balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q []) (shoreFamily M) sort) := rfl
  have hint : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) * liftSrcProj Y.Λ =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) := by
    rw [hP]
    refine balanceWith_intertwine_right Y.Λ.bim.r _ _ _ fun a => ?_
    rw [Matrix.mul_assoc, emptyIns_adjoint_adjLeft, ← Matrix.mul_assoc, hgL, Matrix.mul_assoc]
  have hL : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) =
      (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Q * emptyActR Y.Λ := by
    calc Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ))
        = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) * liftSrcProj Y.Λ := by
          rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, liftR_mul_balance]
      _ = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) * (liftSrcProj Y.Λ * emptyInR Y.Λ * emptyActR Y.Λ) := by
          rw [hPJA]
      _ = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ)) * emptyInR Y.Λ * emptyActR Y.Λ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Y.R T), hint, ← Matrix.mul_assoc,
            liftR_mul_balance]
      _ = Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * ιA * emptyActR Y.Λ := by
          rw [← hJ, show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (g * e₀ᴴ) =
              ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ e₀ᴴ) by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ e₀ᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            he₀, emptyIns_iso, Matrix.one_kronecker_one, Matrix.one_mul]
      _ = _ := by rw [hg', hQ]; simp only [Matrix.mul_assoc]
  have hR : Y.R [] = Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ e₀) * ιA * emptyActR Y.Λ := by
    calc Y.R [] = Y.R [] * (liftSrcProj Y.Λ * emptyInR Y.Λ * emptyActR Y.Λ) := by
          rw [hPJA, hP, liftR_mul_balance]
      _ = _ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, liftR_mul_balance, ← hJ]
          simp only [Matrix.mul_assoc]
  rw [hL, hR, hR0',
    show (g * e₀ᴴ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
      (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (e₀ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (e₀ᴴ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, he₀, emptyIns_iso,
    Matrix.one_kronecker_one, Matrix.one_mul, hQ]
  simp only [Matrix.mul_assoc]

theorem emptyIns_adjoint_adjRight (η : G → ℂ) :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η =
      listRight (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
  have h := nilIns_listRight (K := shoreKindCharts M) (sort := sort) η
  change emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort η =
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η * emptyIns (M := M) (sort := sort) (q := q) at h
  calc (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η
      = (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η *
          (emptyIns (M := M) (sort := sort) (q := q) * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) := by
        rw [emptyIns_mul_adjoint, Matrix.mul_one]
    _ = (emptyIns (M := M) (sort := sort) (q := q))ᴴ * emptyIns (M := M) (sort := sort) (q := q) *
          listRight (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
        rw [Matrix.mul_assoc (emptyIns (M := M) (sort := sort) (q := q))ᴴ (emptyIns (M := M) (sort := sort) (q := q)), h]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [emptyIns_iso, Matrix.one_mul]

/-- **The product over `𝒩` of two maps out of `𝒩`**, `g₁ ⊗_𝒩 g₂ : η ↦ ε (g₁(η) ⊗ g₂(𝟙))`. -/
def concatMaps {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ) (g₂ : Matrix (G × strType q T₂) G ℂ) :
    Matrix (G × strType q (T₁ ++ T₂)) G ℂ :=
  Matrix.of fun a η => ∑ b, ∑ c, strConcat (shoreKindCharts M) sort T₁ T₂ a (b, c) * g₁ b η *
    (g₂ *ᵥ (shoreFamily M).frameUnit sort) c

/-- **The concatenation of two bimodule maps out of `𝒩` factors through the product of `𝒩`**:
`ε (g₁ ⊗ g₂) = (g₁ ⊗_𝒩 g₂) m`, read on `𝒩 ⊗ ∅`. -/
theorem concat_kron_eq {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ) (g₂ : Matrix (G × strType q T₂) G ℂ)
    (hr₁ : ∀ η, g₁ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η * g₁)
    (hl₂ : ∀ η, g₂ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₂) :
    strConcat (shoreKindCharts M) sort T₁ T₂ *
        ((g₁ * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) ⊗ₖ (g₂ * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) =
      concatMaps g₁ g₂ * (emptyIns (M := M) (sort := sort) (q := q))ᴴ *
        strConcatTo (shoreKindCharts M) sort [] [] [] rfl := by
  set ε := strConcat (shoreKindCharts M) sort T₁ T₂ with hε
  set w₂ := g₂ *ᵥ (shoreFamily M).frameUnit sort with hw₂
  -- the columns of `g₂` are the left actions on `w₂`
  have hcol₂ : ∀ b, (fun c => g₂ c b) = adjLeft (shoreFamily M) sort (Pi.single b 1) *ᵥ w₂ := by
    intro b
    have e := congrArg (fun A => A *ᵥ (shoreFamily M).frameUnit sort) (hl₂ (Pi.single b 1))
    simp only [← Matrix.mulVec_mulVec] at e
    rw [hw₂, ← e]
    funext c
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    simp only [listLeft_rowSum, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hcol₁ : ∀ a b, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) (Pi.single b 1) *ᵥ
      (fun c => g₁ c a) = ∑ z, (shoreFamily M).frameMul sort z (a, b) • fun c => g₁ c z := by
    intro a b
    have e := congrArg (fun A => A *ᵥ (Pi.single a 1 : G → ℂ)) (hr₁ (Pi.single b 1))
    simp only [← Matrix.mulVec_mulVec] at e
    have hg : ∀ (v : G → ℂ) (c), (g₁ *ᵥ v) c = ∑ z, v z * g₁ c z := fun v c => by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have hsingle : (fun c => g₁ c a) = g₁ *ᵥ (Pi.single a 1 : G → ℂ) := by
      funext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsingle, ← e, ← frameProd_eq_listRight, frameProd_single]
    funext c
    rw [hg, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  ext ⟨g, t⟩ ⟨⟨a, u⟩, ⟨b, u'⟩⟩
  have hL : (ε * ((g₁ * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) ⊗ₖ
      (g₂ * (emptyIns (M := M) (sort := sort) (q := q))ᴴ))) (g, t) ((a, u), (b, u')) =
      (ε *ᵥ fun p => g₁ p.1 a * g₂ p.2 b) (g, t) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, emptyIns,
      Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hL]
  have hv : (fun p : (G × strType q T₁) × (G × strType q T₂) => g₁ p.1 a * g₂ p.2 b) =
      ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ adjLeft (shoreFamily M) sort (Pi.single b 1)) *ᵥ
        (fun p => g₁ p.1 a * w₂ p.2) := by
    rw [kron_mulVec_prodVec _ _ (fun c => g₁ c a) w₂, Matrix.one_mulVec, ← hcol₂]
  rw [hv, Matrix.mulVec_mulVec, hε, strConcat_balance, ← Matrix.mulVec_mulVec,
    kron_mulVec_prodVec _ _ (fun c => g₁ c a) w₂, Matrix.one_mulVec, hcol₁]
  have hlin : (ε *ᵥ fun p : (G × strType q T₁) × (G × strType q T₂) =>
      (∑ z, (shoreFamily M).frameMul sort z (a, b) • fun c => g₁ c z) p.1 * w₂ p.2) =
      ∑ z, (shoreFamily M).frameMul sort z (a, b) • (ε *ᵥ fun p => g₁ p.1 z * w₂ p.2) := by
    rw [show (fun p : (G × strType q T₁) × (G × strType q T₂) =>
        (∑ z, (shoreFamily M).frameMul sort z (a, b) • fun c => g₁ c z) p.1 * w₂ p.2) =
        ∑ z, (shoreFamily M).frameMul sort z (a, b) • (fun p : (G × strType q T₁) × (G × strType q T₂) =>
          g₁ p.1 z * w₂ p.2) by
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hcm : ∀ z, (ε *ᵥ fun p : (G × strType q T₁) × (G × strType q T₂) => g₁ p.1 z * w₂ p.2) (g, t) =
      concatMaps g₁ g₂ (g, t) z := by
    intro z
    simp only [concatMaps, hε, hw₂, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hnil : ∀ (x : G) (u₀ : strType q []),
      strConcatTo (shoreKindCharts M) sort [] [] [] rfl (x, u₀) ((a, u), (b, u')) =
      (shoreFamily M).frameMul sort x (a, b) := by
    intro x u₀
    change strConcat (shoreKindCharts M) sort [] [] (x, u₀) ((a, u), (b, u')) = _
    rw [strConcat_eq_submatrix, Matrix.submatrix_apply, concatSplit_apply, adjRight_nil_apply]
    simp [Pi.single_apply, Subsingleton.elim _ u']
    rfl
  rw [hlin, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hcm]
  simp only [Matrix.mul_apply, emptyIns, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, hnil]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The product over `𝒩` of two maps passed unchanged is passed unchanged** (by (L1)). -/
theorem passes_concat (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y) {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ)
    (g₂ : Matrix (G × strType q T₂) G ℂ)
    (hl₁ : ∀ η, g₁ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₁)
    (hr₁ : ∀ η, g₁ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η * g₁)
    (hl₂ : ∀ η, g₂ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g₂)
    (h₁ : LiftPassesUnchanged Y T₁ g₁) (h₂ : LiftPassesUnchanged Y T₂ g₂) :
    LiftPassesUnchanged Y (T₁ ++ T₂) (concatMaps g₁ g₂) := by
  set e₀ := emptyIns (M := M) (sort := sort) (q := q) with he₀
  have a₁ := anchor_of_passes Y hR0 g₁ hl₁ h₁
  have a₂ := anchor_of_passes Y hR0 g₂ hl₂ h₂
  have hac := anchor_concat Y hL1 (g₁ * e₀ᴴ) (g₂ * e₀ᴴ) a₁ a₂
    (fun a => by rw [Matrix.mul_assoc, he₀, emptyIns_adjoint_adjRight, ← Matrix.mul_assoc, hr₁, Matrix.mul_assoc])
    (fun a => by rw [Matrix.mul_assoc, he₀, emptyIns_adjoint_adjLeft, ← Matrix.mul_assoc, hl₂, Matrix.mul_assoc])
  change anchorRule Y [] (T₁ ++ T₂) (strConcat (shoreKindCharts M) sort T₁ T₂ * ((g₁ * e₀ᴴ) ⊗ₖ (g₂ * e₀ᴴ)) *
    (strConcatTo (shoreKindCharts M) sort [] [] [] rfl)ᴴ) at hac
  have hp := passes_of_anchor_empty Y hR0 hac
  rwa [concat_kron_eq g₁ g₂ hr₁ hl₂, Matrix.mul_assoc _ (strConcatTo _ _ _ _ _ _),
    Matrix.mul_assoc _ (strConcatTo _ _ _ _ _ _ * _), strConcatTo_coisometry, Matrix.one_mul, Matrix.mul_assoc, emptyIns_iso, Matrix.mul_one] at hp

end Shores

end SymPlGH.Paper.Section15Steps
