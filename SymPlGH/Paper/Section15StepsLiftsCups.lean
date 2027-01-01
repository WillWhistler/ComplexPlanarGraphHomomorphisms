module

public import SymPlGH.Paper.Section15StepsLiftsSeedPass

/-!
# Section 15.11, Lemma 15.45 (10a): the lift passes the cups of a leg and their caps

* `passes_smul`: a map passed unchanged is passed unchanged after a scalar;
* `passes_of_anchor_empty`: a map `f : 𝒩 ⊗ ∅ → 𝒩 ⊗ T` that the passages respect is passed unchanged, read on
  `𝒩`.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **A scalar multiple of a map passed unchanged is passed unchanged.** -/
theorem passes_smul (Y : PlaceLift (pc := pc) Xo cX) {T : List Bool}
    {g : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort) ℂ}
    (hg : LiftPassesUnchanged Y T g) (c : ℂ) : LiftPassesUnchanged Y T (c • g) := by
  unfold LiftPassesUnchanged at hg ⊢
  simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
  rw [hg]

/-- **A map out of `𝒩 ⊗ ∅` that the passages respect is passed unchanged**, read on `𝒩`:
from `R_{X,T} (1 ⊗ f) = (f ⊗ 1) R_{X,∅}` and `R_{X,∅}` the identification. -/
theorem passes_of_anchor_empty (Y : PlaceLift (pc := pc) Xo cX) (hR0 : liftPassage_empty_statement Y)
    {T : List Bool} {f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
      (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ} (hf : anchorRule Y [] T f) :
    LiftPassesUnchanged Y T (f * emptyIns (M := M) (sort := sort) (q := q)) := by
  unfold LiftPassesUnchanged
  have h0 : Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
      (Matrix.of fun (p : Y.Λ.L × CodeFamily.Tup (shoreFamily M) sort) (x : Y.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l *
        (Matrix.of fun (p : CodeFamily.Tup (shoreFamily M) sort × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0) :=
    hR0
  have hf' : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R [] := hf
  rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (f * emptyIns (M := M) (sort := sort) (q := q)) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    show (f * emptyIns (M := M) (sort := sort) (q := q)) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
      (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc (Y.R T), hf', Matrix.mul_assoc _ (Y.R []), Matrix.mul_assoc _ _ (Matrix.of _), h0]
  simp only [Matrix.mul_assoc]

section Rows

variable {F : CodeFamily Bool} {N' : ℕ} (sort' : Fin N' → Bool) {L : Type} [Fintype L] [DecidableEq L]

theorem listRight_rowSum (η : F.Tup sort' → ℂ) (z : F.Tup sort') : ∑ g', listRight F sort' η z g' = η z := by
  simp only [listRight, rightMulM, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem listLeft_rowSum (η : F.Tup sort' → ℂ) (z : F.Tup sort') : ∑ g', listLeft F sort' η z g' = η z := by
  simp only [listLeft, leftMulM, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_mul_unit sort', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `R_η 𝟙 = η = L_η 𝟙`, beside a wire. -/
theorem listRight_onesFirst (η : F.Tup sort' → ℂ) :
    (listRight F sort' η ⊗ₖ (1 : Matrix L L ℂ)) * onesFirst (F := F) (L := L) sort' =
      (listLeft F sort' η ⊗ₖ (1 : Matrix L L ℂ)) * onesFirst (F := F) (L := L) sort' := by
  ext ⟨z, x⟩ x'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onesFirst, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hx : x = x'
  · simp only [hx, ite_true]; rw [listRight_rowSum, listLeft_rowSum]
  · simp [hx]

end Rows

/-- **The lift passes the multiplication by `p_c` unchanged**, from `𝒩` to `𝒩 ⊗ ∅`: by `R_{X,∅}` and the
first statement of Lemma 15.45 for `p_c`. -/
theorem passes_cut_empty (Y : PlaceLift (pc := pc) Xo cX) (hR0 : liftPassage_empty_statement Y)
    (hpl : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (hcen : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) :
    LiftPassesUnchanged Y [] (emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc) := by
  have hLR := listLeft_eq_listRight_of_central sort pc hcen
  obtain ⟨hRR, -, -, -, -⟩ := Y.isPass []
  have hRB : Y.R [] * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q []) (shoreFamily M) sort) = Y.R [] :=
    mul_balance_of_gram _ _ hRR (balanceWith_idem Y.Λ.bim.isRightActionOf isLeftActionOf_adjLeft)
  have hι : emptyIns (M := M) (sort := sort) (q := q) * listLeft (shoreFamily M) sort pc =
      adjLeft (Y := strType q []) (shoreFamily M) sort pc * emptyIns (M := M) (sort := sort) (q := q) :=
    insertVec_adjLeft sort (fun _ => (1 : ℂ)) pc
  have h0 : Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
      onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort =
      (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort :=
    hR0
  have hbal := balanceWith_balance Y.Λ.bim.isRightActionOf
    (isLeftActionOf_adjLeft (Y := strType q []) (F := shoreFamily M) (sort := sort)) pc
  have hbal2 := balanceWith_balance isRightActionOf_listRight Y.Λ.bim.isLeftActionOf pc (F := shoreFamily M)
  have hcl := balanceWith_commute_left (rX := listRight (shoreFamily M) sort) (lX' := Y.Λ.bim.l)
    (fun η' => listLeft_listRight_comm (shoreFamily M) sort pc η')
  -- the left side
  have hL : Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q) *
      listRight (shoreFamily M) sort pc)) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort =
      (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort *
        Y.Λ.bim.r pc := by
    have hcomm : (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
          (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
    calc Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q) *
          listRight (shoreFamily M) sort pc)) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort
        = Y.R [] * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q []) (shoreFamily M) sort) *
          (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjLeft (Y := strType q []) (shoreFamily M) sort pc) *
            (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
              onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort)) := by
          rw [hRB, ← hLR, hι, show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (adjLeft (Y := strType q []) (shoreFamily M) sort pc *
              emptyIns (M := M) (sort := sort) (q := q)) =
              ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjLeft (Y := strType q []) (shoreFamily M) sort pc) *
                ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
          simp only [Matrix.mul_assoc]
      _ = Y.R [] * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q []) (shoreFamily M) sort) *
          (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
            (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ))) *
          (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
            onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort) := by
          rw [hbal]; simp only [Matrix.mul_assoc]
      _ = Y.R [] * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
            (onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort * Y.Λ.bim.r pc)) := by
          rw [← Matrix.mul_assoc (Y.R []), hRB, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.Λ.bim.r pc ⊗ₖ _), hcomm,
            Matrix.mul_assoc, kron_one_onesSecond]
      _ = _ := by rw [← h0]; simp only [Matrix.mul_assoc]
  -- the right side
  have hR : ((emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
      balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort =
      (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort *
        Y.Λ.bim.r pc := by
    rw [← hLR, show (emptyIns (M := M) (sort := sort) (q := q) * listLeft (shoreFamily M) sort pc) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) =
        (emptyIns (M := M) (sort := sort) (q := q) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc _ (listLeft _ _ _ ⊗ₖ _), hcl, Matrix.mul_assoc, Matrix.mul_assoc, ← listRight_onesFirst,
      ← Matrix.mul_assoc (balanceWith _ _ _), hbal2, Matrix.mul_assoc, kron_one_onesFirst, hpl]
    simp only [Matrix.mul_assoc]
  unfold LiftPassesUnchanged
  exact hL.trans hR.symm

/-- **The anchor rule for a map onto `𝒩 ⊗ ∅` that carries a map passed unchanged to a nonzero multiple of the
multiplication by `p_c`** (Lemma 15.45, proof of (15.cuppass)): the passages respect `f`, and the lift
passes `f^* : 𝒩 → 𝒩 ⊗ T` unchanged. -/
theorem lift_anchor_cut (Y : PlaceLift (pc := pc) Xo cX) (hL5 : rule_L5 Y) (hR0 : liftPassage_empty_statement Y)
    (hpl : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
    (hcen : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) {T : List Bool}
    (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q []) (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)
    (g : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hfR : (shoreKindCharts M).Realisable sort T [] f) (hfA : ActsCommute M sort T [] f)
    (hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g)
    (hgR : ∀ η, g * listRight (shoreFamily M) sort η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g)
    (c : ℂ) (hc : c ≠ 0)
    (hfg : f * g = c • (emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc))
    (h0 : emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort pc ≠ 0)
    (hg : LiftPassesUnchanged Y T g) :
    anchorRule Y T [] f ∧ LiftPassesUnchanged Y T (fᴴ * emptyIns (M := M) (sort := sort) (q := q)) := by
  have h5 := hL5 T [] f g hfR hfA hgL hgR (by rw [hfg]; exact smul_ne_zero hc h0) hg
    (by rw [hfg]; exact passes_smul Y (passes_cut_empty Y hR0 hpl hcen) c)
  exact ⟨h5.1, passes_of_anchor_empty Y hR0 h5.2⟩

end SymPlGH.Paper.Section15Steps
