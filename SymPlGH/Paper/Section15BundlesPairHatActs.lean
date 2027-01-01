module

public import SymPlGH.Paper.Section15BundlesPairLegsNatural
public import SymPlGH.Paper.Section15StepsBundlesTailRight
public import SymPlGH.Paper.Section15StepsBundlesAppend
public import SymPlGH.Paper.Section15StepsBundlesLiftTau
public import SymPlGH.Paper.Section15StepsBothSidesListPass
public import SymPlGH.Paper.Section15StepsBundlesLongerRealisations
public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable
public import SymPlGH.Paper.Section15StepsBundlesBraidCharts

/-!
# Section 15.11, Lemma 15.57: the extension `1 ⊗ f` commutes with the actions of the longer list algebra

For a map `f : 𝒪 ⊗ T → 𝒪 ⊗ T'` commuting with the two actions of `𝒪` and a map of the carriers of the coarse codes
`𝒪 ⊗ T → 𝒪 ⊗ T'`, its extension `f̂ = 1 ⊗ f` to `(𝒪 ⊗ 𝒪) ⊗ T` (`pairHat`) commutes with the two actions of
`𝒪 ⊗ 𝒪`: at the elements constant on the second numbers the right action is that of `𝒪` through `𝒪 ⊗ T`
(`adjRight_appendedConst`), carried by the map of carriers; at the elements of the second numbers it is the right
action of `𝒪` beside the first numbers, conjugated by the passage of the further list through `T`
(`longOut_adjRight_tail`); the left actions are diagonal in the first numbers.

* `pairHat_eq`: `f̂` in the coordinates `𝒪 ⊗ (𝒪 ⊗ T)`;
* `pairHat_adjRight_appended`, `pairHat_adjRight_tail`, `pairHat_adjRight`: the right actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- **`f̂ = 1 ⊗ f` in the coordinates `𝒪 ⊗ (𝒪 ⊗ T)`.** -/
theorem pairHat_eq (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    pairHat σ f = ((1 : Matrix (F.Tup σ) (F.Tup σ) ℂ) ⊗ₖ f).submatrix (longMidEquiv F σ σ Y')
      (longMidEquiv F σ σ Y) := by
  ext ⟨p, y'⟩ ⟨p', y⟩
  simp only [pairHat, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longMidEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply]
  split_ifs <;> simp_all [CodeFamily.tupJoinEquiv]

/-- **At the elements constant on the second numbers, `f̂` commutes with the right action**, for a map of the
carriers of the coarse codes. -/
theorem pairHat_adjRight_appended {P : F.Carrier Y} {P' : F.Carrier Y'} (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ)
    (hc : CodeFamily.Carrier.Hom ((longTailCarrier F σ).tensor P) ((longTailCarrier F σ).tensor P') f)
    (e : F.Tup σ → ℂ) :
    pairHat σ f * adjRight F (CodeFamily.appendSort σ σ) P (F.appendedConst σ σ e) =
      adjRight F (CodeFamily.appendSort σ σ) P' (F.appendedConst σ σ e) * pairHat σ f := by
  rw [pairHat_eq, adjRight_appendedConst, adjRight_appendedConst, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, adjRight_carrierHom σ _ _ f hc e]

/-- **At the elements of the second numbers, `f̂` commutes with the right action**, for a map commuting with the right
action of `𝒪`. -/
theorem pairHat_adjRight_tail {P : F.Carrier Y} {P' : F.Carrier Y'} (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ)
    (hr : ∀ η, f * adjRight F σ P η = adjRight F σ P' η * f) (ρ : F.Tup σ → ℂ) :
    pairHat σ f * adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ ρ) =
      adjRight F (CodeFamily.appendSort σ σ) P' (tailVec F σ σ ρ) * pairHat σ f := by
  set Lo := longOut F σ σ P
  set Lo' := longOut F σ σ P'
  have hLo := longOut_unitary F σ σ P
  have hLo' := longOut_unitary F σ σ P'
  have hu := framePassage_unitary (F := F) (w := σ) P
  have hu' := framePassage_unitary (F := F) (w := σ) P'
  set X := F.framePassage P' σ * f * (F.framePassage P σ)ᴴ
  have hX : X * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F σ ρ) = ((1 : Matrix Y' Y' ℂ) ⊗ₖ listRight F σ ρ) * X := by
    have h := hr ρ
    rw [adjRight_eq_conj, adjRight_eq_conj] at h
    calc X * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F σ ρ)
        = F.framePassage P' σ * (f * ((F.framePassage P σ)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F σ ρ) *
            F.framePassage P σ)) * (F.framePassage P σ)ᴴ := by
          simp only [X, Matrix.mul_assoc]; rw [hu.1, Matrix.mul_one]
      _ = F.framePassage P' σ * ((F.framePassage P' σ)ᴴ * ((1 : Matrix Y' Y' ℂ) ⊗ₖ listRight F σ ρ) *
            F.framePassage P' σ * f) * (F.framePassage P σ)ᴴ := by rw [h]
      _ = _ := by
          simp only [X, ← Matrix.mul_assoc]; rw [hu'.1, Matrix.one_mul]
  have hconj : Lo' * pairHat σ f * Loᴴ =
      ((1 : Matrix (F.Tup σ) (F.Tup σ) ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [pairHat_eq]
    simp only [Lo, Lo', longOut, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, X]
  have hR : ∀ {Z : Type} [Fintype Z] [DecidableEq Z],
      ((1 : Matrix (F.Tup σ × Z) (F.Tup σ × Z) ℂ) ⊗ₖ listRight F σ ρ) =
        ((1 : Matrix (F.Tup σ) (F.Tup σ) ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ listRight F σ ρ)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    intro Z _ _
    ext ⟨⟨a, z⟩, r⟩ ⟨⟨a', z'⟩, r'⟩
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Prod.ext_iff]
    by_cases ha : a = a' <;> by_cases hz : z = z' <;> simp [ha, hz]
  have hcomm : (Lo' * pairHat σ f * Loᴴ) * ((1 : Matrix (F.Tup σ × Y) (F.Tup σ × Y) ℂ) ⊗ₖ listRight F σ ρ) =
      ((1 : Matrix (F.Tup σ × Y') (F.Tup σ × Y') ℂ) ⊗ₖ listRight F σ ρ) * (Lo' * pairHat σ f * Loᴴ) := by
    rw [hconj, hR, hR, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hX]
  have hA := longOut_adjRight_tail F σ σ P ρ
  have hA' := longOut_adjRight_tail F σ σ P' ρ
  have eA : adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ ρ) =
      Loᴴ * ((1 : Matrix (F.Tup σ × Y) (F.Tup σ × Y) ℂ) ⊗ₖ listRight F σ ρ) * Lo := by
    rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc, hLo.2, Matrix.one_mul]
  have eA' : adjRight F (CodeFamily.appendSort σ σ) P' (tailVec F σ σ ρ) =
      Lo'ᴴ * ((1 : Matrix (F.Tup σ × Y') (F.Tup σ × Y') ℂ) ⊗ₖ listRight F σ ρ) * Lo' := by
    rw [Matrix.mul_assoc, ← hA', ← Matrix.mul_assoc, hLo'.2, Matrix.one_mul]
  rw [eA, eA']
  calc pairHat σ f * (Loᴴ * ((1 : Matrix (F.Tup σ × Y) (F.Tup σ × Y) ℂ) ⊗ₖ listRight F σ ρ) * Lo)
      = Lo'ᴴ * ((Lo' * pairHat σ f * Loᴴ) * ((1 : Matrix (F.Tup σ × Y) (F.Tup σ × Y) ℂ) ⊗ₖ listRight F σ ρ)) *
          Lo := by
        simp only [← Matrix.mul_assoc]; rw [hLo'.2, Matrix.one_mul]
    _ = Lo'ᴴ * (((1 : Matrix (F.Tup σ × Y') (F.Tup σ × Y') ℂ) ⊗ₖ listRight F σ ρ) * (Lo' * pairHat σ f * Loᴴ)) *
          Lo := by rw [hcomm]
    _ = _ := by
        simp only [Matrix.mul_assoc]; rw [hLo.2, Matrix.mul_one]

/-- **`f̂` commutes with the right action of `𝒪 ⊗ 𝒪`**, for a map commuting with the right action of `𝒪` and a map of
the carriers of the coarse codes. -/
theorem pairHat_adjRight {P : F.Carrier Y} {P' : F.Carrier Y'} (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ)
    (hc : CodeFamily.Carrier.Hom ((longTailCarrier F σ).tensor P) ((longTailCarrier F σ).tensor P') f)
    (hr : ∀ η, f * adjRight F σ P η = adjRight F σ P' η * f) (η : F.Tup (CodeFamily.appendSort σ σ) → ℂ) :
    pairHat σ f * adjRight F (CodeFamily.appendSort σ σ) P η =
      adjRight F (CodeFamily.appendSort σ σ) P' η * pairHat σ f :=
  intertwine_right_of_gen F σ σ _ _ (isRightActionOf_adjRight (sort := CodeFamily.appendSort σ σ) P)
    (isRightActionOf_adjRight (sort := CodeFamily.appendSort σ σ) P') _
    (fun e => pairHat_adjRight_appended σ f hc e) (fun ρ => pairHat_adjRight_tail σ f hr ρ) η

section Left

variable (hM : MixedLiteral F)

/-- **The left action of an element constant on the second numbers**, in the coordinates `𝒪 ⊗ (𝒪 ⊗ T)`. -/
theorem adjLeft_appendedConst_mid (e : F.Tup bundleSort → ℂ) :
    (adjLeft (Y := Y) F (CodeFamily.appendSort bundleSort bundleSort) (F.appendedConst bundleSort bundleSort e)).submatrix
        (longMidEquiv F bundleSort bundleSort Y).symm (longMidEquiv F bundleSort bundleSort Y).symm =
      listLeft F bundleSort e ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) := by
  ext ⟨z, zt, y⟩ ⟨x, xt, y'⟩
  simp only [submatrix_apply, longMidEquiv, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply,
    CodeFamily.tupJoinEquiv_apply, adjLeft, listLeft, kroneckerMap_apply, Matrix.one_apply,
    F.leftMulM_appendedConst bundleSort bundleSort, Prod.ext_iff]
  by_cases h1 : zt = xt <;> by_cases h2 : y = y' <;> simp [h1, h2]

include hM in
/-- **The left action of an element of the second numbers**, in the coordinates `𝒪 ⊗ (𝒪 ⊗ T)`, at the copying
product: diagonal in the second numbers, crossing the first. -/
theorem adjLeft_tailVec_mid (ρ : F.Tup bundleSort → ℂ) (z x zt xt : F.Tup bundleSort) (y y' : Y) :
    (adjLeft (Y := Y) F (CodeFamily.appendSort bundleSort bundleSort) (tailVec F bundleSort bundleSort ρ)).submatrix
        (longMidEquiv F bundleSort bundleSort Y).symm (longMidEquiv F bundleSort bundleSort Y).symm
        (z, zt, y) (x, xt, y') =
      (if y = y' then 1 else 0) * (if xt = zt then 1 else 0) *
        ∑ bt, F.tailCross bundleSort bundleSort z x zt bt * ρ bt := by
  simp only [submatrix_apply, longMidEquiv, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply,
    CodeFamily.tupJoinEquiv_apply]
  rw [adjLeft_tailVec_join_apply]
  simp only [frameMul_bundleSort hM]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bt _ => ?_
  rw [Finset.sum_eq_single zt (fun A _ hA => by simp [hA]) (by simp)]
  by_cases h : xt = zt <;> simp [h]

include hM in
/-- **`f̂` commutes with the left action of `𝒪 ⊗ 𝒪`**, for a map commuting with the left action of `𝒪`. -/
theorem pairHat_adjLeft (f : Matrix (F.Tup bundleSort × Y') (F.Tup bundleSort × Y) ℂ)
    (hl : ∀ η, f * adjLeft F bundleSort η = adjLeft F bundleSort η * f)
    (η : F.Tup (CodeFamily.appendSort bundleSort bundleSort) → ℂ) :
    pairHat bundleSort f * adjLeft F (CodeFamily.appendSort bundleSort bundleSort) η =
      adjLeft F (CodeFamily.appendSort bundleSort bundleSort) η * pairHat bundleSort f := by
  have hd : ∀ φ : F.Tup bundleSort → ℂ, ∀ zt xt y y',
      f (zt, y) (xt, y') * φ xt = φ zt * f (zt, y) (xt, y') := by
    intro φ zt xt y y'
    have h := congrFun (congrFun (hl φ) (zt, y)) (xt, y')
    simp only [adjLeft, listLeft, leftMulM_bundleSort hM, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply] at h
    simpa [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite, mul_comm] using h
  have key : ∀ (A : Matrix (F.Tup (CodeFamily.appendSort bundleSort bundleSort) × Y)
      (F.Tup (CodeFamily.appendSort bundleSort bundleSort) × Y) ℂ)
      (A' : Matrix (F.Tup (CodeFamily.appendSort bundleSort bundleSort) × Y')
        (F.Tup (CodeFamily.appendSort bundleSort bundleSort) × Y') ℂ),
      ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ f) *
          A.submatrix (longMidEquiv F bundleSort bundleSort Y).symm (longMidEquiv F bundleSort bundleSort Y).symm =
        A'.submatrix (longMidEquiv F bundleSort bundleSort Y').symm (longMidEquiv F bundleSort bundleSort Y').symm *
          ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ f) →
      pairHat bundleSort f * A = A' * pairHat bundleSort f := by
    intro A A' h
    have h2 := congrArg (fun Z => Z.submatrix (longMidEquiv F bundleSort bundleSort Y')
      (longMidEquiv F bundleSort bundleSort Y)) h
    simp only at h2
    rw [← Matrix.submatrix_mul_equiv _ _ _ (longMidEquiv F bundleSort bundleSort Y),
      ← Matrix.submatrix_mul_equiv _ _ _ (longMidEquiv F bundleSort bundleSort Y')] at h2
    simpa [pairHat_eq, Matrix.submatrix_submatrix] using h2
  refine intertwine_left_of_gen F bundleSort bundleSort _ _ isLeftActionOf_adjLeft isLeftActionOf_adjLeft _
    (fun e => key _ _ ?_) (fun ρ => key _ _ ?_) η
  · rw [adjLeft_appendedConst_mid, adjLeft_appendedConst_mid, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · ext ⟨z, zt, y⟩ ⟨x, xt, y'⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [adjLeft_tailVec_mid hM, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact hd (fun bt' => ∑ bt, F.tailCross bundleSort bundleSort z x bt' bt * ρ bt) zt xt y y'

end Left

section Charts

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

open WordChart in
/-- **`f̂ = 1 ⊗ f` is realisable** when `f` is: the identity of the list wire beside `f`, regrouped. -/
theorem pairHat_realisable (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) {T T' : List Bool}
    {f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ}
    (hf : (shoreKindCharts M).Realisable bundleSort T T' f) :
    (shoreKindCharts M).Realisable (CodeFamily.appendSort bundleSort bundleSort) T T' (pairHat bundleSort f) := by
  have hLc := listChart_wire (M := M) xfer positive bundleSort
  have h1 := hLc.tensor hf
  have hA := Realisable.assocR hLc hLc (legString_wire (M := M) C positive T)
  have hB := Realisable.assocL hLc hLc (legString_wire (M := M) C positive T')
  have h2 := ((hA.comp h1).comp hB).reindex_in
    (((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm.prodCongr (Equiv.refl (strType q T)))
  have h3 := h2.reindex_out
    (((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm.prodCongr (Equiv.refl (strType q T')))
  unfold KindCharts.Realisable
  rw [← listChart_appendSort]
  have hc : ∀ T₀ : List Bool, ((((shoreKindCharts M).listChart bundleSort).tensor
      ((shoreKindCharts M).listChart bundleSort)).reindex
        ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm).tensor ((shoreKindCharts M).legString T₀) =
      ((((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).listChart bundleSort)).tensor
        ((shoreKindCharts M).legString T₀)).reindex
        (((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm.prodCongr (Equiv.refl (strType q T₀))) :=
    fun _ => rfl
  rw [hc, hc]
  refine Realisable.of_eq h3 ?_
  ext ⟨p, y'⟩ ⟨p', y⟩
  simp only [pairHat, Matrix.of_apply, submatrix_apply, coordRelabel, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.ext_iff]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', CodeFamily.tupJoinEquiv]

end Charts

section Acts

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

/-- **`f̂ = 1 ⊗ f` commutes with the two actions of `𝒪 ⊗ 𝒪`**, for a map commuting with the two actions of `𝒪` and a
map of the carriers of the coarse codes `𝒪 ⊗ T → 𝒪 ⊗ T'`. -/
theorem pairHat_actsCommute (hM : MixedLiteral (shoreFamily M)) {T T' : List Bool}
    {f : Matrix ((shoreFamily M).Tup bundleSort × strType q T') ((shoreFamily M).Tup bundleSort × strType q T) ℂ}
    (hf : ActsCommute M bundleSort T T' f)
    (hc : CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T))
      ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T')) f) :
    ActsCommute M (CodeFamily.appendSort bundleSort bundleSort) T T' (pairHat bundleSort f) := fun η =>
  ⟨pairHat_adjLeft hM f (fun η' => (hf η').1) η,
    pairHat_adjRight bundleSort f hc (fun η' => (hf η').2) η⟩

end Acts

end SymPlGH.Paper.Section15Steps
