module

public import SymPlGH.Paper.Section15StepsColumnsSquares

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.35 (7d) on the other side: the host of the mirror leg

The host of a shore (`ShoreSide`): the passage `c_Z = (1 ⊗ S)(σ ⊗ 1)` of the fine classes through the host `D ⊗ A`
(`sideHostPass`, the S-host matrix of the side) is an isometry, has the identity as a transparent vector and respects
the product of the host. At the mirror shore this is the host `Z' ⊆ End(V_(R,-1))` with the chart `G'`.

* `sideHostPass_isometry`, `sideHostPass_unit`, `sideHostPass_mul`: the passage of the host of a side;
* `host_algebraR`: **Lemma 15.35 on the other side**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Side

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q)

/-- **The passage of the fine classes through the host of a side**, `c_Z = (1 ⊗ S)(σ ⊗ 1)`. -/
abbrev sideHostPass : Matrix ((σ.S × Fin q) × σ.S) (σ.S × (σ.S × Fin q)) ℂ := sHostMatrix σ.r σ.sm

theorem sideHostPass_isometry : (sideHostPass σ)ᴴ * sideHostPass σ = 1 :=
  sHostMatrix_isometry _ _ σ.laws.r_iso σ.laws.s_iso

/-- The entries of `c_Z` are the products of the entries of `σ` and of `S`. -/
theorem sideHostPass_eq_successive : sideHostPass σ = successiveCarrierPassage σ.r σ.sm := by
  ext ⟨⟨a', y⟩, a⟩ ⟨d, ⟨l, z⟩⟩
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage σ.r σ.sm a d) (a', y)) (l, z)
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [sideHostPass, sHostMatrix, Matrix.of_apply, passageBlock]

/-- **The identity of the host is transparent for `c_Z`**: the unit `𝟙 ⊗ 𝟙` of `D ⊗ A`. -/
theorem sideHostPass_unit : Transparent (sideHostPass σ) (fun _ => 1) := by
  have hr := σ.laws.r_unitThrough
  have hs := σ.laws.s_unitThrough
  have er : ∀ e d (a' : σ.S), ∑ l, σ.r (a', e) (d, l) = if e = d then 1 else 0 := by
    intro e d a'
    have := congrFun (congrFun hr (a', e)) d
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  have es : ∀ a e (y : Fin q), ∑ z, σ.sm (y, a) (e, z) = if a = e then 1 else 0 := by
    intro a e y
    have := congrFun (congrFun hs (y, a)) e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  intro a d
  funext ⟨a', y⟩
  simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_prod_type, passageBlock, sideHostPass, sHostMatrix,
    Matrix.of_apply]
  have key : ∀ e, ∑ l, ∑ z, σ.r (a', e) (d, l) * σ.sm (y, a) (e, z) =
      (if e = d then 1 else 0) * (if a = e then 1 else 0) := by
    intro e; rw [← er e d a', ← es a e y, Finset.sum_mul_sum]
  have e1 : ∀ l, ∑ z, ∑ e, σ.r (a', e) (d, l) * σ.sm (y, a) (e, z) =
      ∑ e, ∑ z, σ.r (a', e) (d, l) * σ.sm (y, a) (e, z) :=
    fun l => Finset.sum_comm
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_comm, Finset.sum_congr rfl fun e _ => key e]
  by_cases h : a = d
  · subst h; simp
  · simp [h, Ne.symm h]

set_option maxHeartbeats 1000000 in
/-- **The passage of the host respects its product**: `c_Z (1 ⊗ m_Z) = (m_Z ⊗ 1) c_{Z ⊗ Z}`, `m_Z` the product
`(μ_D ⊗ μ_A)(1 ⊗ u ⊗ 1)` of the host. -/
theorem sideHostPass_mul :
    CommutesPass (successiveCarrierPassage (sideHostPass σ) (sideHostPass σ)) (sideHostPass σ)
      (Structure.openedMul (coordinateCopy (C := σ.S))ᴴ σ.u (coordinateCopy (C := Fin q))ᴴ) := by
  have L := σ.laws
  have hr : CommutesPass (successiveCarrierPassage σ.r σ.r) σ.r (coordinateCopy (C := σ.S))ᴴ := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat]
    have e := L.r_through
    simp only [Matrix.mul_assoc] at e ⊢
    exact e
  have hs : CommutesPass (successiveCarrierPassage σ.sm σ.sm) σ.sm (coordinateCopy (C := Fin q))ᴴ := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat]
    have e := L.s_through
    simp only [Matrix.mul_assoc] at e ⊢
    exact e
  have hu : CommutesPass (successiveCarrierPassage σ.sm σ.r) (successiveCarrierPassage σ.r σ.sm) σ.u := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat, Carrier.successiveCarrierPassage_eq_assocMat]
    have e := congrArg (fun T => Carrier.assocMat σ.S (Fin q) σ.S * T) L.braid
    simp only [Matrix.mul_assoc] at e ⊢
    rw [e, ← Matrix.mul_assoc (Carrier.assocMat σ.S (Fin q) σ.S), (assocMat_unitary).2, Matrix.one_mul]
  have c1 := (commutesPass_assoc σ.r σ.sm (successiveCarrierPassage σ.r σ.sm)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have c2 := (CommutesPass.passOne (cX := σ.r)).passKron (commutesPass_assoc σ.sm σ.r σ.sm)
  have c3 := (CommutesPass.passOne (cX := σ.r)).passKron
    (hu.passKron (CommutesPass.passOne (cX := σ.sm)))
  have c4 := (CommutesPass.passOne (cX := σ.r)).passKron ((commutesPass_assoc σ.r σ.sm σ.sm).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2)
  have c5 := commutesPass_assoc σ.r σ.r (successiveCarrierPassage σ.sm σ.sm)
  have c6 := hr.passKron hs
  have chain := ((((c1.passComp c2).passComp c3).passComp c4).passComp c5).passComp c6
  have heq : Structure.openedMul (coordinateCopy (C := σ.S))ᴴ σ.u (coordinateCopy (C := Fin q))ᴴ =
      ((coordinateCopy (C := σ.S))ᴴ ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) *
        (Carrier.assocMat σ.S σ.S (Fin q × Fin q) *
          (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (Carrier.assocMat σ.S (Fin q) (Fin q))ᴴ) *
            (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (σ.u ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
              (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ Carrier.assocMat (Fin q) σ.S (Fin q)) *
                (Carrier.assocMat σ.S (Fin q) (σ.S × Fin q))ᴴ)))) := by
    rw [Fine.openedMul_copy_eq_chain]
    rw [show ((coordinateCopy (C := σ.S))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (σ.S × σ.S) _ ℂ) ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) =
        (coordinateCopy (C := σ.S))ᴴ ⊗ₖ (coordinateCopy (C := Fin q))ᴴ by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  rw [sideHostPass_eq_successive, heq]
  exact chain

end Side

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The chart of the host of the mirror leg** `Z' ⊆ End(V_(R,-1))`: `G'`, an isometry from `D_R ⊗ A_L`. -/
abbrev hostZChartR (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (Fin q × Fin q) (pair.leftSupport × Fin q) ℂ :=
  outerChartL (core D.presentation)ᴴ (fineIncidence charts.left)

/-- **The passage `c_{Z'} = (1 ⊗ S')(σ' ⊗ 1)` of the fine classes of columns through the host of the mirror leg.** -/
abbrev hostZPassR (M : pair.ShoreMatrices C finite charts) :
    Matrix ((pair.leftSupport × Fin q) × pair.leftSupport) (pair.leftSupport × (pair.leftSupport × Fin q)) ℂ :=
  sHostMatrix (fineSelfR M) (transitS charts.left charts.leftForm M.hadamard.transpose)

/-- The chart of the host read on the corner in the coordinates of the conjugate masked source:
`K' = (Ū'_m ⊗ U'_m)^* G'`. -/
abbrev cornerSourceKR (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (pair.leftSupport × pair.leftSupport) (pair.leftSupport × Fin q) ℂ :=
  (cornerUR charts ⊗ₖ (cornerUR charts).map star)ᴴ * hostZChartR charts

include M in
/-- **Lemma 15.35 (7d) on the other side, the algebra and the passage.** The host `Z'` is the range of the isometry
`G'` in `End(V_(R,-1))`; it is closed under the product of matrices and contains the identity: the composition of two
matrices of `Z'` is `b^{-1/2}` times the image of their product in `D_R ⊗ A_L`, and the image of `𝟙` is `b^{1/2}`
times the identity. The passage `c_{Z'} = (1 ⊗ S')(σ' ⊗ 1)` is an isometry for which the identity is transparent and
which respects the product of the host. With the lists of `C_L` adjoined, `(V_(R,-1) V_(R,1))^p = p𝒩 ⊗ Z'`: in the
coordinates of `Z'` the projection of the string returning to `p` is `L_p ⊗ 1`. On the matrices of the corner wire, read
in the coordinates of `Ū'_m`, `c_{Z'}` is the conjugate of the passage through `End(Y)` made of the corner passage of
the transposed palette and its mate. -/
theorem host_algebraR (k : ℕ) (r : Fin k) :
    (hostZChartR charts)ᴴ * hostZChartR charts = 1 ∧
    hostZChartR charts * Structure.openedMul (coordinateCopy (C := pair.leftSupport))ᴴ M.rightSide.u
        (coordinateCopy (C := Fin q))ᴴ =
      (chartUnitScale (Fin q) pair.leftSupport)⁻¹ • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
            (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) *
        (hostZChartR charts ⊗ₖ hostZChartR charts)) ∧
    hostZChartR charts * onesCol (pair.leftSupport × Fin q) =
      chartUnitScale (Fin q) pair.leftSupport • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) ∧
    (hostZPassR M)ᴴ * hostZPassR M = 1 ∧
    Transparent (hostZPassR M) (fun _ => 1) ∧
    CommutesPass (successiveCarrierPassage (hostZPassR M) (hostZPassR M)) (hostZPassR M)
      (Structure.openedMul (coordinateCopy (C := pair.leftSupport))ᴴ M.rightSide.u (coordinateCopy (C := Fin q))ᴴ) ∧
    returnProj (OF) (listL k) (M.DR.tensor M.AL) (placeOne (OF) (listL k) r charts.left.referenceClass) =
      listLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) ⊗ₖ
        (1 : Matrix (pair.leftSupport × Fin q) _ ℂ) ∧
    ((cornerSourceKR charts ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * hostZPassR M *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (cornerSourceKR charts)ᴴ) =
        (reverseEndPassage (checkerboardMatePassage
          (charts.leftForm.chargedFineCrossing (star M.fieldRefL)))).map star) := by
  refine ⟨M.rightSide.chart_iso, M.rightSide.chart_mul, M.rightSide.chart_unit, sideHostPass_isometry M.rightSide,
    sideHostPass_unit M.rightSide, sideHostPass_mul M.rightSide, ?_, ?_⟩
  · rw [returnProj_place (listL k) (M.DR.tensor M.AL) r _ M.flipsL]
    congr 1
    refine (congrArg conjTranspose (M.hostR_point charts.left.referenceClass)).trans ?_
    split_ifs with h
    · exact conjTranspose_one
    · exact absurd rfl h
  · have h := M.X.transpose.hostCorner_eq_cable charts.left charts.leftForm
    simp only at h
    have hσ : (M.family.exchange true true).exchange = restrictProbePassage
        charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))) :=
      M.family_RR
    have h' := congrArg (Matrix.map · star) h
    simp only [starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose] at h'
    have e1 : cornerSourceKR charts = (charts.left.maskedSource.map star ⊗ₖ
        (charts.left.maskedSource.map star).map star)ᴴ *
        (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left)).map star := by
      rw [outerChartL_map_star _ _ (fineIncidence_real charts.left)]
      congr 2
    have e2 : hostZPassR M = (sHostMatrix (restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing M.fieldRefL))))
        (fourCycleS charts.left charts.leftForm M.hadamard.transpose)).map star := by
      rw [hostZPassR, fineSelfR, hσ]
      ext a b
      simp only [sHostMatrix, Matrix.map_apply, Matrix.of_apply, star_sum, star_mul', fourCycleS, star_star]
    rw [e1, e2]
    exact h'

end Corner

end SymPlGH.Paper.Section15Steps
