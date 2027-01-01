module

public import SymPlGH.Paper.Section15StepsBothSidesRowsContraction
public import SymPlGH.Paper.Section15StepsBothSidesColumns

/-!
# Section 15.11, Lemma 15.42 (8a) for the passages of the fine classes of columns, from the passages at one number

The mirror of the rows: stripped of the single list coordinate of the coarse classes of rows, the contraction is
`B_L cap (B_L ⊗ B_L)` on the strings; with the lists of any sort passed by `ρ'` and the cuts by the place absorbing the
blocks, (8a) for the edge-carried passages at one number gives (8a) for `c_R`.

* `strip_capConcatC`, `colsPass_capConcat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section OneC

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "p1" => p1C M

theorem adjLeft_p1C_ins (X : Type) [Fintype X] [DecidableEq X] :
    adjLeft (Y := X) (shoreFamily M) (listL 1) p1 * listPlaceInsC M X = listPlaceInsC M X := by
  ext ⟨z, x⟩ x'
  rw [adjLeft, listLeft_pRColumn M 1 0, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, listPlaceInsC, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [p1C_apply M z]
  by_cases h : z = refTupC M
  · have h0 := (refTupC_iff M z).2 h
    simp [h, h0]
  · simp [h]

theorem adjRight_p1C_ins (T : List Bool) :
    adjRight (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) p1 * listPlaceInsC M (strType q T) =
      listPlaceInsC M (strType q T) * refBlockL M T := by
  have hR := returning_oneC M T
  have hJ := listPlaceInsC_iso M (strType q T)
  calc adjRight (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) p1 * listPlaceInsC M (strType q T)
      = adjRight (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) p1 *
          (adjLeft (shoreFamily M) (listL 1) p1 * listPlaceInsC M (strType q T)) := by rw [adjLeft_p1C_ins]
    _ = returning (shoreKindCharts M) (listL 1) p1 T * listPlaceInsC M (strType q T) := by
        rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm]; rfl
    _ = _ := by rw [hR, Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- **The concatenation at one number of rows**, on the strings: `ε (J ⊗ J) = J (B_R ⊗ 1)`. -/
theorem concatGen_one_insC (T : List Bool) (Y : Type) [Fintype Y] [DecidableEq Y] :
    concatGen (listL 1) ((shoreKindCharts M).strCarrier T) (Y := Y) *
        (listPlaceInsC M (strType q T) ⊗ₖ listPlaceInsC M Y) =
      listPlaceInsC M (strType q T × Y) * (refBlockL M T ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hA := adjRight_p1C_ins M T
  have hs : (Pi.single (refTupC M) 1 : ListTupC M 1 → ℂ) = p1 := by
    funext z; rw [p1C_apply M, Pi.single_apply]
  ext ⟨g, x, y⟩ ⟨s, s'⟩
  have e := congrFun (congrFun hA (g, x)) s
  rw [concatGen_eq_submatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, genSplit, concatSplitGen,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, kroneckerMap_apply, listPlaceInsC, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply, Matrix.one_apply] at e ⊢
  by_cases hy : y = s'
  · subst hy
    have hr : ∀ x₁, ∑ x₂, adjRight (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) (Pi.single x₂ 1)
        (g, x) (x₁, s) * (p1 x₁ * p1 x₂) =
        adjRight (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) p1 (g, x) (x₁, s) * p1 x₁ := by
      intro x₁
      rw [Finset.sum_eq_single (refTupC M)]
      · rw [hs, p1C_apply M (refTupC M), if_pos rfl, mul_one]
      · intro x₂ _ hx; rw [p1C_apply M x₂, if_neg hx]; simp
      · simp
    simp only [if_true, hr, e]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hx; simp [Ne.symm hx]
    · simp
  · simp [hy]

end Corner

end OneC


section ColsAssembly

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfinC : FinitePowerRays (transportedProjection (Corner.transferAmbPassC M 1) (Corner.transferRangeProjC M 1 0)))

namespace Corner

local notation "p1" => p1C M

theorem kron_one_listPlaceInsC {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Cm : Matrix Y X ℂ) :
    ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ Cm) * listPlaceInsC M X = listPlaceInsC M Y * Cm := by
  ext ⟨z, y⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, listPlaceInsC, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The contraction at one number of rows, stripped of the list coordinate**: `Θ_U ε (Θ^* ⊗ Θ^*) = B_U cap (B ⊗ B)`. -/
theorem strip_capConcatC (S₁ S₂ U : List Bool) (h : S₁ ++ S₂ = U) :
    stripThetaC M U * capConcatTo M (shoreKindCharts M) (listL 1) p1 S₁ S₂ U h *
        ((stripThetaC M (S₁ ++ [false]))ᴴ ⊗ₖ (stripThetaC M (true :: S₂))ᴴ) =
      refBlockL M U * ((capCore (q := q) S₁ S₂ U h * appendCore (q := q) (S₁ ++ [false]) (true :: S₂)
        (S₁ ++ (false :: true :: S₂)) (append_cap_junction S₁ S₂) :
          Matrix (strType q U) (strType q (S₁ ++ [false]) × strType q (true :: S₂)) ℂ) *
        (refBlockL M (S₁ ++ [false]) ⊗ₖ refBlockL M (true :: S₂))) := by
  set X := S₁ ++ [false]
  set Y := true :: S₂
  set W := S₁ ++ (false :: true :: S₂)
  have iX := listPlaceInsC_iso M (strType q X)
  have iY := listPlaceInsC_iso M (strType q Y)
  have iU := listPlaceInsC_iso M (strType q U)
  have rX : returning (shoreKindCharts M) (listL 1) p1 X * ((listPlaceInsC M (strType q X)) * refBlockL M X) = (listPlaceInsC M (strType q X)) * refBlockL M X := by
    rw [returning_oneC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceInsC M (strType q X))ᴴ, iX, Matrix.one_mul, refBlockL_idem]
  have rY : returning (shoreKindCharts M) (listL 1) p1 Y * ((listPlaceInsC M (strType q Y)) * refBlockL M Y) = (listPlaceInsC M (strType q Y)) * refBlockL M Y := by
    rw [returning_oneC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceInsC M (strType q Y))ᴴ, iY, Matrix.one_mul, refBlockL_idem]
  have rU : (listPlaceInsC M (strType q U))ᴴ * returning (shoreKindCharts M) (listL 1) p1 U * (listPlaceInsC M (strType q U)) = refBlockL M U := by
    rw [returning_oneC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iU, Matrix.one_mul, Matrix.mul_assoc, iU,
      Matrix.mul_one]
  have hc := concatGen_one_insC M X (strType q Y)
  have hcap := kron_one_listPlaceInsC M (capCore (q := q) S₁ S₂ U h)
  have happ := kron_one_listPlaceInsC M (appendCore (q := q) X Y W (append_cap_junction S₁ S₂))
  have eT : ∀ T : List Bool, (stripThetaC M T)ᴴ = listPlaceInsC M (strType q T) * refBlockL M T := fun T => by
    rw [stripThetaC, conjTranspose_mul, conjTranspose_conjTranspose, refBlockL_herm]
  have hB : (refBlockL M X ⊗ₖ (1 : Matrix (strType q Y) (strType q Y) ℂ)) * (refBlockL M X ⊗ₖ refBlockL M Y) =
      refBlockL M X ⊗ₖ refBlockL M Y := by
    rw [← mul_kronecker_mul, refBlockL_idem, Matrix.one_mul]
  unfold capConcatTo
  rw [capJunction_eq_kron, strConcatTo_eq_appendCore, eT, eT, stripThetaC]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, rX, rY, mul_kronecker_mul, ← Matrix.mul_assoc (concatGen _ _), hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ appendCore X Y W _), happ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ capCore S₁ S₂ U h), hcap, Matrix.mul_assoc,
    ← Matrix.mul_assoc (returning _ _ _ U)]
  rw [returning_oneC M U]
  simp only [Matrix.mul_assoc]
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q U) Z ℂ),
      (listPlaceInsC M (strType q U))ᴴ * (listPlaceInsC M (strType q U) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iU, Matrix.one_mul]
  rw [kJ, ← Matrix.mul_assoc (refBlockL M U), refBlockL_idem, hB, kJ]


include xfer roots conj keep positive d hfinC in
/-- **(8a) for the passages of the fine classes of columns**, at every place of a list of any sort, from (8a) for the
passages at one number of the coarse classes of rows, carried by the edge. -/
theorem colsPass_capConcat
    (h₁ : CapConcatPasses M (shoreKindCharts M) (listL 1) p1 (colCut M))
    {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    CapConcatPasses M (shoreKindCharts M) sort pc (colsPass M sort pc) := by
  intro S₁ S₂ U h hS₁ hS₂
  set X := S₁ ++ [false]
  set Y := true :: S₂
  have hon : ∀ T, PassageOnRange (returning (shoreKindCharts M) (listL 1) p1 T) (colCut M T) :=
    fun T => (colCut_laws M hfinC T).1
  have hR1 : returning (shoreKindCharts M) (listL 1) p1 U * capConcatTo M (shoreKindCharts M) (listL 1) p1 S₁ S₂ U h =
      capConcatTo M (shoreKindCharts M) (listL 1) p1 S₁ S₂ U h := by
    unfold capConcatTo
    simp only [← Matrix.mul_assoc]
    rw [(stripThetaC_data M U).E_idem]
  have hk := (passesHostMap_iff_commutesPass _ _ _ _).1 (h₁ S₁ S₂ U h hS₁ hS₂)
  have hs := commutesPass_succ_theta (stripThetaC_data M X) (stripThetaC_data M Y) (stripThetaC_data M U)
    (hon X).commutesPass_proj (hon Y).commutesPass_proj hR1 hk
  rw [strip_capConcatC] at hs
  set fs := refBlockL M U * ((capCore (q := q) S₁ S₂ U h * appendCore (q := q) X Y (S₁ ++ (false :: true :: S₂))
    (append_cap_junction S₁ S₂) : Matrix (strType q U) (strType q X × strType q Y) ℂ) *
    (refBlockL M X ⊗ₖ refBlockL M Y)) with hfs
  have hc := concatGen_commutes sort M.DR ((shoreKindCharts M).strCarrier X) (stripPassC M X)
    (stripPassC_hom M xfer roots conj keep positive d hfinC X) (stripPassC M Y)
  have h0 := hc.passComp ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DR)).passKron hs)
  have hRX := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc X
  have hRY := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc Y
  have hRU := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc U
  have h0' := ((hRX.passKron hRY).passComp h0).passComp hRU
  have hf0 : returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
        (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y))) =
      returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
        (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y)) := by
    rw [← Matrix.mul_assoc, returning_idem' M hpc U]
  have hr := commutesPass_succ_theta (colsTheta_data M sort hpc X) (colsTheta_data M sort hpc Y)
    (colsTheta_data M sort hpc U) hRX hRY hf0 h0'
  rw [passesHostMap_iff_commutesPass]
  have hBX : Carrier.Hom ((shoreKindCharts M).strCarrier X) ((shoreKindCharts M).strCarrier X) (refBlockL M X) :=
    fun s a b => refBlockL_comm M X s a b
  have hKC := concatGen_kron_comm sort ((shoreKindCharts M).strCarrier X) (refBlockL M X) hBX (refBlockL M Y)
  have lX : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M X) *
      returning (shoreKindCharts M) sort pc X = returning (shoreKindCharts M) sort pc X := by
    have e := congrArg conjTranspose (returning_refBlockL M hpc X)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlockL_herm, returning_herm M hpc] at e
  have lY : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M Y) *
      returning (shoreKindCharts M) sort pc Y = returning (shoreKindCharts M) sort pc Y := by
    have e := congrArg conjTranspose (returning_refBlockL M hpc Y)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlockL_herm, returning_herm M hpc] at e
  have e : capConcatTo M (shoreKindCharts M) sort pc S₁ S₂ U h =
      returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
        ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
          concatGen sort ((shoreKindCharts M).strCarrier X) (Y := strType q Y)) *
          (returning (shoreKindCharts M) sort pc X ⊗ₖ returning (shoreKindCharts M) sort pc Y))) *
        ((returning (shoreKindCharts M) sort pc X)ᴴ ⊗ₖ (returning (shoreKindCharts M) sort pc Y)ᴴ) := by
    rw [returning_herm M hpc X, returning_herm M hpc Y, ← Matrix.mul_assoc, returning_idem' M hpc U]
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, returning_idem' M hpc X, returning_idem' M hpc Y, hfs, ← oneKron_mul_oneKron,
      ← oneKron_mul_oneKron]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (_ ⊗ₖ (refBlockL M X ⊗ₖ refBlockL M Y)), ← hKC, Matrix.mul_assoc, ← mul_kronecker_mul,
      lX, lY, ← Matrix.mul_assoc (returning _ _ _ U), returning_refBlockL M hpc U]
    unfold capConcatTo
    rw [capJunction_eq_kron, strConcatTo_eq_appendCore, ← oneKron_mul_oneKron]
    simp only [Matrix.mul_assoc]
    rfl
  rw [e]
  exact hr

end Corner

end ColsAssembly

end SymPlGH.Paper.Section15Steps
