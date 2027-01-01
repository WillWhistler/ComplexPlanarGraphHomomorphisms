module

public import SymPlGH.Paper.Section15StepsCapsUncutRowsStrip
public import SymPlGH.Paper.Section15StepsLiftsContractionRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofCutRows

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: the pieces on the strings

On the strings without lists at one number of the coarse classes of columns: the actions of the fine classes of rows
on the first letter of a string carried to the strings, and the cup of the host, transparent for the passage of the
host (7d).

* `thetaPass_one_one`, `thetaData_one_one`, `commutesPass_theta_first`: an action on the first letter carried across a
  map `Θ` keeps commuting with the passages.
* `Corner.firstStrAct`, `Corner.firstStrAct_commutes`: the action of the fine classes on the first letter of a string.
* `Corner.cupStr`, `Corner.hostCup_transparent`: the cup `∑ₓ eₓ ⊗ ēₓ` of `V Vᵛ` is transparent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Carrying a passage across the identity leaves it unchanged. -/
theorem thetaPass_one_one (σ : Matrix (D × D) (D × D) ℂ) : thetaPass 1 (1 : Matrix D D ℂ) σ = σ := by
  rw [thetaPass, inv_one, one_smul, conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

theorem thetaData_one_one : ThetaData 1 (1 : Matrix D D ℂ) 1 1 1 :=
  ⟨one_ne_zero, star_one ℂ, by simp, by simp, conjTranspose_one, Matrix.one_mul _, conjTranspose_one,
    Matrix.one_mul _, conjTranspose_one, Matrix.one_mul _⟩

/-- **An action on the first letter, carried across a map `Θ`**: if `c (1 ⊗ a) = (a ⊗ 1)(σ c)`, `a` lands in the
range of `E = Θ^* Θ` and `E` commutes with `c`, then `Θ a (1 ⊗ Θ^*)` commutes with the carried passage. -/
theorem commutesPass_theta_first {σ : Matrix (D × D) (D × D) ℂ} {c : Matrix (X × D) (D × X) ℂ}
    {a : Matrix X (D × X) ℂ} {Θ : Matrix Y X ℂ} {Q : Matrix Y Y ℂ} {E P : Matrix X X ℂ}
    (d : ThetaData 1 Θ Q E P) (hE : CommutesPass c c E) (haE : E * a = a)
    (ha : CommutesPass (successiveCarrierPassage σ c) c a) :
    CommutesPass (successiveCarrierPassage σ (thetaPass 1 Θ c)) (thetaPass 1 Θ c)
      (Θ * a * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ)) := by
  have h := commutesPass_succ_theta (thetaData_one_one (D := D)) d d CommutesPass.passOne hE haE ha
  rwa [thetaPass_one_one, conjTranspose_one] at h

/-- The block of a map `D ⊗ X → W` at a fixed element of `D`. -/
def passColOf {W : Type} (A : Matrix W (D × X) ℂ) (φ : D) : Matrix W X ℂ := Matrix.of fun z z' => A z (φ, z')

theorem passColOf_eq_colBlk (F : Matrix X (D × X) ℂ) (φ : D) : passColOf F φ = colBlk F φ := rfl

theorem passColOf_mul_left {W W' : Type} [Fintype W] [DecidableEq W] (A : Matrix W' W ℂ) (F : Matrix W (D × X) ℂ)
    (φ : D) : passColOf (A * F) φ = A * passColOf F φ := by
  ext z z'
  simp [passColOf, Matrix.mul_apply]

theorem mul_oneKron_apply {W : Type} [Fintype W] [DecidableEq W] (A : Matrix W (D × X) ℂ) (J : Matrix X Y ℂ)
    (z : W) (φ : D) (y : Y) : (A * ((1 : Matrix D D ℂ) ⊗ₖ J)) z (φ, y) = (passColOf A φ * J) z y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passColOf, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

end Generic

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass

/-- **The action of the fine classes of rows on the first letter of a string**, on the strings themselves:
`d ⊗ z ↦ P_d z₁ ⊗ z'`, `P_d` the indicator of the fine class `d`. -/
def firstStrAct (b : Bool) (T : List Bool) : Matrix (strType q (b :: T)) (pair.rightSupport × strType q (b :: T)) ℂ :=
  Matrix.of fun z w => firstRowInd (charts := S.charts) b T w.1 z w.2

/-- The action on the first letter with the list coordinate at the place. -/
theorem firstLetterAction_ins (b : Bool) (T : List Bool) :
    (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ * firstLetterAction M 1 b T *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ listPlaceIns M 0 0 (strType q (b :: T))) =
      firstStrAct (S := S) b T := by
  ext z ⟨φ, z'⟩
  rw [mul_oneKron_apply, passColOf_mul_left, passColOf_eq_colBlk]
  have hc : colBlk (firstLetterAction M 1 b T) φ =
      (1 : Matrix (ListTup M 1) (ListTup M 1) ℂ) ⊗ₖ firstRowInd (charts := S.charts) b T φ := by
    have h := colBlk_firstLetterAction M 1 b T φ
    have hf : (firstRowInd (charts := S.charts) b T φ)ᴴ = firstRowInd (charts := S.charts) b T φ := by
      rw [firstRowInd, Matrix.diagonal_conjTranspose]
      congr 1
      funext v
      by_cases h : (S.charts.right.row v.1).2 = φ <;> simp [h]
    have h' := congrArg conjTranspose h
    rwa [conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one, hf] at h'
  rw [hc, Matrix.mul_assoc, kron_one_listPlaceIns, ← Matrix.mul_assoc, listPlaceIns_iso, Matrix.one_mul]
  rfl

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))

include hfin in
/-- **The action of the fine classes of rows on the first letter commutes with the passages of the strings**, the
fine classes passing themselves by `σ` (7g (ii) on the strings). -/
theorem firstStrAct_commutes (b : Bool) (T : List Bool) :
    CommutesPass (successiveCarrierPassage (fineSelf M) (stripPass M (b :: T))) (stripPass M (b :: T))
      (refBlock M (b :: T) * firstStrAct (S := S) b T *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ refBlock M (b :: T))) := by
  have L := stringPassAux_laws M 1 0 hfin Nat.one_pos T b
  set R := returning (shoreKindCharts M) (listR 1) p1 (b :: T) with hR
  have hRc : CommutesPass (stringPass M 1 0 (b :: T)) (stringPass M 1 0 (b :: T)) R := L.onRange.commutesPass_proj
  have hfirst : CommutesPass (successiveCarrierPassage (fineSelf M) (stringPass M 1 0 (b :: T)))
      (stringPass M 1 0 (b :: T)) (firstLetterAction M 1 b T) := L.first
  have h1 := ((CommutesPass.passOne (cX := fineSelf M)).passKron hRc).passComp hfirst
  have h2 := h1.passComp hRc
  have hd := stripTheta_data M (b :: T)
  have hRR : R * R = R := hd.E_idem
  have hE : R * (R * (firstLetterAction M 1 b T *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R))) =
      R * (firstLetterAction M 1 b T * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R)) := by
    rw [← Matrix.mul_assoc, hRR]
  have h := commutesPass_theta_first hd hRc hE h2
  have e : stripTheta M (b :: T) * (R * (firstLetterAction M 1 b T *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R))) *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (stripTheta M (b :: T))ᴴ) =
      refBlock M (b :: T) * firstStrAct (S := S) b T *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ refBlock M (b :: T)) := by
    have hJ := listPlaceIns_iso M (strType q (b :: T))
    have eT : (stripTheta M (b :: T))ᴴ = listPlaceIns M 0 0 (strType q (b :: T)) * refBlock M (b :: T) := by
      rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
    have eR : R = listPlaceIns M 0 0 (strType q (b :: T)) * refBlock M (b :: T) *
        (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ := returning_one M (b :: T)
    have k1 : stripTheta M (b :: T) * R = refBlock M (b :: T) * (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ := by
      rw [eR, stripTheta, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ,
        ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ, hJ, Matrix.one_mul, ← Matrix.mul_assoc,
        refBlock_idem]
    have k2 : R * (listPlaceIns M 0 0 (strType q (b :: T)) * refBlock M (b :: T)) =
        listPlaceIns M 0 0 (strType q (b :: T)) * refBlock M (b :: T) := by
      rw [eR, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q (b :: T)))ᴴ, hJ,
        Matrix.one_mul, refBlock_idem]
    have hA := firstLetterAction_ins M b T
    set J := listPlaceIns M 0 0 (strType q (b :: T)) with hJdef
    set B := refBlock M (b :: T) with hBdef
    set a := firstLetterAction M 1 b T with hadef
    calc stripTheta M (b :: T) * (R * (a * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R))) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (stripTheta M (b :: T))ᴴ)
        = (stripTheta M (b :: T) * R) * a * (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) *
            ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (J * B))) := by
          rw [eT]; simp only [Matrix.mul_assoc]
      _ = (B * Jᴴ) * a * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (J * B)) := by
          rw [k1, oneKron_mul_oneKron, k2]
      _ = B * (Jᴴ * a * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ J)) *
            ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ B) := by
          rw [← oneKron_mul_oneKron]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA]
  rwa [e] at h

/-- The coordinates of the string `b (!b)` as a pair of letters. -/
def legPairEquiv (b : Bool) : strType q [b, !b] ≃ Fin q × Fin q :=
  Equiv.prodCongr (Equiv.refl (Fin q)) (Equiv.prodPUnit (Fin q))

theorem legPairEquiv_apply (b : Bool) (t : strType q [b, !b]) : legPairEquiv b t = (t.1, t.2.1) := rfl

/-- **The cup `∑ₓ eₓ ⊗ ēₓ`** of the string `b (!b)`. -/
def cupStr (b : Bool) : strType q [b, !b] → ℂ := fun t => if (legPairEquiv b t).1 = (legPairEquiv b t).2 then 1 else 0

include hfin in
/-- **The cup of `V Vᵛ` is transparent for the passage of the host** (7d): it is the image of `𝟙 ⊗ 𝟙` under the chart
`G_L`, up to the scale of the chart unit. -/
theorem hostCup_transparent : Transparent (stripPass M [true, false]) (cupStr (q := q) true) := by
  have hG : CommutesPass (hostZPass M) (stripPass M [true, false]) (hostChartStr M) := stripPass_host M hfin
  have h := (hostPass_unit M).map hG
  have hv : hostChartStr M *ᵥ (fun _ : pair.rightSupport × Fin q => (1 : ℂ)) =
      chartUnitScale (Fin q) pair.rightSupport • cupStr (q := q) true := by
    have h := outerChartL_mul_onesCol S.charts.right M.hadamard
    funext ⟨y1, y2, u⟩
    have hy := congrFun (congrFun h (y1, y2)) ()
    rw [Matrix.mul_apply] at hy
    simp only [Fine.onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply, Matrix.mul_apply, coordinateCopy,
      Carrier.onesRow, Matrix.conjTranspose_apply, star_one, Prod.mk.injEq, smul_eq_mul] at hy
    show ∑ x, hostZChart S.charts (y1, y2) x * 1 = chartUnitScale (Fin q) pair.rightSupport *
      (if y1 = y2 then 1 else 0)
    simp only [mul_one]
    rw [hy]
    by_cases hyy : y1 = y2
    · subst hyy; simp
    · simp [hyy, Ne.symm hyy]
  rw [hv] at h
  have e := h.smul (chartUnitScale (Fin q) pair.rightSupport)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ M.shoreScale_ne, one_smul] at e

/-- **The copy `A → b (!b)`**, `eₓ ↦ eₓ ⊗ ēₓ`, on the strings. -/
def copyStr (b : Bool) : Matrix (strType q [b, !b]) (Fin q) ℂ :=
  Matrix.of fun t x => if legPairEquiv b t = (x, x) then 1 else 0

/-- The entry `B_A = B(csup, csup)` of the passage of the coarse classes of columns through `A`. -/
abbrev blockA : Matrix (Fin q) (Fin q) ℂ := passageBlock (M.AL.pass true) (refC M) (refC M)

theorem copyStr_eq (b : Bool) :
    copyStr (q := q) b = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * coordinateCopy (C := Fin q) := by
  ext t x
  change (if legPairEquiv b t = (x, x) then (1 : ℂ) else 0) = ∑ p : Fin q × Fin q,
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (t.1, t.2) p * coordinateCopy (C := Fin q) p x
  rw [Finset.sum_eq_single (t.1, t.2.1)]
  · rw [kroneckerMap_apply, Matrix.one_apply, if_pos rfl, one_mul,
      show strRightUnit (Fin q) t.2 t.2.1 = (1 : ℂ) from if_pos rfl, one_mul]
    simp only [legPairEquiv_apply, coordinateCopy]
    by_cases h : ((t.1, t.2.1) : Fin q × Fin q) = (x, x) <;> simp only [h, if_true, if_false]
  · rintro ⟨a, c⟩ _ hac
    rw [kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : t.1 = a
    · have hc : ¬ t.2.1 = c := fun hc => hac (by rw [← ha, ← hc])
      rw [if_pos ha, show strRightUnit (Fin q) t.2 c = (0 : ℂ) from if_neg hc, mul_zero, zero_mul]
    · rw [if_neg ha, zero_mul, zero_mul]
  · simp

theorem copyStr_hom (b : Bool) :
    CodeFamily.Carrier.Hom M.AL ((shoreKindCharts M).strCarrier [b, !b]) (copyStr (q := q) b) := by
  rw [copyStr_eq]
  cases b
  · exact M.AL_diagR.comp ((CodeFamily.Carrier.Hom.id M.Lv).kron (hom_strRightUnit M.L1))
  · exact M.AL_diagL.comp ((CodeFamily.Carrier.Hom.id M.L1).kron (hom_strRightUnit M.Lv))

/-- **The copy is natural for the coarse classes of columns**: `B_{b !b} κ = κ B_A`. -/
theorem refBlock_copyStr (b : Bool) : refBlock M [b, !b] * copyStr (q := q) b = copyStr (q := q) b * blockA M := by
  rw [refBlock_eq]
  exact copyStr_hom M b true (refC M) (refC M)

theorem copyStr_adj_refBlock (b : Bool) :
    (copyStr (q := q) b)ᴴ * refBlock M [b, !b] = blockA M * (copyStr (q := q) b)ᴴ := by
  have e := congrArg conjTranspose (refBlock_copyStr M b)
  rwa [conjTranspose_mul, conjTranspose_mul, refBlock_herm,
    (((M.AL.magic true).hermitian (refC M) (refC M)).eq)] at e

theorem sum_legPairEquiv (b : Bool) (f : strType q [b, !b] → ℂ) :
    ∑ t, f t = ∑ p : Fin q × Fin q, f ((legPairEquiv b).symm p) :=
  (Equiv.sum_comp (legPairEquiv b).symm f).symm

/-- **The constants pass the coarse classes of columns through `A`.** -/
theorem blockA_ones : blockA M *ᵥ (fun _ : Fin q => (1 : ℂ)) = fun _ => 1 := by
  have e : (fun _ : Fin q => (1 : ℂ)) = ∑ φ : pair.rightSupport, rowIndicator (charts := S.charts) φ := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (S.charts.right.row x).2]
    · simp
    · intro φ _ hφ; simp [Ne.symm hφ]
    · simp
  rw [e, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [rowIndicator_transparent M (refC M) (refC M) φ, if_pos rfl]

theorem cupStr_eq (b : Bool) : cupStr (q := q) b = copyStr (q := q) b *ᵥ (fun _ => 1) := by
  funext t
  simp only [cupStr, copyStr, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, legPairEquiv_apply]
  rw [Finset.sum_eq_single t.1]
  · by_cases h : t.1 = t.2.1 <;> simp [h, Prod.ext_iff, eq_comm]
  · intro x _ hx
    simp [Prod.ext_iff, Ne.symm hx]
  · simp

/-- **The cup returns to the place**: `B_{b !b} Ω = Ω`. -/
theorem refBlock_cupStr (b : Bool) : refBlock M [b, !b] *ᵥ cupStr (q := q) b = cupStr (q := q) b := by
  rw [cupStr_eq, Matrix.mulVec_mulVec, refBlock_copyStr, ← Matrix.mulVec_mulVec, blockA_ones]

/-- **A function returning to the place is constant on the fine classes of rows**: `B_A f = f` and
`row x = row y` give `f x = f y` (15.cutrows). -/
theorem blockA_fixed_const {f : Fin q → ℂ} (hf : blockA M *ᵥ f = f) {x y : Fin q}
    (hxy : (S.charts.right.row x).2 = (S.charts.right.row y).2) : f x = f y := by
  have ex := congrFun hf x
  have ey := congrFun hf y
  simp only [Matrix.mulVec, dotProduct, ALBlockRef_eq M] at ex ey
  rw [← ex, ← ey]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hxy]

/-- **The diagonal of a vector of `(b !b)^p` is constant on the fine classes of rows.** -/
theorem diag_const_of_refBlock (b : Bool) {W : strType q [b, !b] → ℂ} (hW : refBlock M [b, !b] *ᵥ W = W)
    {x y : Fin q} (hxy : (S.charts.right.row x).2 = (S.charts.right.row y).2) :
    W ((legPairEquiv b).symm (x, x)) = W ((legPairEquiv b).symm (y, y)) := by
  have hd : blockA M *ᵥ ((copyStr (q := q) b)ᴴ *ᵥ W) = (copyStr (q := q) b)ᴴ *ᵥ W := by
    rw [Matrix.mulVec_mulVec, ← copyStr_adj_refBlock, ← Matrix.mulVec_mulVec, hW]
  have e : ∀ z : Fin q, ((copyStr (q := q) b)ᴴ *ᵥ W) z = W ((legPairEquiv b).symm (z, z)) := by
    intro z
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, copyStr, Matrix.of_apply,
      apply_ite star, star_one, star_zero]
    rw [sum_legPairEquiv, Finset.sum_eq_single (z, z)]
    · simp
    · intro p _ hp
      rw [Equiv.apply_symm_apply, if_neg hp, zero_mul]
    · simp
  have := blockA_fixed_const M hd hxy
  rwa [e, e] at this

end Corner

end Strip

end SymPlGH.Paper.Section15Steps
