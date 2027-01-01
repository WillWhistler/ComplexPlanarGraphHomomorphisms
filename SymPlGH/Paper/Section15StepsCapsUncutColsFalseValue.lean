module

public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseCommute
public import SymPlGH.Paper.Section15StepsCapsUncutColsHostMid

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the value of `m_J`

The map `m_J = ι₁^* (1 ⊗ tr ⊗ 1) ι : 𝒥' → A^p` of (10h), with `ι₁` the copy of `A^p = p𝒩 ⊗ D_R` on the two corner
coordinates `Ȳ' ⊗ Y'` by the action of the fine classes on the dual corner wire (`ι₁(η ⊗ φ) = η ⊗ ∑_b J_φ e_b ⊗ e_b`),
commutes with the passages and reads the diagonal of the transfer wire on the classes:
`(m_J x)(g, φ) = (c_u / d) ∑_{x ∈ φ} (P x)(g, (x, x))`, `P = l(p) r(p)` the cut of `𝒩 ⊗ A ⊗ A`, `c_u` the scale of
the unit of the host chart and `d` the size of a class.

* `cornerCup`, `cornerCup_commutes`: the copy of `D_R` on the two corner coordinates, and its commutation;
* `mJCoord`, `mJCoord_commutes`: the map `m_J` and its commutation;
* `hostTrIns_iota_apply`, `mJCoord_mulVec_apply`: **the value of `m_J`**, with `mJConst_ne_zero`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => ListTupC M k
local notation "T'" => pair.leftSupport
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec
local notation "U" => cornerUR charts

/-- The indicator of the place on the lists: the diagonal of `l(p)`. -/
def listPlaceInd (g : NN) : ℂ := listLeft (OF) (listL k) pR g g

theorem listLeft_pR_apply (g₁ g : NN) : listLeft (OF) (listL k) pR g₁ g = if g₁ = g then listPlaceInd M k r g else 0 := by
  unfold listPlaceInd
  rw [listLeft_pRColumn M k r]
  by_cases h : g₁ = g
  · subst h; simp
  · rw [Matrix.diagonal_apply_ne _ h, if_neg h]

theorem listLeft_pR_transferProjC :
    (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) * transferProjC M k r =
      transferProjC M k r := by
  show adjLeft (OF) (listL k) pR * (adjLeft (OF) (listL k) pR * _) = _
  rw [← Matrix.mul_assoc, ← adjLeft_mul, pR_idemColumn M k r]
  rfl

theorem kron_listLeft_pR_apply (v : NN × (Fin q × Fin q) → ℂ) (g : NN) (j : Fin q × Fin q) :
    ((listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *ᵥ v) (g, j) =
      listPlaceInd M k r g * v (g, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.kroneckerMap_apply, listLeft_pR_apply M k r]
    · intro j' _ hj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hj]
    · simp
  · intro g' _ hg
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Matrix.kroneckerMap_apply, listLeft_pR_apply M k r, Ne.symm hg]
  · simp

/-- The cut of `𝒩 ⊗ A ⊗ A` is fixed by the place on the lists. -/
theorem listPlaceInd_transferProjC (x : NN × (Fin q × Fin q) → ℂ) (g : NN) (j : Fin q × Fin q) :
    listPlaceInd M k r g * (transferProjC M k r *ᵥ x) (g, j) = (transferProjC M k r *ᵥ x) (g, j) := by
  have e := congrFun (congrArg (· *ᵥ x) (listLeft_pR_transferProjC M k r)) (g, j)
  simp only [← Matrix.mulVec_mulVec, kron_listLeft_pR_apply M k r] at e
  exact e

/-- **The copy of `D_R` on the two corner coordinates**: `φ ↦ ∑_b J_φ e_b ⊗ e_b`, the dual corner first. -/
def cornerCopyJ : Matrix (T' × T') T' ℂ := Matrix.of fun ab φ => cornerJDualR (charts := charts) φ ab.1 ab.2

/-- **The copy commutes with the passages**: the cup of the two corner wires is transparent, and the action of the fine
classes on the dual corner wire commutes with the passages (15.squares). -/
theorem cornerCopyJ_commutes :
    CommutesPass (fineSelfR M) (successiveCarrierPassage (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) (cornerPassC M))
      (cornerCopyJ (charts := charts)) := by
  have hmagic := (cornerPassR_laws M).1
  have h2 := commutesPass_vecInsR (c := fineSelfR M) (cup_transparent_mate_left hmagic)
  have h3 := commutesPass_assoc (fineSelfR M) (SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)) (cornerPassC M)
  have h4 := (dual_actions_commutesPassR M).1.passKron (CommutesPass.passOne (cX := cornerPassC M))
  have h := (h2.passComp h3).passComp h4
  have e : actLeft (cornerJDualR (charts := charts)) ⊗ₖ (1 : Matrix T' T' ℂ) *
      (Carrier.assocMat T' T' T' * vecInsR (X := T') (fun p : T' × T' => SymPlGH.Paper.StepsDualYB.mateCup p ())) =
      cornerCopyJ (charts := charts) := by
    ext ⟨a, b⟩ φ
    simp only [cornerCup, actLeft, vecInsR, Carrier.assocMat, SymPlGH.Paper.StepsDualYB.mateCup, Matrix.mul_apply,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]
    simp [cornerCopyJ, cornerJDualR, cornerJR, Matrix.map_apply]
  rw [← e]
  simpa only [Matrix.mul_assoc] using h

/-- **The map `m_J = ι₁^* (1 ⊗ tr ⊗ 1) ι : 𝒥' → A^p`** of (10h), `ι₁ = 1 ⊗ (the copy on the corner coordinates)`. -/
def mJCoord : Matrix (NN × T') (NN × (Fin q × Fin q)) ℂ :=
  ((1 : Matrix NN NN ℂ) ⊗ₖ cornerCopyJ (charts := charts))ᴴ * (hostTrIns M k)ᴴ * transferIotaVC M k r

/-- **`m_J` commutes with the passages** (10h): `c_A (1 ⊗ m_J) = (m_J ⊗ 1) c_𝒥'`. -/
theorem mJCoord_commutes
    (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    CommutesPass (transferPassC M k r) (listPass (OF) (listL k) (fineSelfR M)) (mJCoord M k r) := by
  have h0 := (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN))).passKron (cornerCopyJ_commutes M)
  have h1 := iota_commutesPassC M k r hfin
  have h2 := commutesPass_adjoint_of_herm (cY_herm M k) (transferAmbPassC_herm M k) (hostTrIns_commutes M k r)
  have h3 := commutesPass_adjoint_of_herm (cA_herm M k) (cY_herm M k) h0
  have h := (h1.passComp h2).passComp h3
  unfold mJCoord
  simpa only [Matrix.mul_assoc] using h

/-- The size of a class of rows. -/
abbrev classSize (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℕ :=
  Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card))

include M in
/-- The row sums of the chart of the host: `∑_w G'(j, w)^* = c_u [j₁ = j₂]`. -/
theorem hostChart_rowSum (j : Fin q × Fin q) :
    ∑ w : T' × Fin q, star (hostZChartR charts j w) =
      chartUnitScale (Fin q) pair.leftSupport * (if j.1 = j.2 then 1 else 0) := by
  have e := congrFun (congrFun (host_algebraR M 1 0).2.2.1 j) ()
  rw [Matrix.mul_apply] at e
  simp only [Evaluation.Odd.Fine.onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    coordinateCopy, Matrix.conjTranspose_apply, Carrier.onesRow, star_one] at e
  rw [← star_sum, e, star_mul', chartUnitScale_star]
  congr 1
  obtain ⟨j₁, j₂⟩ := j
  by_cases h : j₁ = j₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The trace of the host on `ι x`**: `∑_w (ι x)(g, s, w, t) = c_u χ(g) ∑_y U(y, s) U(y, t)^* (P x)(g, (y, y))`. -/
theorem hostTrIns_iota_apply (x : NN × (Fin q × Fin q) → ℂ) (g : NN) (s t : T') :
    ((hostTrIns M k)ᴴ *ᵥ (transferIotaVC M k r *ᵥ x)) (g, (s, t)) =
      chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g *
        ∑ y : Fin q, U y s * star (U y t) * (transferProjC M k r *ᵥ x) (g, (y, y)) := by
  have hA : ∀ v : VCoordC M k → ℂ, ((hostTrIns M k)ᴴ *ᵥ v) (g, (s, t)) = ∑ w : T' × Fin q, v (g, (s, (w, t))) := by
    intro v
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single t]
        · simp [hostTrIns, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, vecInsL]
        · intro t' _ ht
          simp [hostTrIns, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, vecInsL, ht]
        · simp
      · intro s' _ hs
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [hostTrIns, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hs]
      · simp
    · intro g' _ hg
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [hostTrIns, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hg]
    · simp
  rw [hA]
  simp only [iotaV_cornerK M k r x g s t, cornerK, ← Matrix.mulVec_mulVec]
  set y := transferProjC M k r *ᵥ x with hy
  have hK : ∀ w : T' × Fin q, ((listLeft (OF) (listL k) pR ⊗ₖ cornerKl (charts := charts) s t) *ᵥ y) (g, w) =
      listPlaceInd M k r g * ∑ j : Fin q × Fin q, cornerKl (charts := charts) s t w j * y (g, j) := by
    intro w
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · simp only [Matrix.kroneckerMap_apply, listLeft_pR_apply M k r, if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro g' _ hg
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Matrix.kroneckerMap_apply, listLeft_pR_apply M k r, Ne.symm hg]
    · simp
  simp only [hK, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow := hostChart_rowSum M (charts := charts)
  simp only [cornerKl, Matrix.of_apply]
  have e : ∀ j : Fin q × Fin q, ∑ w : T' × Fin q, star (hostZChartR charts j w) * U j.1 s * star (U j.2 t) * y (g, j) =
      chartUnitScale (Fin q) pair.leftSupport * (if j.1 = j.2 then 1 else 0) * (U j.1 s * star (U j.2 t) * y (g, j)) := by
    intro j
    rw [← hrow j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

include M in
/-- The diagonal of the projection onto the corner wire: `∑_s U(x, s) U(x, s)^* = 1/d`. -/
theorem cornerUR_rowNorm (x : Fin q) : ∑ s : T', U x s * star (U x s) = ((classSize pair : ℕ) : ℂ)⁻¹ := by
  have e := M.leftPosition_diag charts.left.referenceClass x
  rw [(cornerProjR_block M).1] at e
  rw [← e, cornerZR, Matrix.mul_apply]
  rfl

include M in
/-- `∑_t J_φ(s, t) U(y, t)^* = U(y, s)^* [y ∈ φ]`: the class action on the corner coordinates. -/
theorem cornerJR_cornerUR (φ : T') (s : T') (y : Fin q) :
    ∑ t : T', cornerJR charts φ s t * star (U y t) =
      star (U y s) * (if (charts.left.row y).2 = φ then 1 else 0) := by
  have h := congrFun (congrFun (source_classDiagonalC M φ) s) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, legColAction, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [← h, Finset.sum_ite_eq']
  simp

/-- **The constant of `m_J`**: `c_u / d`. -/
def mJConst (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  chartUnitScale (Fin q) pair.leftSupport * ((classSize pair : ℕ) : ℂ)⁻¹

/-- **The value of `m_J`** (10h): `(m_J x)(g, φ) = (c_u / d) ∑_{y ∈ φ} (P x)(g, (y, y))`. -/
theorem mJCoord_mulVec_apply (x : NN × (Fin q × Fin q) → ℂ) (g : NN) (φ : T') :
    (mJCoord M k r *ᵥ x) (g, φ) =
      mJConst pair * ∑ y : Fin q, (if (charts.left.row y).2 = φ then 1 else 0) * (transferProjC M k r *ᵥ x) (g, (y, y)) := by
  have hY := hostTrIns_iota_apply M k r x g
  rw [mJCoord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hA : ∀ v : NN × (T' × T') → ℂ, (((1 : Matrix NN NN ℂ) ⊗ₖ cornerCopyJ (charts := charts))ᴴ *ᵥ v) (g, φ) =
      ∑ s : T', ∑ t : T', cornerJR charts φ s t * v (g, (s, t)) := by
    intro v
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, cornerCopyJ, cornerJDualR, Matrix.map_apply]
    · intro g' _ hg
      refine Finset.sum_eq_zero fun p _ => ?_
      have : (1 : Matrix NN NN ℂ) g' g = 0 := by simp [Matrix.one_apply, hg]
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, this]
    · simp
  rw [hA]
  simp only [hY]
  have e : ∀ s : T', ∑ t : T', cornerJR charts φ s t * (chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g *
      ∑ y : Fin q, U y s * star (U y t) * (transferProjC M k r *ᵥ x) (g, (y, y))) =
      chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g *
        ∑ y : Fin q, U y s * (star (U y s) * (if (charts.left.row y).2 = φ then 1 else 0)) *
          (transferProjC M k r *ᵥ x) (g, (y, y)) := by
    intro s
    calc ∑ t : T', cornerJR charts φ s t * (chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g *
          ∑ y : Fin q, U y s * star (U y t) * (transferProjC M k r *ᵥ x) (g, (y, y)))
        = chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g *
            ∑ y : Fin q, U y s * (∑ t : T', cornerJR charts φ s t * star (U y t)) *
              (transferProjC M k r *ᵥ x) (g, (y, y)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [cornerJR_cornerUR M φ s]
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ y : Fin q, ∑ s : T', U y s * (star (U y s) * (if (charts.left.row y).2 = φ then 1 else 0)) *
      (transferProjC M k r *ᵥ x) (g, (y, y)) = ((classSize pair : ℕ) : ℂ)⁻¹ *
        ((if (charts.left.row y).2 = φ then 1 else 0) * (transferProjC M k r *ᵥ x) (g, (y, y))) := by
    intro y
    rw [← cornerUR_rowNorm M y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e2, ← Finset.mul_sum]
  have e3 : ∀ y : Fin q, listPlaceInd M k r g * ((if (charts.left.row y).2 = φ then 1 else 0) *
      (transferProjC M k r *ᵥ x) (g, (y, y))) =
      (if (charts.left.row y).2 = φ then 1 else 0) * (transferProjC M k r *ᵥ x) (g, (y, y)) := by
    intro y
    rw [mul_left_comm, listPlaceInd_transferProjC M k r]
  rw [mJConst]
  calc chartUnitScale (Fin q) pair.leftSupport * listPlaceInd M k r g * (((classSize pair : ℕ) : ℂ)⁻¹ *
        ∑ y : Fin q, (if (charts.left.row y).2 = φ then 1 else 0) * (transferProjC M k r *ᵥ x) (g, (y, y)))
      = chartUnitScale (Fin q) pair.leftSupport * ((classSize pair : ℕ) : ℂ)⁻¹ *
          ∑ y : Fin q, listPlaceInd M k r g * ((if (charts.left.row y).2 = φ then 1 else 0) *
            (transferProjC M k r *ᵥ x) (g, (y, y))) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by simp only [e3]

include M in
/-- The constant of `m_J` is not zero. -/
theorem mJConst_ne_zero : mJConst pair ≠ 0 := by
  have hq : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.leftSupport).1⟩
  have hne : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  unfold mJConst
  refine mul_ne_zero ?_ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [chartUnitScale_eq (C := charts.left)]
  refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ?_)
  exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp inferInstance)

end SymPlGH.Paper.Section15Steps.Corner
