module

public import SymPlGH.Paper.Section15StepsStringPassagesProofHost
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnInduction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnTransferInsert

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the host

The two sides exchanged: for the mirror string `V_(R,-1) V_(R,1)` the passage of the fine classes of columns is the
passage `c_{Z'}` of the host of the mirror leg, read through the chart `L_p ⊗ G'` of the host. The map
`Φ : p𝒩 ⊗ Z' → V_(R,-1)^p ⊗ 𝒥' ⊗ V_(R,1)^p`,
`z ↦ ∑ (L_p ⊗ Ū'_m) e_s ⊗ ι^*(p ⊗ ē_s ⊗ z ⊗ e_{s'}) ⊗ (L_p ⊗ U'_m) e_{s'}`, the cups of `Y' Ȳ'` on both sides
of the host, commutes with the passages (the cups are transparent for `c'` and its mate, and `Θ_b`, `ι^*` commute
with the passages), and `Θ Φ = λ'² (L_p ⊗ G')`: the contraction multiplies each letter of the corner by its
neighbour of `𝒥'`, and the diagonal of `Z' = Ū'_m Ū'_m^*` is `λ' = |T|/q`.

* `hostCupsColumn`, `hostCups_commutesColumn`: the two cups beside the host;
* `hostListInsColumn`, `hostPhiColumn`, `hostPhi_commutesColumn`;
* `gluing_hostPhiColumn`: `Θ Φ = λ'² (L_p ⊗ G')`;
* `stringPass_hostColumn`: the host clause of Lemma 15.38 on the other side.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

open SymPlGH.Paper.StepsDualYB (mate mateCup)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "ZZ" => pair.leftSupport × Fin q

/-! ### The cups beside the host -/

/-- The cup `∑_s e_s ⊗ ē_s` of `Y' ⊗ Ȳ'`, in the coordinates `T` of the conjugate masked source. -/
abbrev hostCupVecColumn : T' × T' → ℂ := fun p => mateCup p ()

/-- **The passage of the fine classes of columns through `Y' ⊗ (Ȳ' ⊗ Z' ⊗ Y') ⊗ Ȳ'`**, letter by letter. -/
abbrev hostCupsPassColumn : Matrix (((T' × (T' × (ZZ × T'))) × T') × T') (T' × ((T' × (T' × (ZZ × T'))) × T')) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (cornerPassC M)
    (successiveCarrierPassage (mate (cornerPassC M)) (successiveCarrierPassage (hostZPassR M) (cornerPassC M))))
    (mate (cornerPassC M))

/-- **The two cups beside the host**: `z ↦ ∑_{s,s'} e_s ⊗ (ē_s ⊗ z ⊗ e_{s'}) ⊗ ē_{s'}`. -/
def hostCupsColumn : Matrix ((T' × (T' × (ZZ × T'))) × T') ZZ ℂ :=
  Carrier.assocMat T' (T' × (ZZ × T')) T' *
    (((1 : Matrix T' T' ℂ) ⊗ₖ Carrier.assocMat T' (ZZ × T') T') *
      ((Carrier.assocMat T' T' ((ZZ × T') × T'))ᴴ *
        (vecInsL (X := (ZZ × T') × T') (hostCupVecColumn (pair := pair)) *
          (Carrier.assocMat ZZ T' T' * vecInsR (X := ZZ) (hostCupVecColumn (pair := pair))))))

/-- **The cups beside the host commute with the passages**: `c_{Z'}` on the host, `c'` and `c̄'` on the
corners. -/
theorem hostCups_commutesColumn : CommutesPass (hostZPassR M) (hostCupsPassColumn M) (hostCupsColumn (pair := pair)) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
  set c := cornerPassC M
  set m := mate c
  set cZ := hostZPassR M
  have hcup : Transparent (successiveCarrierPassage c m) (hostCupVecColumn (pair := pair)) :=
    SymPlGH.Paper.Section15Steps.cup_transparent_mate_right hmagic
  have h1 : CommutesPass cZ (successiveCarrierPassage cZ (successiveCarrierPassage c m))
      (vecInsR (X := ZZ) (hostCupVecColumn (pair := pair))) := commutesPass_vecInsR hcup
  have h2 := commutesPass_assoc cZ c m
  have h3 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage cZ c) m)
      (successiveCarrierPassage (successiveCarrierPassage c m) (successiveCarrierPassage (successiveCarrierPassage cZ c) m))
      (vecInsL (X := (ZZ × T') × T') (hostCupVecColumn (pair := pair))) := commutesPass_vecInsL hcup
  have h4 := (commutesPass_assoc c m (successiveCarrierPassage (successiveCarrierPassage cZ c) m)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have h5 : CommutesPass (successiveCarrierPassage c (successiveCarrierPassage m
        (successiveCarrierPassage (successiveCarrierPassage cZ c) m)))
      (successiveCarrierPassage c (successiveCarrierPassage (successiveCarrierPassage m (successiveCarrierPassage cZ c)) m))
      ((1 : Matrix T' T' ℂ) ⊗ₖ Carrier.assocMat T' (ZZ × T') T') :=
    CommutesPass.passOne.passKron (commutesPass_assoc m (successiveCarrierPassage cZ c) m)
  have h6 := commutesPass_assoc c (successiveCarrierPassage m (successiveCarrierPassage cZ c)) m
  exact ((((h1.passComp h2).passComp h3).passComp h4).passComp h5).passComp h6

/-! ### The lists beside the cups -/

/-- **The lists of the three factors**: the list of the host on the first factor, `p` on the other two. -/
def hostListInsColumn :
    Matrix (((ListTupC M k × T') × (ListTupC M k × (T' × (ZZ × T')))) × (ListTupC M k × T'))
      (ListTupC M k × ((T' × (T' × (ZZ × T'))) × T')) ℂ :=
  Matrix.of fun a w => (if a.1.1.1 = w.1 then 1 else 0) * (if a.1.1.2 = w.2.1.1 then 1 else 0) * pR a.1.2.1 *
    (if a.1.2.2 = w.2.1.2 then 1 else 0) * pR a.2.1 * (if a.2.2 = w.2.2 then 1 else 0)

theorem hostListIns_mulVecColumn (u : ListTupC M k × ((T' × (T' × (ZZ × T'))) × T') → ℂ) :
    hostListInsColumn M k r *ᵥ u = fun a => pR a.1.2.1 * pR a.2.1 * u (a.1.1.1, ((a.1.1.2, a.1.2.2), a.2.2)) := by
  funext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (a.1.1.1, ((a.1.1.2, a.1.2.2), a.2.2))]
  · simp only [hostListInsColumn, Matrix.of_apply, if_true]; ring
  · rintro ⟨t, ⟨⟨s1, v⟩, s4⟩⟩ _ h
    simp only [hostListInsColumn, Matrix.of_apply]
    by_cases h1 : a.1.1.1 = t
    · by_cases h2 : a.1.1.2 = s1
      · by_cases h3 : a.1.2.2 = v
        · have h4 : a.2.2 ≠ s4 := fun h4 => h (by rw [h1, h2, h3, h4])
          simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp

theorem hostListIns_tensorVecColumn (l : ListTupC M k → ℂ) (x : T' → ℂ) (y : T' × (ZZ × T') → ℂ) (z : T' → ℂ) :
    hostListInsColumn M k r *ᵥ Evaluation.Frames.tensorVec l (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x y) z) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec l x)
        (Evaluation.Frames.tensorVec pR y)) (Evaluation.Frames.tensorVec pR z) := by
  rw [hostListIns_mulVecColumn]
  funext a
  simp only [Evaluation.Frames.tensorVec]
  ring

theorem hostListIns_kronColumn (A : Matrix T' T' ℂ) (B : Matrix (T' × (ZZ × T')) (T' × (ZZ × T')) ℂ) (E : Matrix T' T' ℂ) :
    hostListInsColumn M k r * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ ((A ⊗ₖ B) ⊗ₖ E)) =
      ((((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ A) ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ B)) ⊗ₖ
        ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ E)) * hostListInsColumn M k r := by
  refine Matrix.ext_of_mulVec_single fun ⟨t, ⟨⟨s1, v⟩, s4⟩⟩ => ?_
  have e : (Pi.single (t, ((s1, v), s4)) (1 : ℂ) : ListTupC M k × ((T' × (T' × (ZZ × T'))) × T') → ℂ) =
      Evaluation.Frames.tensorVec (Pi.single t 1) (Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (Pi.single s1 1) (Pi.single v 1)) (Pi.single s4 1)) := by
    rw [single_prod_eq t, single_prod_eq (s1, v) s4, single_prod_eq s1 v]
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [kron_mulVec_tv, hostListIns_tensorVecColumn, Matrix.one_mulVec]

/-- The passage through `(𝒩 ⊗ Y') ⊗ 𝒱' ⊗ (𝒩 ⊗ Ȳ')`, letter by letter. -/
abbrev hostBigPassColumn :
    Matrix ((((ListTupC M k × T') × VCoordC M k) × (ListTupC M k × T')) × T')
      (T' × (((ListTupC M k × T') × VCoordC M k) × (ListTupC M k × T'))) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (listPass (OF) (listL k) (legCColumn M true)) (transferAmbPassC M k))
    (listPass (OF) (listL k) (legCColumn M false))

theorem hostListIns_commutesColumn :
    CommutesPass (listPass (OF) (listL k) (hostCupsPassColumn M)) (hostBigPassColumn M k) (hostListInsColumn M k r) := by
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_succ3, passageBlock_listPass, passageBlock_succ3, kron_finsum_right, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [kron_finsum_right, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [passageBlock_listPass, passageBlock_listPass, passageBlock_listPass]
  exact (hostListIns_kronColumn M k r _ _ _).symm

/-- The maps `Θ_true ⊗ ι^* ⊗ Θ_false` onto `V_(R,-1)^p ⊗ 𝒥' ⊗ V_(R,1)^p`. -/
abbrev hostThetasColumn :
    Matrix (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false]))
      (((ListTupC M k × T') × VCoordC M k) × (ListTupC M k × T')) ℂ :=
  (legThetaColumn M k r true ⊗ₖ (transferIotaVC M k r)ᴴ) ⊗ₖ legThetaColumn M k r false

/-- **The map `Φ` of the host into `V_(R,-1)^p ⊗ 𝒥' ⊗ V_(R,1)^p`.** -/
def hostPhiColumn :
    Matrix (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false]))
      (ListTupC M k × ZZ) ℂ :=
  hostThetasColumn M k r * (hostListInsColumn M k r * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostCupsColumn (pair := pair)))

/-- The passage through `V_(R,-1)^p ⊗ 𝒥' ⊗ V_(R,1)^p` made of the passages through the three factors. -/
abbrev hostSrcPassColumn :
    Matrix ((((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false])) × T')
      (T' × (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q [false]))) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r true) (transferPassC M k r)) (legPassColumn M k r false)

/-- **`Φ` commutes with the passages**: `c_{Z'}` on the host with lists, the passages
through the three factors on the target. -/
theorem hostPhi_commutesColumn
    (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    CommutesPass (listPass (OF) (listL k) (hostZPassR M)) (hostSrcPassColumn M k r) (hostPhiColumn M k r) := by
  have hlp := (hostCups_commutesColumn M).listPass (OF) (listL k)
  have hL := hostListIns_commutesColumn M k r
  have hJ : CommutesPass (transferAmbPassC M k) (transferPassC M k r) (transferIotaVC M k r)ᴴ := by
    rw [transferPassC_eq_thetaPass]
    exact (transferThetaC_data M k r).commutes (transfer_range_stepC M k r hfin)
  have hΘ := ((legPass_commutesColumn M k r true).passKron hJ).passKron (legPass_commutesColumn M k r false)
  exact (hlp.passComp hL).passComp hΘ

/-! ### The column of `Φ` -/

theorem hostCups_colColumn (w0 : ZZ) :
    hostCupsColumn (pair := pair) *ᵥ Pi.single w0 1 =
      ∑ s, ∑ s', Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single s 1)
        (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1))))
        (Pi.single s' 1) := by
  have hc : hostCupVecColumn (pair := pair) = ∑ s, Evaluation.Frames.tensorVec (Pi.single s (1 : ℂ)) (Pi.single s 1) :=
    mateCup_eq_sum
  simp only [hostCupsColumn, ← Matrix.mulVec_mulVec, vecInsR_mulVec, vecInsL_mulVec, hc]
  simp only [tv_sum_left, tv_sum_right, Matrix.mulVec_sum, assocMat_mulVec_tv, assocMat_conj_mulVec_tv, kron_mulVec_tv,
    Matrix.one_mulVec]
  exact Finset.sum_comm

/-- The vector `(L_p ⊗ Ū'_m) (e_g ⊗ e_s)` of `V_(R,-1)^p`. -/
abbrev hostUColumn (t0 : ListTupC M k) (s : T') : ListTupC M k × strType q [true] → ℂ :=
  legThetaColumn M k r true *ᵥ Evaluation.Frames.tensorVec (Pi.single t0 1) (Pi.single s 1)

/-- The vector `ι^* (p ⊗ ē_s ⊗ z ⊗ e_{s'})` of `𝒥'`. -/
abbrev hostJColumn (s : T') (w0 : ZZ) (s' : T') : ListTupC M k × (Fin q × Fin q) → ℂ :=
  (transferIotaVC M k r)ᴴ *ᵥ Evaluation.Frames.tensorVec pR
    (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1)))

/-- The vector `(L_p ⊗ U'_m) (p ⊗ e_{s'})` of `V_(R,1)^p`. -/
abbrev hostVbarColumn (s' : T') : ListTupC M k × strType q [false] → ℂ :=
  legThetaColumn M k r false *ᵥ Evaluation.Frames.tensorVec pR (Pi.single s' 1)

theorem hostPhi_colColumn (t0 : ListTupC M k) (w0 : ZZ) :
    hostPhiColumn M k r *ᵥ Pi.single (t0, w0) 1 =
      ∑ s, ∑ s', Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s'))
        (hostVbarColumn M k r s') := by
  rw [hostPhiColumn, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, single_prod_eq, kron_mulVec_tv, Matrix.one_mulVec,
    hostCups_colColumn]
  simp only [tv_sum_right, Matrix.mulVec_sum, hostListIns_tensorVecColumn, kron_mulVec_tv]

/-! ### The three vectors -/

/-- The list `L_p e_g` of the host. -/
abbrev hostListColumn (t0 : ListTupC M k) : ListTupC M k → ℂ :=
  listLeft (OF) (listL k) pR *ᵥ Pi.single t0 1

theorem hostU_eqColumn (t0 : ListTupC M k) (s : T') :
    hostUColumn M k r t0 s = Evaluation.Frames.tensorVec (hostListColumn M k r t0)
      (fun y : strType q [true] => cornerUR charts y.1 s) := by
  rw [hostUColumn, legThetaColumn]
  erw [kron_mulVec_tv]
  congr 1
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legUColumn (charts := charts) _ z _) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legUColumn]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem hostV_eqColumn (s' : T') :
    hostVbarColumn M k r s' = Evaluation.Frames.tensorVec pR
      (fun y : strType q [false] => star (cornerUR charts y.1 s')) := by
  rw [hostVbarColumn, legThetaColumn]
  erw [kron_mulVec_tv, listLeft_pR_mulVecColumn M k r]
  congr 1
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legUColumn (charts := charts) _ z _) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legUColumn]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem ambEmbed_mulVec_tvColumn (g : ListTupC M k → ℂ) (s : T') (w0 : ZZ) (s' : T') :
    ambEmbedC M k *ᵥ Evaluation.Frames.tensorVec g
      (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1))) =
      fun a => g a.1 * star (cornerUR charts a.2.1 s) * hostZChartR charts (a.2.2.1, a.2.2.2.1) w0 *
        cornerUR charts a.2.2.2.2 s' := by
  funext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (a.1, (s, (w0, s')))]
  · simp [ambEmbedC, Evaluation.Frames.tensorVec]; ring
  · rintro ⟨g', ⟨s1, ⟨w, s2⟩⟩⟩ _ h
    simp only [ambEmbedC, Matrix.of_apply, Evaluation.Frames.tensorVec, Pi.single_apply]
    by_cases h1 : a.1 = g'
    · subst h1
      by_cases h2 : s1 = s
      · by_cases h3 : w = w0
        · have h4 : s2 ≠ s' := fun h4 => h (by rw [h2, h3, h4])
          simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp

theorem hostJ_eqColumn (s : T') (w0 : ZZ) (s' : T') :
    hostJColumn M k r s w0 s' = Evaluation.Frames.tensorVec pR
      (fun j : Fin q × Fin q => star (cornerUR charts j.1 s) * hostZChartR charts (j.1, j.2) w0 *
        cornerUR charts j.2 s') := by
  rw [hostJColumn, iotaV_eqC, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ambEmbed_mulVec_tvColumn]
  funext ⟨g, j⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (j.1, (j.1, (j.2, j.2))))]
  · simp only [conjTranspose_apply, kroneckerMap_apply, gradR_refC M k r, Matrix.diagonal_apply_eq, deltaTwo_applyC, if_true,
      Evaluation.Frames.tensorVec, placeOne, listGamma, slotPoint]
    split_ifs <;> simp
  · rintro ⟨g', a⟩ _ h
    simp only [conjTranspose_apply, kroneckerMap_apply, gradR_refC M k r, deltaTwo_applyC]
    by_cases h1 : g' = g
    · subst h1
      have h2 : a ≠ (j.1, (j.1, (j.2, j.2))) := fun h2 => h (by rw [h2])
      simp [h2]
    · simp [Matrix.diagonal_apply_ne _ h1]
  · simp

/-! ### `Θ` on the column of `Φ` -/

theorem hostCut_termColumn (t0 : ListTupC M k) (s : T') (w0 : ZZ) (s' : T') :
    glueSourceCutColumn M k r [] true false [] *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s')) (hostVbarColumn M k r s') =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s'))
        (hostVbarColumn M k r s') := by
  have hc : glueSourceCutColumn M k r [] true false [] =
      (returning (mirrorKindCharts M) (listL k) pR [true] ⊗ₖ transferProjC M k r) ⊗ₖ
        returning (mirrorKindCharts M) (listL k) pR [false] := rfl
  have h1 : returning (mirrorKindCharts M) (listL k) pR [true] *ᵥ hostUColumn M k r t0 s = hostUColumn M k r t0 s := by
    rw [hostUColumn, Matrix.mulVec_mulVec, (legTheta_dataColumn M k r true).Q_mul]
  have h2 : transferProjC M k r *ᵥ hostJColumn M k r s w0 s' = hostJColumn M k r s w0 s' := by
    rw [hostJColumn, Matrix.mulVec_mulVec, (transferThetaC_data M k r).Q_mul]
  have h3 : returning (mirrorKindCharts M) (listL k) pR [false] *ᵥ hostVbarColumn M k r s' = hostVbarColumn M k r s' := by
    rw [hostVbarColumn, Matrix.mulVec_mulVec, (legTheta_dataColumn M k r false).Q_mul]
  rw [hc, kron_mulVec_tv, kron_mulVec_tv, h1, h2, h3]

/-- The coefficients `f(j₁, j₂) = U'_m(j₁, s) G'((j₁, j₂), z) Ū'_m(j₂, s')` of the vector of `𝒥'`. -/
abbrev hostFColumn (s : T') (w0 : ZZ) (s' : T') : Fin q × Fin q → ℂ :=
  fun j => star (cornerUR charts j.1 s) * hostZChartR charts (j.1, j.2) w0 * cornerUR charts j.2 s'

theorem listLeft_pR_eq_gradRColumn :
    listLeft (OF) (listL k) pR = gradR (OF) (listL k) r (refCC M) :=
  (listLeft_pRColumn M k r).trans (gradR_refC M k r).symm

theorem gradR_hostListColumn (t0 : ListTupC M k) (x : (OF).X false) :
    gradR (OF) (listL k) r x *ᵥ hostListColumn M k r t0 = if x = refCC M then hostListColumn M k r t0 else 0 := by
  rw [hostListColumn, listLeft_pR_eq_gradRColumn M k r, Matrix.mulVec_mulVec, gradR_mul]
  split_ifs with h
  · rw [h]
  · exact Matrix.zero_mulVec _

theorem gradR_pRColumn : gradR (OF) (listL k) r (refCC M) *ᵥ pR = pR := by
  rw [← listLeft_pR_eq_gradRColumn M k r]; exact listLeft_pR_mulVecColumn M k r

/-- **The entry of the transfer wire at `rsup` fixes the coefficients of the vector of `𝒥'`.** -/
theorem blockAA_hostFColumn (s : T') (w0 : ZZ) (s' : T') :
    passageBlock ((M.AR.tensor M.AR).pass false) (refCC M) (refCC M) *ᵥ
      hostFColumn (charts := charts) s w0 s' = hostFColumn (charts := charts) s w0 s' := by
  have h := hostJ_eqColumn M 1 0 s w0 s'
  have hJ : transferProjC M 1 0 *ᵥ hostJColumn M 1 0 s w0 s' = hostJColumn M 1 0 s w0 s' := by
    rw [hostJColumn, Matrix.mulVec_mulVec, (transferThetaC_data M 1 0).Q_mul]
  rw [h, transferProj_eqC, kron_mulVec_tv, gradR_pRColumn] at hJ
  funext j
  have e := congrFun hJ ((fun _ => refCC M : ListTupC M 1), j)
  simp only [Evaluation.Frames.tensorVec, placeOne, listGamma, slotPoint, if_true, one_mul] at e
  exact e

theorem passageBlock_strOneColumn (h : (OF).X false) :
    passageBlock (((mirrorKindCharts M).strCarrier [true]).pass false) h (refCC M) =
      passageBlock (M.R1.pass false) h (refCC M) ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ) := by
  change passageBlock (successiveCarrierPassage (M.R1.pass false) ((CodeFamily.Carrier.unitC (OF)).pass false)) h
    (refCC M) = _
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single h]
  · rw [Carrier.unitC_block, if_pos rfl]
  · intro g _ hg; rw [Carrier.unitC_block, if_neg (Ne.symm hg), Matrix.kronecker_zero]
  · simp

theorem blockL1_UColumn (h : (OF).X false) :
    passageBlock (M.R1.pass false) h (refCC M) * cornerUR charts =
      if h = refCC M then cornerUR charts else 0 := by
  have hZ := legZ_UColumn M true
  change cornerZR charts * cornerUR charts = cornerUR charts at hZ
  nth_rewrite 1 [← hZ]
  rw [← Matrix.mul_assoc, (cornerProjR_block M).2.2.2.1 h (refCC M)]
  split_ifs
  · exact hZ
  · exact Matrix.zero_mul _

/-- **The right action of `p` fixes the vector of `V_(R,-1) ⊗ A A`** made of the corner and the coefficients
of `𝒥'`. -/
theorem adjRight_hostXJColumn (t0 : ListTupC M k) (s : T') (w0 : ZZ) (s' : T') :
    adjRight (OF) (listL k) (((mirrorKindCharts M).strCarrier [true]).tensor (M.AR.tensor M.AR)) pR *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0)
          (Evaluation.Frames.tensorVec (fun y : strType q [true] => cornerUR charts y.1 s)
            (hostFColumn (charts := charts) s w0 s')) =
      Evaluation.Frames.tensorVec (hostListColumn M k r t0)
          (Evaluation.Frames.tensorVec (fun y : strType q [true] => cornerUR charts y.1 s)
            (hostFColumn (charts := charts) s w0 s')) := by
  rw [adjRight_grad (OF) (listL k) r _ (refCC M), gradMat, Matrix.sum_mulVec]
  simp only [kron_mulVec_tv, gradR_hostListColumn]
  rw [Finset.sum_eq_single (refCC M)]
  · rw [if_pos rfl]
    congr 1
    have hx : (fun y : Fin q × strType q [] => cornerUR charts y.1 s) =
        Evaluation.Frames.tensorVec (cornerUR charts *ᵥ Pi.single s 1) (fun _ : strType q [] => 1) := by
      funext ⟨y, u⟩
      simp [Evaluation.Frames.tensorVec, Matrix.mulVec, dotProduct, Pi.single_apply]
    have key : ∀ h, (passageBlock (((mirrorKindCharts M).strCarrier [true]).pass false) h (refCC M))ᴴ *ᵥ
        (fun y : strType q [true] => cornerUR charts y.1 s) =
          if h = refCC M then (fun y : strType q [true] => cornerUR charts y.1 s) else 0 := by
      intro h
      rw [passageBlock_strOneColumn M h]
      change ((passageBlock (M.R1.pass false) h (refCC M) ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ))ᴴ *ᵥ
          (fun y : Fin q × strType q [] => cornerUR charts y.1 s)) =
        (if h = refCC M then (fun y : Fin q × strType q [] => cornerUR charts y.1 s) else 0)
      rw [hx, conjTranspose_kronecker, conjTranspose_one, kron_mulVec_tv, Matrix.one_mulVec,
        ((M.R1.magic false).hermitian _ _).eq, Matrix.mulVec_mulVec, blockL1_UColumn]
      split_ifs
      · rfl
      · rw [Matrix.zero_mulVec]; funext p; simp [Evaluation.Frames.tensorVec]
    rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, conjTranspose_sum, Matrix.sum_mulVec]
    simp only [conjTranspose_kronecker, kron_mulVec_tv, key]
    rw [Finset.sum_eq_single (refCC M)]
    · rw [if_pos rfl, (((M.AR.tensor M.AR).magic false).hermitian _ _).eq, blockAA_hostFColumn]
    · intro h _ hh
      rw [if_neg hh]
      funext p; simp [Evaluation.Frames.tensorVec]
    · simp
  · intro x _ hx
    rw [if_neg hx]
    funext p; simp [Evaluation.Frames.tensorVec]
  · simp

/-- The vector of `V_(R,-1) ⊗ (A A) ⊗ V_(R,1)` that the contraction reads: `Ū'_m(·, s) ⊗ f ⊗ U'_m(·, s')`. -/
abbrev hostTColumn (s : T') (w0 : ZZ) (s' : T') : (strType q [true] × (Fin q × Fin q)) × strType q [false] → ℂ :=
  fun x => cornerUR charts x.1.1.1 s * hostFColumn (charts := charts) s w0 s' x.1.2 *
    star (cornerUR charts x.2.1 s')

/-- **`Θ` on a term of the column of `Φ`**: the cuts and the concatenations leave the lists `L_p e_g`, and
what remains is the contraction. -/
theorem gluing_hostTermColumn (t0 : ListTupC M k) (s : T') (w0 : ZZ) (s' : T') :
    gluingC M k r [] true false [] *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s')) (hostVbarColumn M k r s') =
      returning (mirrorKindCharts M) (listL k) pR [true, false] *ᵥ (glueDColumn M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0) (hostTColumn (charts := charts) s w0 s')) := by
  rw [gluing_eq_piecesColumn, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hostCut_termColumn]
  congr 2
  have hu : adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier [true]) pR *ᵥ hostUColumn M k r t0 s =
      hostUColumn M k r t0 s := by
    have h1 : returning (mirrorKindCharts M) (listL k) pR [true] *ᵥ hostUColumn M k r t0 s = hostUColumn M k r t0 s := by
      rw [hostUColumn, Matrix.mulVec_mulVec, (legTheta_dataColumn M k r true).Q_mul]
    rw [← h1, Matrix.mulVec_mulVec, adjRight_returningColumn]
  rw [glueConcat_eqColumn, ← Matrix.mulVec_mulVec, kron_mulVec_tv, Matrix.one_mulVec]
  have hJ := hostJ_eqColumn M k r s w0 s'
  have hV := hostV_eqColumn M k r s'
  change concatGen (listL k) (((mirrorKindCharts M).strCarrier [true]).tensor (M.AR.tensor M.AR))
      (Y := strType q [false]) *ᵥ Evaluation.Frames.tensorVec
        (concatGen (listL k) ((mirrorKindCharts M).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
          Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s')) (hostVbarColumn M k r s') = _
  rw [hJ, concatGen_mulVec_tv_list, hu, hostU_eqColumn, hV, ← hostU_eqColumn]
  have hw : (fun z : ListTupC M k × (strType q [true] × (Fin q × Fin q)) =>
      hostUColumn M k r t0 s (z.1, z.2.1) * hostFColumn (charts := charts) s w0 s' z.2.2) =
      Evaluation.Frames.tensorVec (hostListColumn M k r t0)
        (Evaluation.Frames.tensorVec (fun y : strType q [true] => cornerUR charts y.1 s)
          (hostFColumn (charts := charts) s w0 s')) := by
    funext z
    rw [hostU_eqColumn]
    simp only [Evaluation.Frames.tensorVec, mul_assoc]
  rw [hw, concatGen_mulVec_tv_list, adjRight_hostXJColumn]
  funext z
  simp only [Evaluation.Frames.tensorVec, hostTColumn, mul_assoc]

/-! ### The contraction and the cut of the host -/

include M in
theorem cornerZ_diagColumn (y : Fin q) :
    ∑ s, cornerUR charts y s * star (cornerUR charts y s) = lamRColumn pair := by
  have h := Rv_leftBlock_out_diag M (refCC M) y
  rw [(cornerProjR_block_dual M).1] at h
  show _ = (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹
  rw [← h, Matrix.transpose_apply, cornerZR, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply]

theorem hostStrChart_colColumn (t0 : ListTupC M k) (w0 : ZZ) :
    hostStrChartC M k r *ᵥ Pi.single (t0, w0) 1 =
      Evaluation.Frames.tensorVec (hostListColumn M k r t0) (fun y => hostZChartR charts (hostStrEquiv (q := q) y) w0) := by
  rw [hostStrChartC, single_prod_eq, kron_mulVec_tv]
  congr 1
  funext y
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The contraction of the two cups**: summed over the cups, the contraction of `Ū'_m ⊗ f ⊗ U'_m` is
`λ'² G'`. -/
theorem glueD_hostSumColumn (t0 : ListTupC M k) (w0 : ZZ) :
    ∑ s, ∑ s', glueDColumn M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0) (hostTColumn (charts := charts) s w0 s') =
      (lamRColumn pair ^ 2) • (hostStrChartC M k r *ᵥ Pi.single (t0, w0) 1) := by
  rw [hostStrChart_colColumn]
  simp only [glueDColumn, kron_mulVec_tv, Matrix.one_mulVec, ← tv_sum_right]
  funext ⟨g, y⟩
  simp only [Pi.smul_apply, Evaluation.Frames.tensorVec, smul_eq_mul]
  have e : ∀ T : (strType q [true] × (Fin q × Fin q)) × strType q [false] → ℂ,
      (thetaContract (q := q) [] true false [] *ᵥ T) y = T (glueEmb [] true false [] y) := by
    intro T
    simp only [Matrix.mulVec, dotProduct, thetaContract_eq_emb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, e]
  have g1 : (glueEmb [] true false [] y).1.1.1 = y.1 := rfl
  have g2 : (glueEmb [] true false [] y).1.2 = (y.1, y.2.1) := rfl
  have g3 : (glueEmb [] true false [] y).2.1 = y.2.1 := rfl
  have g4 : hostStrEquiv (q := q) y = (y.1, y.2.1) := rfl
  simp only [hostTColumn, hostFColumn, g1, g2, g3, g4]
  set y1 := y.1
  set y2 := y.2.1
  have e2 : ∀ s s', cornerUR charts y1 s *
      (star (cornerUR charts y1 s) * hostZChartR charts (y1, y2) w0 * cornerUR charts y2 s') *
        star (cornerUR charts y2 s') =
      (cornerUR charts y1 s * star (cornerUR charts y1 s)) *
        (cornerUR charts y2 s' * star (cornerUR charts y2 s')) * hostZChartR charts (y1, y2) w0 := by
    intro s s'; ring
  simp only [e2, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [cornerZ_diagColumn M y1, cornerZ_diagColumn M y2]
  ring

/-- **The mirror string `V_(R,-1) V_(R,1)` returning to `p` contains the host**:
`l(p) r(p) (L_p ⊗ G') = L_p ⊗ G'`. -/
theorem returning_hostStrChartColumn :
    returning (mirrorKindCharts M) (listL k) pR [true, false] * hostStrChartC M k r = hostStrChartC M k r := by
  set G' : Matrix (strType q [true, false]) (T' × Fin q) ℂ := (hostZChartR charts).submatrix (hostStrEquiv (q := q)) id
    with hG'
  have hH : hostStrChartC M k r = ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G') *
      (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hostStrChartC]
  have ey : ∀ (y : strType q [true, false]) (w : T' × Fin q), G' y w =
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChartR charts :
        Matrix (strType q [true, false]) (T' × Fin q) ℂ) y w := by
    intro y w
    rcases y with ⟨y1, y2, u⟩
    cases u
    change hostZChartR charts (y1, y2) w =
      ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
        hostZChartR charts x w
    rw [Finset.sum_eq_single (y1, y2)]
    · simp [strRightUnit, Matrix.one_apply]
    · rintro ⟨a, b⟩ _ hab
      by_cases ha : y1 = a
      · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
        simp [strRightUnit, Matrix.one_apply, hb]
      · simp [strRightUnit, Matrix.one_apply, ha]
    · simp
  have hom : Carrier.Hom (M.DR.tensor M.AL) ((mirrorKindCharts M).strCarrier [true, false]) G' := by
    have h := M.chartR_hom.comp ((Carrier.Hom.id M.R1).kron (hom_strRightUnit M.Rv))
    have e : G' = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChartR charts :
        Matrix (strType q [true, false]) (T' × Fin q) ℂ) := by
      funext y w
      exact ey y w
    rw [e]
    exact h
  have hc := adjRight_carrierHom (listL k) _ _ G' hom pR
  have hP := (host_algebraR M k r).2.2.2.2.2.2.1
  have hl : adjLeft (Y := strType q [true, false]) (OF) (listL k) pR *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G') =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G') * adjLeft (Y := ZZ) (OF) (listL k) pR := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [hH]
  unfold returning returnProj
  calc adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier [true, false]) pR *
        (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G') * (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)))
      = adjLeft (OF) (listL k) pR * (adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier [true, false]) pR *
          ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G')) * (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G') *
          (returnProj (OF) (listL k) (M.DR.tensor M.AL) pR * (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ))) := by
        rw [← hc, ← Matrix.mul_assoc, hl, returnProj]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hP, ← mul_kronecker_mul, listLeft_pR_idemColumn M k r, Matrix.one_mul]

/-! ### The host clause -/

/-- **`Θ Φ = λ'² (L_p ⊗ G')`.** -/
theorem gluing_hostPhiColumn :
    gluingConsColumn M k r true false [] * hostPhiColumn M k r = (lamRColumn pair ^ 2) • hostStrChartC M k r := by
  refine Matrix.ext_of_mulVec_single fun ⟨t0, w0⟩ => ?_
  rw [← Matrix.mulVec_mulVec, hostPhi_colColumn, Matrix.smul_mulVec]
  simp only [Matrix.mulVec_sum]
  have hterm : ∀ s s', gluingConsColumn M k r true false [] *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec (hostUColumn M k r t0 s) (hostJColumn M k r s w0 s')) (hostVbarColumn M k r s') =
      returning (mirrorKindCharts M) (listL k) pR [true, false] *ᵥ (glueDColumn M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0) (hostTColumn (charts := charts) s w0 s')) :=
    fun s s' => gluing_hostTermColumn M k r t0 s w0 s'
  simp only [hterm]
  rw [show (∑ s, ∑ s', returning (mirrorKindCharts M) (listL k) pR [true, false] *ᵥ (glueDColumn M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0) (hostTColumn (charts := charts) s w0 s'))) =
      returning (mirrorKindCharts M) (listL k) pR [true, false] *ᵥ ∑ s, ∑ s', glueDColumn M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostListColumn M k r t0) (hostTColumn (charts := charts) s w0 s') by
    simp only [Matrix.mulVec_sum]]
  rw [glueD_hostSumColumn, Matrix.mulVec_smul, Matrix.mulVec_mulVec, returning_hostStrChartColumn]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
include hfin

/-- **The host** (Lemma 15.39, 7g on the other side): for the mirror string `V_(R,-1) V_(R,1)` the passage of
the fine classes of columns is the passage `c_{Z'}` of the host of the mirror leg, carried by the list algebra
beside it, read through the chart `L_p ⊗ G'` of the host. -/
theorem stringPass_hostColumn (hk : 0 < k) : StringPassagesHostC M k r (stringPassColumn M k r) := by
  have ih := stringPassAux_lawsColumn M k r hfin hk [] false
  have hJ := transferPassC_onRange M k r hfin
  have hJa := transferPass_actionsC M k r hfin
  have hJt := transferPass_lettersC M k r hfin
  have h1 := legPass_onRangeColumn M k r true
  have hE := gluingSource_commutesColumn (S₀ := []) h1 hJ ih.onRange (fun η a e => (legPass_actionsColumn M k r true η a e).2)
    (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2) ih.left (legPass_lastColumn M k r true) hJt.1 hJt.2
    ih.first
  have hD : ThetaData (lamRColumn pair ^ 2) (gluingConsColumn M k r true false [])
      (returning (mirrorKindCharts M) (listL k) pR (true :: false :: []))
      (gluingSourceGramColumn M k r [] true false []) (gluingSourceProjColumn M k r [] true false []) :=
    gluing_thetaDataColumn M k r [] true false [] hk
  have hc : thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r true false []) (hostSrcPassColumn M k r) *
      ((1 : Matrix T' T' ℂ) ⊗ₖ gluingConsColumn M k r true false []) =
      (gluingConsColumn M k r true false [] ⊗ₖ (1 : Matrix T' T' ℂ)) * hostSrcPassColumn M k r := hD.commutes hE
  have hΦ := hostPhi_commutesColumn M k r hfin
  unfold CommutesPass at hΦ
  have hκ : lamRColumn pair ^ 2 ≠ 0 := pow_ne_zero 2 lamR_ne_zeroColumn
  have hH : hostStrChartC M k r = (lamRColumn pair ^ 2)⁻¹ • (gluingConsColumn M k r true false [] * hostPhiColumn M k r) := by
    rw [gluing_hostPhiColumn, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  unfold StringPassagesHostC
  have hs : stringPassColumn M k r [true, false] =
      thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r true false []) (hostSrcPassColumn M k r) := by
    simp only [stringPassColumn, stringPassAuxColumn]
  rw [hs]
  rw [hH, kronecker_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, ← oneKron_mul_oneKron,
    ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hΦ, ← Matrix.mul_assoc, kronOne_mul_kronOne]

end Corner
end SymPlGH.Paper.Section15Steps
