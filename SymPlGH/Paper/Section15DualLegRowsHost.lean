module

public import SymPlGH.Paper.Section15StepsBothSidesRows
public import SymPlGH.Paper.Section15StepsBothSidesStrip
public import SymPlGH.Paper.Section15DualLegRowsChart
public import SymPlGH.Evaluation.Odd.Structure.HostTraceRange
public import SymPlGH.Paper.Section15StepsBothSidesJunctionRows
public import SymPlGH.Paper.Section15StepsCapsUncutRowsMirrorCup
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart
public import SymPlGH.Paper.Section15DualLegContractionRowsCore
public import SymPlGH.Paper.Section15StepsLiftsContractionRowsHost
public import SymPlGH.Paper.Section15StepsLiftsContractionRowsStrip

/-!
# Lemma 15.17(a): the host of the doubled wire `Vᵛ V` of the dual leg, for the fine classes of rows

With the dual leg in the place of the leg, the doubled wire is `Vᵛ V`, and the host `Z = D_L ⊗ A_R` is read through
the conjugate chart `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V`. As for `V Vᵛ` (Lemma 15.35), `G'_L` fills the cut of `Vᵛ V`: the
entry at the reference class of the passage of the coarse classes of columns through `Vᵛ V` is a projection, it
fixes the range of the isometry `G'_L`, and its trace is `|S| q`, since every block of `V` has trace `|S|` and those
of `Vᵛ` are their transposes. So the passage `u` of the fine classes of rows through `Vᵛ V`, which lies on the
range of that projection, restricts to a passage `c'_Z` of the host read through `G'_L` (`hostZPassT`), and
`u (1 ⊗ G'_L) = (G'_L ⊗ 1) c'_Z` (`stripPass_hostT`).

* `trace_tensorMate_block_swap`: the blocks of `O_R` through `Lv ⊗ L1` have trace `|S| |I|`;
* `hostChartStrT`, `hostChartStrT_eq`, `hostChartStrT_hom`, `hostChartStrT_iso`;
* `blockHostT_trace`, `blockHostT_eq`, `refBlock_hostT`: the host fills the cut of `Vᵛ V`;
* `hostZPassT`, `stripPass_hostT`.

Paper: Lemma 15.17(a); Lemma 15.35; Lemma 15.39.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The blocks of `O_R` through `Lv ⊗ L1` have trace `|S| |I|`.** -/
theorem trace_tensorMate_block_swap (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) {N : ℕ}
    (hN : 1 ≤ N) (laws : ChargedDualLaws (transportCodePassage (normalizedSource H) C.chargedPassage) N)
    (b x : Fin (Fintype.card I / S.card)) :
    (passageBlock (successiveCarrierPassage
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1))
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)) b x).trace =
      (S.card : ℂ) * Fintype.card I := by
  rw [passageBlock_successiveCarrierPassage, Matrix.trace_sum]
  have hterm : ∀ h : Fin (Fintype.card I / S.card),
      (passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1)) h x ⊗ₖ
        passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
          b h).trace = (S.card : ℂ) * S.card := by
    intro h
    rw [Matrix.trace_kronecker, SymPlGH.Evaluation.Odd.passageBlock_mate hN laws, Matrix.trace_transpose,
      F.trace_transportedBlock hadamard, F.trace_transportedBlock hadamard]
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h' : (S.card : ℂ) * ((Fintype.card I / S.card : ℕ) : ℂ) = Fintype.card I := by
    rw [← Nat.cast_mul, card_mul_classCount C]
  rw [← h']
  ring

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The cap of `V Vᵛ` in the middle of `Vᵛ V Vᵛ V` is the uncut cap of the leg** on the two middle letters. -/
theorem capCoreK'_eq_capStr {q : ℕ} :
    capCoreK' (q := q) [false] [true] [false, true] rfl = capStr (q := q) [false] [true] true := by
  ext ⟨a1, a2, u⟩ ⟨b1, b2, b3, b4, v⟩
  cases u; cases v
  change (if ((a1, ()) : Fin q × Unit) = (b1, ()) ∧ b2 = b3 ∧ ((a2, ()) : Fin q × Unit) = (b4, ())
      then (1 : ℂ) else 0) =
    (if ((a1, ()) : Fin q × Unit) = (b1, ()) then (1 : ℂ) else 0) *
      ((if b2 = b3 then (1 : ℂ) else 0) * (if ((a2, ()) : Fin q × Unit) = (b4, ()) then (1 : ℂ) else 0))
  by_cases h1 : ((a1, ()) : Fin q × Unit) = (b1, ()) <;> by_cases h2 : b2 = b3 <;>
    by_cases h3 : ((a2, ()) : Fin q × Unit) = (b4, ()) <;> simp [h1, h2, h3]

/-- The cap of `V Vᵛ` at the junction of two copies of `Vᵛ V`, in the coordinates of the string `Vᵛ V`. -/
abbrev capAppHostT {q : ℕ} : Matrix (strType q [false, true]) (strType q [false, true] × strType q [false, true]) ℂ :=
  capAppK' (q := q) [false] [true]

/-- The uncut cap of `V Vᵛ` on the two middle letters of `Vᵛ V Vᵛ V`. -/
abbrev capStrHostT {q : ℕ} : Matrix (strType q [false, true]) (strType q [false, true, false, true]) ℂ :=
  capStr (q := q) [false] [true] true

/-- The concatenation of two copies of `Vᵛ V`. -/
abbrev appendCoreHostT {q : ℕ} : Matrix (strType q [false, true, false, true]) (strType q [false, true] × strType q [false, true]) ℂ :=
  appendCore (q := q) [false, true] [false, true] [false, true, false, true] rfl

/-- The cap of `V Vᵛ` at the junction is the uncut cap after the concatenation. -/
theorem capAppHostT_eq {q : ℕ} : capAppHostT (q := q) = capStrHostT (q := q) * appendCoreHostT (q := q) := by
  show capCoreK' (q := q) [false] [true] ([false] ++ [true]) rfl *
    appendCore (q := q) ([false] ++ [true]) (false :: [true]) ([false] ++ (true :: false :: [true]))
      (append_cap_junctionK' [false] [true]) = _
  erw [capCoreK'_eq_capStr]
  rfl

section Strip

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

/-- The coordinates of `End(Vᵛ)`, as the string `Vᵛ V`. -/
def hostStrEquivT : strType q [false, true] ≃ Fin q × Fin q :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)

/-- **The conjugate chart of the host in the coordinates of the string `Vᵛ V`.** -/
abbrev hostChartStrT (_M : pair.ShoreMatrices C finite S.charts) :
    Matrix (strType q [false, true]) (pair.rightSupport × Fin q) ℂ :=
  (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)).submatrix (hostStrEquivT (q := q)) id

theorem hostChartStrT_eq :
    hostChartStrT M = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) *
      outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) :
        Matrix (strType q [false, true]) (pair.rightSupport × Fin q) ℂ) := by
  ext ⟨y1, y2, u⟩ w
  cases u
  change outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) (y1, y2) w =
    ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
      outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) x w
  rw [Finset.sum_eq_single (y1, y2)]
  · simp [strRightUnit]
  · rintro ⟨a, b⟩ _ hab
    by_cases ha : y1 = a
    · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
      simp [strRightUnit, Matrix.one_apply, hb]
    · simp [strRightUnit, ha]
  · simp

/-- **The conjugate chart of the host is a map of carriers** into the string `Vᵛ V`. -/
theorem hostChartStrT_hom :
    Carrier.Hom (M.DL.tensor M.AR) ((shoreKindCharts M).strCarrier [false, true]) (hostChartStrT M) := by
  have hK : Carrier.Hom (M.Lv.tensor M.L1) ((shoreKindCharts M).strCarrier [false, true])
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) :=
    (Carrier.Hom.id M.Lv).kron (hom_strRightUnit M.L1)
  rw [hostChartStrT_eq]
  exact M.chartT_hom.comp hK

include M in
/-- The conjugate chart of the host in the coordinates of the string is an isometry. -/
theorem hostChartStrT_iso : (hostChartStrT M)ᴴ * hostChartStrT M = 1 := by
  rw [hostChartStrT, conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (hostStrEquivT (q := q)),
    M.chartT_iso]
  simp

/-- The entry of the passage of the coarse classes of columns through `Vᵛ ⊗ V` at the reference class. -/
abbrev blockHostT : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  passageBlock ((M.Lv.tensor M.L1).pass true) (refC M) (refC M)

theorem blockHostT_trace : (blockHostT M).trace = (Fintype.card (pair.rightSupport × Fin q) : ℂ) := by
  have h : (blockHostT M).trace = (pair.rightSupport.card : ℂ) * Fintype.card (Fin q) := by
    rw [blockHostT, CodeFamily.Carrier.tensor_pass, M.Lv_true, M.L1_true]
    exact S.charts.rightForm.trace_tensorMate_block_swap M.hadamard C.entryPositive
      (pair.outerChargedPassage_dualLaws C finite S.charts).2.2.1 _ _
  exact h.trans (by simp [Fintype.card_prod, Fintype.card_coe])

/-- **`B_{Vᵛ V}(c, c) = G'_L G'_L^*`**: the entry at the reference class of the passage of the coarse classes of
columns through `Vᵛ V` is the projection onto the range of the conjugate chart. -/
theorem blockHostT_eq :
    blockHostT M = outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) *
      (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))ᴴ := by
  set B := blockHostT M
  set G := outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)
  have hBG : B * G = G := by
    have h := M.chartT_hom true (refC M) (refC M)
    rw [M.host_point (refC M), ite_eq_left rfl, Matrix.mul_one] at h
    exact h
  have hBh : Bᴴ = B := ((M.Lv.tensor M.L1).magic true).hermitian _ _
  have hBB : B * B = B := (((M.Lv.tensor M.L1).magic true).rowProduct _ _ _).trans (ite_eq_left rfl)
  have hGG : Gᴴ * G = 1 := M.chartT_iso
  set Pm := G * Gᴴ
  have hBP : B * Pm = Pm := by rw [← Matrix.mul_assoc, hBG]
  have hPB : Pm * B = Pm := by
    have := congrArg conjTranspose hBP
    rwa [conjTranspose_mul, hBh, show Pmᴴ = Pm by simp [Pm, conjTranspose_mul]] at this
  have hPh : Pmᴴ = Pm := by simp [Pm, conjTranspose_mul]
  have hPP : Pm * Pm = Pm := by
    rw [show Pm * Pm = G * (Gᴴ * G) * Gᴴ by simp only [Pm, Matrix.mul_assoc], hGG, Matrix.mul_one]
  have hD : (B - Pm) * (B - Pm) = B - Pm := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBB, hBP, hPB, hPP]; abel
  have hDh : (B - Pm)ᴴ = B - Pm := by rw [conjTranspose_sub, hBh, hPh]
  have htr : (B - Pm).trace = 0 := by
    rw [trace_sub, blockHostT_trace, trace_mul_comm, hGG, trace_one, sub_self]
  have hz : B - Pm = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hDh, hD, htr]
  exact sub_eq_zero.mp hz

/-- **The host fills the cut of `Vᵛ V`**: `B_R = G̃' G̃'^*` in the coordinates of the string. -/
theorem refBlock_hostT : refBlock M [false, true] = hostChartStrT M * (hostChartStrT M)ᴴ := by
  set K : Matrix (strType q [false, true]) (Fin q × Fin q) ℂ :=
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q) with hK
  have hom : Carrier.Hom (M.Lv.tensor M.L1) ((shoreKindCharts M).strCarrier [false, true]) K :=
    (Carrier.Hom.id M.Lv).kron (hom_strRightUnit M.L1)
  have hKK : K * Kᴴ = 1 := by
    change ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q))ᴴ = (1 : Matrix (Fin q × (Fin q × Unit)) _ ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, strRightUnit_coiso,
      Matrix.one_kronecker_one]
  have hb := hom true (refC M) (refC M)
  rw [refBlock_eq, hostChartStrT_eq]
  change _ = (K * outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)) *
    (K * outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))ᴴ
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc K, ← blockHostT_eq M]
  calc passageBlock (((shoreKindCharts M).strCarrier [false, true]).pass true) (refC M) (refC M)
      = passageBlock (((shoreKindCharts M).strCarrier [false, true]).pass true) (refC M) (refC M) * (K * Kᴴ) := by
        rw [hKK, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hb]

/-- **The passage `c'_Z` of the fine classes of rows through the host read through the conjugate chart**:
the passage through `Vᵛ V` carried across `G'^*`. -/
def hostZPassT : Matrix ((pair.rightSupport × Fin q) × pair.rightSupport)
    (pair.rightSupport × (pair.rightSupport × Fin q)) ℂ :=
  thetaPass 1 (hostChartStrT M)ᴴ (stripPass M [false, true])

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))
include hfin

/-- **For `Vᵛ V` the passage `u` is the passage `c'_Z` of the host**, read through the conjugate chart `G'_L`. -/
theorem stripPass_hostT :
    stripPass M [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostChartStrT M) =
      (hostChartStrT M ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * hostZPassT M := by
  have hR := (stripPass_onRange M hfin [false, true]).2.2.1
  have h : CommutesPass (hostZPassT M) (stripPass M [false, true]) (hostChartStrT M) := by
    rw [commutesPass_iff_block]
    intro a b
    rw [hostZPassT, passageBlock_thetaPass, inv_one, one_smul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← refBlock_hostT M, (hR a b).2]
  exact h

omit hfin in
/-- The contraction `ε′_{Vᵛ,V}` in the coordinates of the string `Vᵛ V`. -/
abbrev stripCapHostT : Matrix (strType q [false, true]) (strType q [false, true] × strType q [false, true]) ℂ :=
  stripCapK' M [false] [true]

/-- **The junction at one number on the strings**: the concatenation cut by the place,
`B_{T T'} ε (B_T ⊗ B_{T'})`, commutes with the passages `u` (Lemma 15.38, 7g). -/
theorem strip_junction_commutes (T T' : List Bool) :
    CommutesPass (successiveCarrierPassage (stripPass M T) (stripPass M T')) (stripPass M (T ++ T'))
      (refBlock M (T ++ T') * (appendCore (q := q) T T' (T ++ T') rfl * (refBlock M T ⊗ₖ refBlock M T'))) := by
  set p1 := placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass with hp1
  have hon : ∀ T₀, PassageOnRange (returning (shoreKindCharts M) (listR 1) p1 T₀) (stringPass M 1 0 T₀) :=
    fun T₀ => stringPass_onRange M 1 0 hfin Nat.one_pos T₀
  have hk : CommutesPass (successiveCarrierPassage (stringPass M 1 0 T) (stringPass M 1 0 T'))
      (stringPass M 1 0 (T ++ T'))
      (strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T')) :=
    stringPass_junction M 1 0 hfin Nat.one_pos T T'
  have hR1 : returning (shoreKindCharts M) (listR 1) p1 (T ++ T') * (strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T')) =
      strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T') := by
    rw [← Matrix.mul_assoc]
    exact returning_strConcat M 1 0 T T'
  have hs := commutesPass_succ_theta (stripTheta_data M T) (stripTheta_data M T') (stripTheta_data M (T ++ T'))
    (hon T).commutesPass_proj (hon T').commutesPass_proj hR1 hk
  rw [strip_junction] at hs
  exact hs

omit hfin in
/-- The conjugate chart of the host lies in the cut of `Vᵛ V`. -/
theorem refBlock_hostChartT : refBlock M [false, true] * hostChartStrT M = hostChartStrT M := by
  rw [refBlock_hostT, Matrix.mul_assoc, hostChartStrT_iso, Matrix.mul_one]

omit hfin in
/-- The cap of `V Vᵛ` at the junction of two copies of `Vᵛ V`, on two copies of the conjugate chart, is the product of
matrices of `End(Vᵛ)`. -/
theorem capAppK'_host :
    capAppHostT (q := q) * (hostChartStrT M ⊗ₖ hostChartStrT M) =
      (hostProdMat (q := q) * (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) ⊗ₖ
        outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))).submatrix
        (hostStrEquivT (q := q)) id := by
  have hs : capAppHostT (q := q) = ∑ c : Fin q, funMat (capPickK' (q := q) [false] [true] c) := capApp_eq_sumK' [false] [true]
  ext a z
  rw [hs, hostProdMat_eq_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [funMat_mul_apply, funMat_mul_apply]
  rfl

omit hfin in
/-- **The contraction `ε′_{Vᵛ,V}` on two copies of the conjugate chart** is `a^{1/2} G'_L m'_Z`. -/
theorem stripCapK'_host :
    stripCapHostT M * (hostChartStrT M ⊗ₖ hostChartStrT M) =
      chartUnitScale (Fin q) pair.rightSupport • (hostChartStrT M * M.hostMulT) := by
  have hB := refBlock_hostChartT M
  have hm := M.chartT_mul_hostMulT
  have hs := M.shoreScale_ne
  have hm' : hostProdMat (q := q) * (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) ⊗ₖ
      outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)) =
      chartUnitScale (Fin q) pair.rightSupport •
        (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) * M.hostMulT) := by
    rw [hm, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have e : stripCapHostT M * (hostChartStrT M ⊗ₖ hostChartStrT M) =
      refBlock M [false, true] * (capAppHostT (q := q) * (hostChartStrT M ⊗ₖ hostChartStrT M)) := by
    show refBlock M [false, true] * (capAppHostT (q := q) *
        (refBlock M [false, true] ⊗ₖ refBlock M [false, true])) * (hostChartStrT M ⊗ₖ hostChartStrT M) = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, hB]
  have e2 : (hostProdMat (q := q) * (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) ⊗ₖ
      outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right))).submatrix
        (hostStrEquivT (q := q)) id =
      chartUnitScale (Fin q) pair.rightSupport • (hostChartStrT M * M.hostMulT) := by
    rw [hm']
    ext a w
    rfl
  rw [e, capAppK'_host, e2, Matrix.mul_smul, ← Matrix.mul_assoc, hB]

omit hfin in
/-- The cut of `Vᵛ V` commutes past the uncut cap of `V Vᵛ`: the cap is a map of carriers. -/
theorem refBlock_capStr_comm :
    refBlock M [false, true] * capStrHostT (q := q) = capStrHostT (q := q) * refBlock M [false, true, false, true] := by
  have h := capStr_hom M [false] [true] true true (refC M) (refC M)
  rw [refBlock_eq, refBlock_eq]
  exact h

/-- **The passage `c'_Z` is a coisometry.** -/
theorem hostZPassT_coiso : hostZPassT M * (hostZPassT M)ᴴ = 1 := by
  have hon := stripPass_onRange M hfin [false, true]
  have hb : stripPass M [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
      refBlock M [false, true]) = stripPass M [false, true] := mul_oneKron_of_blocks fun a b => (hon.2.2.1 a b).1
  have hGG := hostChartStrT_iso M
  have hRG := refBlock_hostChartT M
  rw [hostZPassT, thetaPass, inv_one, one_smul, conjTranspose_conjTranspose]
  set A := (hostChartStrT M)ᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ) with hA
  set B := (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostChartStrT M with hB
  set u := stripPass M [false, true] with hu
  have e1 : A * u * B * (A * u * B)ᴴ = A * (u * (B * Bᴴ)) * uᴴ * Aᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hBB : B * Bᴴ = (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ refBlock M [false, true] := by
    rw [hB, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← refBlock_hostT]
  rw [e1, hBB, hb, Matrix.mul_assoc A, hon.2.1, hA, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc,
    hRG, hGG, Matrix.one_kronecker_one]

omit hfin in
/-- The insertion of the place at one number followed by its adjoint is the projection `L_p ⊗ 1`. -/
theorem listPlaceIns_mul_adj {Y : Type} [Fintype Y] [DecidableEq Y] :
    listPlaceIns M 0 0 Y * (listPlaceIns M 0 0 Y)ᴴ =
      listLeft (shoreFamily M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) ⊗ₖ
        (1 : Matrix Y Y ℂ) := by
  ext ⟨z, y⟩ ⟨z', y'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp only [listPlaceIns, Matrix.of_apply, Matrix.conjTranspose_apply, if_true, mul_one, kroneckerMap_apply,
      listLeft_one_apply, Matrix.one_apply]
    simp only [p1_apply]
    by_cases hz : z = refTup M
    · by_cases hz' : z' = refTup M
      · subst hz; subst hz'; simp [eq_comm]
      · have hne : z ≠ z' := fun h => hz' (h ▸ hz)
        simp [hz, hz']
        exact fun _ h => hz' h.symm
    · by_cases hzz : z = z'
      · subst hzz; simp [hz]
      · simp [hz, hzz]
  · intro y'' _ hy; simp [listPlaceIns, Ne.symm hy]
  · simp

omit hfin in
/-- `Θ^* G'_L J^* = L_p ⊗ G'_L` at one number. -/
theorem stripTheta_adj_hostChartT :
    (stripTheta M [false, true])ᴴ * hostChartStrT M * (listPlaceIns M 0 0 (pair.rightSupport × Fin q))ᴴ =
      listLeft (shoreFamily M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) ⊗ₖ
        hostChartStrT M := by
  have eT : (stripTheta M [false, true])ᴴ = listPlaceIns M 0 0 (strType q [false, true]) * refBlock M [false, true] := by
    rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
  have hk := listLeft_kron_ins M (hostChartStrT M)
  rw [eT]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (refBlock M [false, true]), refBlock_hostChartT, ← Matrix.mul_assoc, ← hk, Matrix.mul_assoc,
    listPlaceIns_mul_adj, ← mul_kronecker_mul, listLeft_pR_idem M 1 0, Matrix.mul_one]

omit hfin in
/-- The adjoint of the insertion of the place commutes with the passages: the lists pass `listPass c` trivially. -/
theorem listPlaceIns_adj_commutes {X : Type} [Fintype X] [DecidableEq X]
    (c : Matrix (X × pair.rightSupport) (pair.rightSupport × X) ℂ) :
    CommutesPass (listPass (shoreFamily M) (listR 1) c) c (listPlaceIns M 0 0 X)ᴴ := by
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_listPass]
  ext x ⟨z, x'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, listPlaceIns, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply, star_mul', star_ite, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.sum_eq_single z (fun z'' _ h => by simp [h]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_eq_single x (fun x'' _ h => by simp [h]) (by simp)]
  simp only [ite_true]
  ring

/-- **For `Vᵛ V` at one number, the passage of Lemma 15.38 is the passage `c'_Z` of the host**, carried by the list
algebra beside it, read through the conjugate chart `L_p ⊗ G'_L`. -/
theorem stringPass_hostT_one :
    stringPass M 1 0 [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
        (listLeft (shoreFamily M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) ⊗ₖ
          hostChartStrT M)) =
      ((listLeft (shoreFamily M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) ⊗ₖ
          hostChartStrT M) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        listPass (shoreFamily M) (listR 1) (hostZPassT M) := by
  have hJ := listPlaceIns_adj_commutes M (hostZPassT M)
  have hG : CommutesPass (hostZPassT M) (stripPass M [false, true]) (hostChartStrT M) := stripPass_hostT M hfin
  have hA := stripPass_commutes_adj M hfin [false, true]
  have h := (hJ.passComp hG).passComp hA
  rw [← Matrix.mul_assoc, stripTheta_adj_hostChartT] at h
  exact h

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

omit hfin in
include xfer roots conj keep positive in
/-- **Lemma 15.35 (7d) for the dual leg, on the strings**: the contraction `ε′_{Vᵛ,V}` commutes with the passages
through `Vᵛ V`. It is the uncut cap of the leg on the two middle letters `V Vᵛ` (Lemma 15.52, (10h)) after the
junction of the two strings `Vᵛ V` (Lemma 15.38, 7g). -/
theorem stripHostProductK'_holds :
    CommutesPass (successiveCarrierPassage (stripPass M [false, true]) (stripPass M [false, true]))
      (stripPass M [false, true]) (stripCapHostT M) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hJ := strip_junction_commutes M hfin [false, true] [false, true]
  have hC := stripPass_capStr_commutes M xfer roots conj keep positive [false] [true] (by simp) (by simp) true
  have h := hJ.passComp hC
  have e : stripCapHostT M = capStrHostT (q := q) *
      (refBlock M [false, true, false, true] * (appendCoreHostT (q := q) *
        (refBlock M [false, true] ⊗ₖ refBlock M [false, true]))) := by
    show refBlock M [false, true] * (capAppHostT (q := q) * (refBlock M [false, true] ⊗ₖ refBlock M [false, true])) = _
    rw [capAppHostT_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, refBlock_capStr_comm M]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact h

include xfer roots conj keep positive in
/-- **The passage `c'_Z` of the host respects the product of the host in the conjugate chart** (Lemma 15.35 for the
dual leg): `c'_Z (1 ⊗ m'_Z) = (m'_Z ⊗ 1) c'_{Z ⊗ Z}`. -/
theorem hostPass_mulT :
    CommutesPass (successiveCarrierPassage (hostZPassT M) (hostZPassT M)) (hostZPassT M) M.hostMulT := by
  have hG : CommutesPass (hostZPassT M) (stripPass M [false, true]) (hostChartStrT M) := stripPass_hostT M hfin
  have hon := stripPass_onRange M hfin [false, true]
  have hε := stripHostProductK'_holds M xfer roots conj keep positive
  have hJR : (hostChartStrT M)ᴴ * refBlock M [false, true] = (hostChartStrT M)ᴴ := by
    have := congrArg conjTranspose (refBlock_hostChartT M)
    rwa [conjTranspose_mul, refBlock_herm] at this
  have hA := commutesPass_chart_adjoint (stripPass M [false, true]) (hostZPassT M) (hostChartStrT M)
    (refBlock M [false, true]) hG hon.1 (hostZPassT_coiso M hfin) hJR
  have h := (((hG.passKron hG).passComp hε).passComp hA).passSmul (chartUnitScale (Fin q) pair.rightSupport)⁻¹
  have hs := M.shoreScale_ne
  have e : (chartUnitScale (Fin q) pair.rightSupport)⁻¹ •
      ((hostChartStrT M)ᴴ * (stripCapHostT M * (hostChartStrT M ⊗ₖ hostChartStrT M))) = M.hostMulT := by
    rw [stripCapK'_host, Matrix.mul_smul, ← Matrix.mul_assoc, hostChartStrT_iso, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  rw [e] at h
  exact h

end Corner

end Strip

section RowsList

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

/-- The conjugate chart of the host with lists adjoined: `L_p ⊗ G'_L`, in the coordinates of the string `Vᵛ V`. -/
def hostStrChartAtT (pc : (shoreFamily M).Tup sort → ℂ) :
    Matrix ((shoreFamily M).Tup sort × strType q [false, true]) ((shoreFamily M).Tup sort × (pair.rightSupport × Fin q)) ℂ :=
  listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStrT M

/-- **The conjugate chart of the host cut by the place on both sides**: `J′ = l(p_c) r(p_c) (L_{p_c} ⊗ G'_L)`. -/
def hostCutChartAtT (pc : (shoreFamily M).Tup sort → ℂ) :
    Matrix ((shoreFamily M).Tup sort × strType q [false, true]) ((shoreFamily M).Tup sort × (pair.rightSupport × Fin q)) ℂ :=
  returning (shoreKindCharts M) sort pc [false, true] * hostStrChartAtT M sort pc

include xfer roots conj keep positive d hfin in
/-- **For `Vᵛ V` the passage of the fine classes of rows through the string returning to the place is the passage
`c'_Z` of the host**, read through the conjugate chart of the host cut by the place, the lists being passed by `ρ`. -/
theorem rowsPass_hostT {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    rowsPass M sort pc [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostCutChartAtT M sort pc) =
      (hostCutChartAtT M sort pc ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        mixedListPass M sort (hostZPassT M) := by
  have ht := rhoPass_place_transparent M sort hpc
  have hLρ : CommutesPass (listRhoPass (shoreFamily M) sort M.DL) (listRhoPass (shoreFamily M) sort M.DL)
      (listLeft (shoreFamily M) sort pc) := by
    rw [listLeft_eq_frameMul]
    exact (commutesPass_vecInsL ht).passComp (rhoPass_mul _ _ _)
  have hG : CommutesPass (hostZPassT M) (stripPass M [false, true]) (hostChartStrT M) := stripPass_hostT M hfin
  have hH : CommutesPass (mixedListPass M sort (hostZPassT M)) (rowListPass M sort [false, true])
      (hostStrChartAtT M sort pc) := hLρ.passKron hG
  have hR := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc [false, true]
  unfold CommutesPass at hH hR
  have hh := returning_herm M hpc [false, true]
  have hi := returning_idem' M hpc [false, true]
  set R := returning (shoreKindCharts M) sort pc [false, true]
  have e : rowsPass M sort pc [false, true] = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      rowListPass M sort [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) := by
    rw [rowsPass, thetaPass, inv_one, one_smul, hh]
  unfold hostCutChartAtT
  rw [e, ← oneKron_mul_oneKron, ← kronOne_mul_kronOne]
  calc (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowListPass M sort [false, true] *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) *
        (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAtT M sort pc))
      = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (rowListPass M sort [false, true] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R)) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAtT M sort pc) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R)
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R), oneKron_mul_oneKron, hi]
    _ = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (rowListPass M sort [false, true] *
            ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAtT M sort pc)) := by
        rw [hR]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [kronOne_mul_kronOne, hi, hH, ← Matrix.mul_assoc]

/-- **The conjugate chart of the host cut by the place maps onto the string `Vᵛ V` returning to the place**:
`J′ J′^* = l(p_c) r(p_c)`. -/
theorem hostCutChartAtT_coiso {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostCutChartAtT M sort pc * (hostCutChartAtT M sort pc)ᴴ = returning (shoreKindCharts M) sort pc [false, true] := by
  obtain ⟨A, -, hAB, -, e⟩ := returning_place_split M hpc [false, true]
  obtain ⟨hLh, hLL, -⟩ := listLeft_isPlace M hpc
  have hH : hostStrChartAtT M sort pc * (hostStrChartAtT M sort pc)ᴴ =
      listLeft (shoreFamily M) sort pc ⊗ₖ refBlock M [false, true] := by
    rw [hostStrChartAtT, conjTranspose_kronecker, ← mul_kronecker_mul, hLh, hLL, ← refBlock_hostT]
  have hRH : returning (shoreKindCharts M) sort pc [false, true] *
      (listLeft (shoreFamily M) sort pc ⊗ₖ refBlock M [false, true]) =
        returning (shoreKindCharts M) sort pc [false, true] := by
    rw [e, ← mul_kronecker_mul, hLL, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, refBlock_idem]
  unfold hostCutChartAtT
  rw [conjTranspose_mul, returning_herm M hpc, Matrix.mul_assoc, ← Matrix.mul_assoc (hostStrChartAtT M sort pc), hH,
    ← Matrix.mul_assoc, hRH, returning_idem' M hpc]

include M in
/-- The conjugate chart of the host sends the unit of the host to a multiple of the cup of `Vᵛ V`. -/
theorem hostChartStrT_ones :
    hostChartStrT M *ᵥ (fun _ : pair.rightSupport × Fin q => (1 : ℂ)) =
      chartUnitScale (Fin q) pair.rightSupport • cupStr (q := q) false := by
  have h := M.chartT_mul_onesCol
  funext ⟨y1, y2, u⟩
  cases u
  have hy := congrFun (congrFun h (y1, y2)) ()
  rw [Matrix.mul_apply] at hy
  simp only [Fine.onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply, Matrix.mul_apply, coordinateCopy,
    Carrier.onesRow, Matrix.conjTranspose_apply, star_one, Prod.mk.injEq, smul_eq_mul] at hy
  show ∑ x, outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right) (y1, y2) x * 1 =
    chartUnitScale (Fin q) pair.rightSupport * (if y1 = y2 then 1 else 0)
  simp only [mul_one]
  rw [hy]
  by_cases hyy : y1 = y2
  · subst hyy; simp
  · simp [hyy, Ne.symm hyy]

include hfin in
/-- **The unit of the host is transparent for `c'_Z`**. -/
theorem hostPass_unitT : Transparent (hostZPassT M) (fun _ => 1) := by
  have hc : Transparent (stripPass M [false, true]) (cupStr (q := q) false) := cupStr_transparent M hfin false
  have hs := M.shoreScale_ne
  have hG := hostChartStrT_ones M
  have hGG := hostChartStrT_iso M
  intro a b
  rw [hostZPassT, passageBlock_thetaPass, inv_one, one_smul, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_smul, hc a b]
  split_ifs
  · rw [← hG, Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]
  · simp

/-- **The unit `u′_E` of the host of the dual leg**: the cup of `Vᵛ V` cut by the place. -/
def hostUnitT (pc : (shoreFamily M).Tup sort → ℂ) : (shoreFamily M).Tup sort × strType q [false, true] → ℂ :=
  returning (shoreKindCharts M) sort pc [false, true] *ᵥ fun a => cupStr (q := q) false a.2

/-- **The unit of the host of the dual leg is the image of `p_c ⊗ 𝟙` under the cut conjugate chart**, up to the
scale of the chart unit. -/
theorem hostCutChartAtT_unit {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostCutChartAtT M sort pc *ᵥ Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ)) =
      chartUnitScale (Fin q) pair.rightSupport • hostUnitT M sort pc := by
  obtain ⟨A, -, -, -, e⟩ := returning_place_split M hpc [false, true]
  obtain ⟨-, -, hLp⟩ := listLeft_isPlace M hpc
  have hG := hostChartStrT_ones M
  have h1 : listLeft (shoreFamily M) sort pc *ᵥ (fun _ => 1) = pc := by
    funext z
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact listLeft_rowSum sort pc z
  have hcup : (fun a : (shoreFamily M).Tup sort × strType q [false, true] => cupStr (q := q) false a.2) =
      Evaluation.Frames.tensorVec (fun _ => 1) (cupStr (q := q) false) := by
    funext ⟨z, t⟩
    simp only [Evaluation.Frames.tensorVec, one_mul]
  unfold hostCutChartAtT hostUnitT
  rw [hcup, ← Matrix.mulVec_mulVec]
  change returning (shoreKindCharts M) sort pc [false, true] *ᵥ
    ((listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStrT M) *ᵥ _) = _
  rw [kronecker_mulVec_tensorVec', hG, e, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec']
  simp only [hLp, h1, Matrix.mulVec_smul]
  funext p
  simp [Evaluation.Frames.tensorVec, mul_left_comm]

include xfer roots conj keep positive d hfin in
/-- **The unit of the host of the dual leg is transparent for the passage of the fine classes of rows** through the
string `Vᵛ V` cut by the place (7d for the dual leg). -/
theorem rowsPass_hostUnitT {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (rowsPass M sort pc [false, true] *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [false, true]))
      (hostUnitT M sort pc) := by
  have hs := M.shoreScale_ne
  have hu := hostCutChartAtT_unit M sort hpc
  have hU : hostUnitT M sort pc = (chartUnitScale (Fin q) pair.rightSupport)⁻¹ •
      (hostCutChartAtT M sort pc *ᵥ Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ))) := by
    rw [hu, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hRu : returning (shoreKindCharts M) sort pc [false, true] *ᵥ hostUnitT M sort pc = hostUnitT M sort pc := by
    change returning (shoreKindCharts M) sort pc [false, true] *ᵥ (returning (shoreKindCharts M) sort pc [false, true] *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, returning_idem' M hpc]
    rfl
  have hv : Transparent (mixedListPass M sort (hostZPassT M))
      (Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ))) :=
    Transparent.successive (rhoPass_place_transparent M sort hpc) (hostPass_unitT M hfin)
  have hb := (commutesPass_iff_block _ _ _).1 (rowsPass_hostT M xfer roots conj keep positive d hfin sort hpc)
  intro a b
  rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, hRu]
  conv_lhs => rw [hU]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hb a b, ← Matrix.mulVec_mulVec, hv a b]
  split_ifs
  · rw [← hU]
  · simp

include xfer roots conj keep positive d hfin in
/-- **The unit of the host of the dual leg is transparent for the passage of the fine classes of rows** through `Vᵛ V`
returning to the place. -/
theorem rowsPass_unitT {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (rowsPass M sort pc [false, true]) (hostUnitT M sort pc) := by
  have h := rowsPass_hostUnitT M xfer roots conj keep positive d hfin sort hpc
  have hRu : returning (shoreKindCharts M) sort pc [false, true] *ᵥ hostUnitT M sort pc = hostUnitT M sort pc := by
    change returning (shoreKindCharts M) sort pc [false, true] *ᵥ (returning (shoreKindCharts M) sort pc [false, true] *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, returning_idem' M hpc]
    rfl
  intro a b
  have h' := h a b
  rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, hRu] at h'
  exact h'

end Corner

end RowsList

end SymPlGH.Paper.Section15Steps
