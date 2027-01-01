module

public import SymPlGH.Paper.Section15StepsBothSidesColumnStrip

/-!
# Section 15.11, Lemma 15.39 (7h): the fine classes of columns pass the strings returning to a place

The fine classes of columns `D_R` pass the list wire of any sort of numbers by the inverse `ρ' = P_{𝒩D_R}^{-1}` of the
passage of the lists through them, and the string by `u'_T`; a place is transparent for `ρ'` (the coarse classes of
rows pass `D_R` by the exchange, those of columns literally at `csup`). Cut on both sides by the projection
`l(p_c) r(p_c)` of the string returning to the place, the passage is the passage `c_R` of the fine classes of columns
through `T^c`.

* `DR_block_left`, `DR_block_right`, `rhoPassR_place_transparent`: a place is transparent for `ρ'`;
* `colListPass`, `colListPass_left`, `colListPass_right`, `colListPass_onRange`, `colListPass_returning`;
* `returning_place_splitL`, `returning_refBlockL`: the string returning to the place lies in the range of `1 ⊗ B_L`;
* `colsPass`: the passage `c_R`; `colsPass_onRange`, `colsPass_herm`, `colsPass_actions`, `colsPass_realisable`,
  `colsPass_seed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MarkedRectangularOperator Word
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The coarse classes of columns pass the fine classes of columns literally at `csup`.** -/
theorem DR_block_right {t : Bool} (ht : t = true) {b : (outerCodeFamily _ _ M.hL M.hR).X t}
    (hb : HEq b charts.right.referenceClass) (x : (outerCodeFamily _ _ M.hL M.hR).X t) (hx : x ≠ b) :
    passageBlock (M.DR.pass t) b x = 0 ∧ passageBlock (M.DR.pass t) x b = 0 := by
  subst ht
  obtain rfl := eq_of_heq hb
  have h1 := M.DR_rightBlock x
  rw [if_neg hx] at h1
  refine ⟨?_, h1⟩
  have hp := (M.DR.magic true).rowProduct charts.right.referenceClass x charts.right.referenceClass
  rw [if_neg hx] at hp
  have h2 := M.DR_rightBlock charts.right.referenceClass
  split_ifs at h2 with hh
  · erw [h2, Matrix.mul_one] at hp
    exact hp
  · exact absurd rfl hh

/-- **The coarse classes of rows pass the fine classes of columns by the exchange.** -/
theorem DR_block_left {s : Bool} (hs : s = false) (a x : (outerCodeFamily _ _ M.hL M.hR).X s) (hx : x ≠ a) :
    passageBlock (M.DR.pass s) a x = 0 ∧ passageBlock (M.DR.pass s) x a = 0 := by
  subst hs
  have e : ∀ u v : (outerCodeFamily _ _ M.hL M.hR).X false, u ≠ v → passageBlock (M.DR.pass false) u v = 0 := by
    intro u v huv
    rw [M.DR_false]
    erw [coordinateCodeExchange_block]
    exact if_neg huv
  exact ⟨e a x (Ne.symm hx), e x a hx⟩

/-- **A place is transparent for the passage `ρ'` of the fine classes of columns through the lists.** -/
theorem rhoPassR_place_transparent {N : ℕ} (sort : Fin N → Bool) {pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) : Transparent (listRhoPass (outerCodeFamily _ _ M.hL M.hR) sort M.DR) pc := by
  obtain ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have hpi : place (outerCodeFamily _ _ M.hL M.hR) sort l r a b = fun z => if (z l = a ∧ z r = b) then 1 else 0 := by
    funext z
    have e := listLeft_rowSum (F := outerCodeFamily _ _ M.hL M.hR) sort (place (outerCodeFamily _ _ M.hL M.hR) sort l r a b) z
    rw [← e, listLeft_place sort fa fb, Finset.sum_eq_single z]
    · simp only [Matrix.diagonal_apply_eq, placeInd]
      by_cases h1 : z l = a <;> by_cases h2 : z r = b <;> simp [h1, h2]
    · intro w _ hw; exact Matrix.diagonal_apply_ne _ (Ne.symm hw)
    · simp
  rw [hpi]
  have zl : ∀ x, x ≠ a → passageBlock (M.DR.pass (sort l)) a x = 0 ∧ passageBlock (M.DR.pass (sort l)) x a = 0 :=
    fun x hx => DR_block_left M hl a x hx
  have zr : ∀ x, x ≠ b → passageBlock (M.DR.pass (sort r)) b x = 0 ∧ passageBlock (M.DR.pass (sort r)) x b = 0 :=
    fun x hx => DR_block_right M hr hb x hx
  refine rhoPass_transparent_ind M.DR _ (fun z z' hz' hz => ?_) (fun z z' hz hz' => ?_)
  · by_cases h1 : z l = a
    · have h2 : z r ≠ b := fun h2 => hz ⟨h1, h2⟩
      refine cableBlocks_eq_zero_of M.DR z' z r ?_
      rw [hz'.2]; exact (zr _ h2).1
    · refine cableBlocks_eq_zero_of M.DR z' z l ?_
      rw [hz'.1]; exact (zl _ h1).1
  · by_cases h1 : z' l = a
    · have h2 : z' r ≠ b := fun h2 => hz' ⟨h1, h2⟩
      refine cableBlocks_eq_zero_of M.DR z' z r ?_
      rw [hz.2]; exact (zr _ h2).2
    · refine cableBlocks_eq_zero_of M.DR z' z l ?_
      rw [hz.1]; exact (zl _ h1).2

namespace Corner

theorem passageBlock_refL_eq {Y : Type} [Fintype Y] [DecidableEq Y] (W : (shoreFamily M).Carrier Y) {s : Bool}
    (hs : s = false) {a : (shoreFamily M).X s} (ha : HEq a charts.left.referenceClass) :
    passageBlock (W.pass s) a a = passageBlock (W.pass false) (refCC M) (refCC M) := by
  subst hs
  obtain rfl := eq_of_heq ha
  rfl

theorem passageBlock_refR_eq {Y : Type} [Fintype Y] [DecidableEq Y] (W : (shoreFamily M).Carrier Y) {t : Bool}
    (ht : t = true) {b : (shoreFamily M).X t} (hb : HEq b charts.right.referenceClass) :
    passageBlock (W.pass t) b b = passageBlock (W.pass true) (refC M) (refC M) := by
  subst ht
  obtain rfl := eq_of_heq hb
  rfl

/-- **The string returning to a place, split on both sides**: `l(p_c) r(p_c) = L_{p_c} ⊗ B_R B_L`. -/
theorem returning_place_splitL {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T = listLeft (shoreFamily M) sort pc ⊗ₖ (refBlock M T * refBlockL M T) := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have h := returnProj_place₂ sort ((shoreKindCharts M).strCarrier T) lnum rnum a b fa fb
  change returnProj (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) _ = _
  rw [h]
  exact congrArg _ (congrArg₂ (· * ·) (congrArg conjTranspose (passageBlock_refR_eq M _ hr hb))
    (congrArg conjTranspose (passageBlock_refL_eq M _ hl ha)))

/-- **The string returning to the place lies in the range of `1 ⊗ B_L`.** -/
theorem returning_refBlockL {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T * ((1 : Matrix ((shoreFamily M).Tup sort) _ ℂ) ⊗ₖ refBlockL M T) =
      returning (shoreKindCharts M) sort pc T := by
  rw [returning_place_splitL M hpc T, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, refBlockL_idem]

end Corner

end Shores


section Cols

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
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

/-- **The passage of the fine classes of columns through `𝒩 ⊗ T`**, the lists of any sort passed by `ρ'`, then the
string by `u'_T`. -/
abbrev colListPass (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.leftSupport)
      (pair.leftSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DR) (stripPassC M T)

theorem colListPass_left (T : List Bool) :
    CommutesPass (successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DR) (colListPass M sort T))
      (colListPass M sort T) (leftActMap (F := shoreFamily M) sort (strType q T)) := by
  rw [leftActMap_eq]
  exact (commutesPass_assoc _ _ _).passComp ((rhoPass_mul _ _ _).passKron CommutesPass.passOne)

include xfer roots conj keep positive d hfinC in
theorem colListPass_right (T : List Bool) :
    CommutesPass (successiveCarrierPassage (colListPass M sort T) (listRhoPass (shoreFamily M) sort M.DR))
      (colListPass M sort T) (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) := by
  rw [rightActMap_eq]
  have s1 := (commutesPass_assoc (listRhoPass (shoreFamily M) sort M.DR) (stripPassC M T)
    (listRhoPass (shoreFamily M) sort M.DR)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have s2 := (CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DR)).passKron
    (rhoPass_framePassage_comm (w := sort) M.DR ((shoreKindCharts M).strCarrier T)
      (stripPassC_hom M xfer roots conj keep positive d hfinC T))
  have s3 := colListPass_left M sort T
  exact (s1.passComp s2).passComp s3

include hfinC in
theorem colListPass_onRange (T : List Bool) :
    PassageOnRange ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M T)
      (colListPass M sort T) :=
  passageOnRange_successive (listRhoPass_onRange (shoreFamily M) sort M.DR M.DR_magic M.DR_rowUnit)
    (stripPassC_onRange M hfinC T)

include xfer roots conj keep positive d hfinC in
theorem colListPass_returning {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    CommutesPass (colListPass M sort T) (colListPass M sort T) (returning (shoreKindCharts M) sort pc T) := by
  have ht := rhoPassR_place_transparent M sort hpc
  have hL : CommutesPass (colListPass M sort T) (colListPass M sort T) (adjLeft (shoreFamily M) sort pc) := by
    rw [adjLeft_eq_leftActMap]
    exact (commutesPass_vecInsL ht).passComp (colListPass_left M sort T)
  have hR : CommutesPass (colListPass M sort T) (colListPass M sort T)
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc) := by
    rw [adjRight_eq_rightActMap]
    exact (commutesPass_vecInsR ht).passComp
      (colListPass_right M xfer roots conj keep positive d hfinC sort T)
  exact hR.passComp hL

theorem colsTheta_data {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    ThetaData 1 (returning (shoreKindCharts M) sort pc T) (returning (shoreKindCharts M) sort pc T)
      (returning (shoreKindCharts M) sort pc T)
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M T) := by
  have hh := returning_herm M hpc T
  have hi := returning_idem' M hpc T
  refine ⟨one_ne_zero, star_one ℂ, ?_, ?_, hh, hi, hh, hi, ?_, returning_refBlockL M hpc T⟩
  · rw [hh, hi, one_smul]
  · rw [hh, hi, one_smul]
  · rw [conjTranspose_kronecker, conjTranspose_one, refBlockL_herm]

/-- **The passage of the fine classes of columns through the string `T^c` returning to the place** (Lemma 15.39):
the passage through `𝒩 ⊗ T`, the lists passed by `ρ'`, cut on both sides by `l(p_c) r(p_c)`. -/
def colsPass (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.leftSupport)
      (pair.leftSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  thetaPass 1 (returning (shoreKindCharts M) sort pc T) (colListPass M sort T)

include xfer roots conj keep positive d hfinC

theorem colsPass_onRange {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    PassageOnRange (returning (shoreKindCharts M) sort pc T) (colsPass M sort pc T) :=
  (colsTheta_data M sort hpc T).onRange (colListPass_onRange M hfinC sort T)
    (colListPass_returning M xfer roots conj keep positive d hfinC sort hpc T)

theorem colsPass_herm {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool)
    (a b : pair.leftSupport) : (passageBlock (colsPass M sort pc T) a b)ᴴ = passageBlock (colsPass M sort pc T) a b :=
  (colsPass_onRange M xfer roots conj keep positive d hfinC sort hpc T).block_herm a b

theorem colsPass_actions {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    CommutesPass (successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DR) (colsPass M sort pc T))
        (colsPass M sort pc T) (leftActMap (F := shoreFamily M) sort (strType q T)) ∧
      CommutesPass (successiveCarrierPassage (colsPass M sort pc T) (listRhoPass (shoreFamily M) sort M.DR))
        (colsPass M sort pc T) (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) := by
  have hh := returning_herm M hpc T
  have hc := (isPlace_letterFacts M sort pc hpc).2.1
  refine ⟨commutesPass_cut_left hh (colListPass_left M sort T) ?_,
    commutesPass_cut_right hh (colListPass_right M xfer roots conj keep positive d hfinC sort T) ?_⟩
  · exact leftActMap_comm sort _ fun η => (returning_comm _ sort pc T hc η).1
  · exact rightActMap_comm sort _ _ fun η => (returning_comm _ sort pc T hc η).2

theorem colsPass_seed {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    Transparent (colsPass M sort pc T) (stringSeedAt M sort pc T) := by
  have ht : Transparent (colListPass M sort T) (Evaluation.Frames.tensorVec pc (strSeed M T)) :=
    Transparent.successive (rhoPassR_place_transparent M sort hpc) (stripPassC_seed M hfinC T)
  have h := (colsTheta_data M sort hpc T).transparent (returning_mulVec_seed M hpc T) ht
  rw [returning_mulVec_seed M hpc T] at h
  exact h

omit hfinC in
/-- **The passage `ρ'` of the fine classes of columns through the lists is realisable**, at lists of both kinds. -/
theorem listRhoPassR_realisable {N' : ℕ} (sort' : Fin (N' + 1) → Bool) :
    ((shoreFineWires M d).wordR.tensor ((shoreKindCharts M).listChart sort')).Realisable
      (((shoreKindCharts M).listChart sort').tensor (shoreFineWires M d).wordR)
      (listRhoPass (shoreFamily M) sort' M.DR) := by
  have pass : ∀ s, M.DR.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shoreFineWires M d).wordR.side)
      (Fin.append (shoreFineWires M d).wordR.side (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (shoreFineWires M d).wordR.current)
      (Fin.append (shoreFineWires M d).wordR.current (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (shoreFineWires M d).wordR.chart)
      (orderedProductChart (shoreFineWires M d).wordR.chart (outerCodeChart S.charts s)) := by
    intro s
    have h : M.DR.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) (shores (rightHostAR M).word))
        (Fin.append (shores (rightHostAR M).word) (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) (currents (rightHostAR M).word))
        (Fin.append (currents (rightHostAR M).word) (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) (dChartR M))
        (orderedProductChart (dChartR M) (outerCodeChart S.charts s)) := FineBase.pass_mem xfer (rightFine M xfer) s
    rw [rightHostAR_currents] at h
    rw [fineWordR_eq M d]
    exact h
  have h := kindList_framePassage_realisable M xfer sort' M.DR (shoreFineWires M d).wordR (fineWireR_wire xfer d) pass
  exact h.adjoint C conj keep

/-- **The passage of the fine classes of columns through the string returning to the place is realisable.** -/
theorem colsPass_realisable {N' : ℕ} (sort' : Fin (N' + 1) → Bool) {pc : (shoreFamily M).Tup sort' → ℂ}
    (hpc : IsPlace M sort' pc) (T : List Bool) :
    ((((shoreKindCharts M).listChart sort').tensor ((shoreKindCharts M).legString T)).tensor
        (shoreFineWires M d).wordR).Realisable
      ((shoreFineWires M d).wordR.tensor (((shoreKindCharts M).listChart sort').tensor ((shoreKindCharts M).legString T)))
      (colsPass M sort' pc T)ᴴ := by
  have hρ := listRhoPassR_realisable M xfer roots conj keep positive d sort'
  have hu : ((shoreFineWires M d).wordR.tensor ((shoreKindCharts M).legString T)).Realisable
      (((shoreKindCharts M).legString T).tensor (shoreFineWires M d).wordR) (stripPassC M T) := by
    have h := (stripPassC_realisable M xfer roots conj keep positive d T).adjoint C conj keep
    erw [conjTranspose_conjTranspose] at h
    exact h
  have hc := WordChart.Realisable.successive hρ hu (listChart_wire (M := M) xfer positive sort')
    (legString_wire (M := M) C positive T)
  have hR := kindList_returning_realisable M xfer roots conj keep sort' positive hpc T
  unfold KindCharts.Realisable at hR
  have hs := WordChart.Realisable.sandwich (fineWireR_wire xfer d) hR (hR.adjoint C conj keep) hc
  have e : colsPass M sort' pc T = (returning (shoreKindCharts M) sort' pc T ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
      colListPass M sort' T * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (returning (shoreKindCharts M) sort' pc T)ᴴ) := by
    rw [colsPass, thetaPass, inv_one, one_smul]
  rw [e]
  exact hs.adjoint C conj keep

end Corner

end Cols

end SymPlGH.Paper.Section15Steps
