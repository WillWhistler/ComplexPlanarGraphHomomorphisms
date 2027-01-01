module

public import SymPlGH.Paper.Section15StepsShoreChartsCable
public import SymPlGH.Paper.Section15StepsListBanksPass
public import SymPlGH.Paper.Section15StepsListBanksTransfer
public import SymPlGH.Paper.Section15StepsListBanksCorner
public import SymPlGH.Paper.Section13LabelPassageBank

/-!
# Section 15.11: the list maps of Steps 7a–7e as realisable maps at the charts of the shores

The members of the bank of the local palette proved at the charts of the outer code words (the cable of the
list wire, the pins of the legs, the chart `dChart` of the fine classes of rows) restated as
realisable maps between the wires of Part D at the shores (`shoreKindCharts M`, `shoreFineWires M d`).

* `fineExchange_realisable`: the exchange of the fine classes of rows and the list wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

include xfer conj keep in
/-- **The exchange of the fine classes of rows and the list wire is realisable**, from `D_L ⊗ 𝒩` to
`𝒩 ⊗ D_L`. -/
theorem fineExchange_realisable (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (N : ℕ) :
    ((shoreFineWires M d).wordL.tensor ((shoreKindCharts M).listChart (listR (N + 1)))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor (shoreFineWires M d).wordL)
      (coordinateCodeExchange (D := pair.rightSupport) (X := (shoreFamily M).Tup (listR (N + 1)))) := by
  have h := list_exchange_mem M xfer conj keep N
  rw [leftHostAL_currents] at h
  rw [← cableListChart_eq M (listR (N + 1)), fineWordL_eq M d]
  exact h

include xfer in
/-- **The passage of the coarse classes of columns through a string of legs is a member**, letter by letter,
at the charts of the shores. -/
theorem strCarrier_pass_mem (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ T : List Bool, ((shoreKindCharts M).strCarrier T).pass true ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period true)) ((shoreKindCharts M).legString T).side)
        (Fin.append ((shoreKindCharts M).legString T).side (shores (outerCodeWord D period true)))
        (Fin.append (currents (outerCodeWord D period true)) ((shoreKindCharts M).legString T).current)
        (Fin.append ((shoreKindCharts M).legString T).current (currents (outerCodeWord D period true)))
        (orderedProductChart (outerCodeChart S.charts true) ((shoreKindCharts M).legString T).chart)
        (orderedProductChart ((shoreKindCharts M).legString T).chart (outerCodeChart S.charts true))
  | [] => by
    have h := outerCode_wire xfer S.charts true
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := Fin.append (shores (outerCodeWord D period true)) ((shoreKindCharts M).legString []).side)
      (v' := Fin.append ((shoreKindCharts M).legString []).side (shores (outerCodeWord D period true)))
      (p' := Fin.append (currents (outerCodeWord D period true)) ((shoreKindCharts M).legString []).current)
      (q' := Fin.append ((shoreKindCharts M).legString []).current (currents (outerCodeWord D period true)))
      (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
      (by funext i; fin_cases i; rfl) (Equiv.prodPUnit _) (Equiv.punitProd _)
      (A' := orderedProductChart (outerCodeChart S.charts true) ((shoreKindCharts M).legString []).chart)
      (B' := orderedProductChart ((shoreKindCharts M).legString []).chart (outerCodeChart S.charts true))
      (by
        ext w ⟨x, u⟩
        change outerCodeChart S.charts true (w ∘ Fin.cast _) x =
          outerCodeChart S.charts true (fun i => w (Fin.castAdd 0 i)) x * 1
        rw [mul_one]; rfl)
      (by
        ext w ⟨u, x⟩
        change outerCodeChart S.charts true (w ∘ Fin.cast _) x =
          1 * outerCodeChart S.charts true (fun j => w (Fin.natAdd 0 j)) x
        rw [one_mul]
        congr 1
        funext j
        fin_cases j
        rfl)
    have e : ((shoreKindCharts M).strCarrier []).pass true =
        (1 : Matrix ((shoreFamily M).X true) ((shoreFamily M).X true) ℂ).submatrix (Equiv.punitProd _)
          (Equiv.prodPUnit _) := by
      ext ⟨u, x⟩ ⟨x', u'⟩
      change (1 : Matrix ((shoreFamily M).X true × Unit) ((shoreFamily M).X true × Unit) ℂ) (x, u) (x', u') =
        (1 : Matrix ((shoreFamily M).X true) ((shoreFamily M).X true) ℂ) x x'
      obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
      by_cases h : x = x'
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
    rw [e]
    exact h2
  | b :: T => by
    rw [KindCharts.strCarrier, CodeFamily.Carrier.tensor_pass]
    have hleg : ((shoreKindCharts M).legCarrier b).pass true ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (outerCodeWord D period true)) ((shoreKindCharts M).legWord b).side)
          (Fin.append ((shoreKindCharts M).legWord b).side (shores (outerCodeWord D period true)))
          (Fin.append (currents (outerCodeWord D period true)) ((shoreKindCharts M).legWord b).current)
          (Fin.append ((shoreKindCharts M).legWord b).current (currents (outerCodeWord D period true)))
          (orderedProductChart (outerCodeChart S.charts true) ((shoreKindCharts M).legWord b).chart)
          (orderedProductChart ((shoreKindCharts M).legWord b).chart (outerCodeChart S.charts true)) := by
      cases b
      · exact legLv_pass_mem M xfer
      · exact legL1_pass_mem M xfer
    exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
      (outerCodeChart_iso S.charts true) ((shoreKindCharts M).legWord b).iso ((shoreKindCharts M).legString T).iso
      hleg (strCarrier_pass_mem Cy positive T) (legWord_wire (M := M) Cy positive b)
      (legString_wire (M := M) Cy positive T)

include xfer roots conj keep in
/-- **The projection onto a string returning to the place `p = γ_𝔯(e_{csup})` is realisable**, at the charts of the
shores, for every string of legs (the empty one included): `l(p) r(p)` on `𝒩 ⊗ T`. -/
theorem returning_realisable (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (N : ℕ) (r : Fin (N + 1))
    (T : List Bool) :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T))
      (returning (shoreKindCharts M) (listR (N + 1))
        (placeOne (shoreFamily M) (listR (N + 1)) r S.charts.right.referenceClass) T) := by
  have hl := list_leftMul_mem M xfer roots N _ (list_point_mem M xfer roots N r)
  have hL := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hl
    (legString_wire (M := M) Cy positive T)
  have hR := list_adjRight_mem M xfer conj keep N _ (list_right_mem M xfer roots N r)
    ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).legString T).iso
    (legString_wire (M := M) Cy positive T) (strCarrier_pass_mem M xfer Cy positive T)
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (list_iso M N) ((shoreKindCharts M).legString T).iso) hR hL
  rw [← cableListChart_eq M (listR (N + 1))]
  exact h

variable (D period) in
/-- **The leg `A = L_0`**, the left letter of grade zero, read by its pin chart. -/
def legAWord : WordChart (FramedCyclicPresentation.localPalette D period) (Fin q) :=
  ⟨len (leftWord D period 0), shores (leftWord D period 0), currents (leftWord D period 0),
    wordPinChart (leftWord D period 0), wordPinChart_iso _⟩

include xfer roots conj keep in
/-- **The projection `l(p) r(p)` of the transfer wire `𝒩 ⊗ A ⊗ A` is realisable.** -/
theorem transferProj_realisable (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((legAWord D period).tensor (legAWord D period))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((legAWord D period).tensor (legAWord D period)))
      (Corner.transferProj M (N + 1) r) := by
  rw [← cableListChart_eq M (listR (N + 1))]
  exact transferProj_mem M xfer roots conj keep positive N r

include xfer roots conj keep in
/-- **`ι` read in the letterwise chart of `𝒱` is a member** from `𝒩 ⊗ A ⊗ A`. -/
theorem transferIotaV_mem_letter (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaV M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (transShores D period N) (vShores D period N) (transCurrents D period N) (vCurrents D period N)
      (transChart M N) (vLetterChart M N) := by
  have hI := transferIotaV_mem M xfer roots conj keep positive N r
  have h : len (listWord D period N) + (len (leftWord D period (period - 1)) +
      ((len (leftWord D period 1) + len (leftWord D period (period - 1))) + len (leftWord D period 1))) =
    len (listWord D period N) + (len (leftWord D period (period - 1)) +
      (len (leftWord D period 1) + (len (leftWord D period (period - 1)) + len (leftWord D period 1)))) := by
    omega
  have hs : ambShores D period N ∘ Fin.cast h = vShores D period N := by
    simp only [ambShores, vShores]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hc : ambCurrents D period N ∘ Fin.cast h = vCurrents D period N := by
    simp only [ambCurrents, vCurrents]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hch : (vChart M N).submatrix (fun pins => pins ∘ Fin.cast h.symm) (Equiv.refl _) = vLetterChart M N := by
    rw [Equiv.coe_refl]
    exact vChart_eq M N h.symm
  have k := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hI rfl h
    (u' := transShores D period N) (p' := transCurrents D period N) (by funext i; rfl) hs (by funext i; rfl) hc
    (Equiv.refl _) (Equiv.refl _) (A' := transChart M N) (by ext; rfl) hch
  exact k

include xfer roots conj keep in
/-- **The passage `c_𝒥` of the fine classes of rows through the transfer wire is realisable** (Lemma 15.36),
from `D_L ⊗ (𝒩 ⊗ A ⊗ A)` to `(𝒩 ⊗ A ⊗ A) ⊗ D_L`. -/
theorem transferPass_realisable (positive : 0 < q)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ) (r : Fin (N + 1)) :
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        ((legAWord D period).tensor (legAWord D period)))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((legAWord D period).tensor (legAWord D period))).tensor
        (shoreFineWires M d).wordL)
      (Corner.transferPass M (N + 1) r) := by
  have hI := transferIotaV_mem_letter M xfer roots conj keep positive N r
  have hD := leftFine_wire M xfer
  have s1 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hD hI
  have hA := transferAmbPass_mem M xfer roots conj keep positive N
  have s2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d_iso M) (vLetter_iso M N)) s1 hA
  have s3' := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel
    (local_adjoint C conj keep hI) hD
  have s3 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (vLetter_iso M N) (d_iso M)) s2 s3'
  have hS : pair.rightSupport.card ≠ 0 := (card_rightSupport_pos xfer).ne'
  have scaled := ratio_smul_mem_bank s3 (n := q ^ 2) (d := pair.rightSupport.card ^ 2)
    (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hS)
  rw [leftHostAL_currents] at scaled
  rw [← cableListChart_eq M (listR (N + 1)), fineWordL_eq M d]
  have e : ((q : ℂ) * (pair.rightSupport.card : ℂ)⁻¹) ^ 2 =
      ((q ^ 2 : ℕ) : ℂ) / ((pair.rightSupport.card ^ 2 : ℕ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  unfold WordChart.Realisable Corner.transferPass
  rw [e, Matrix.mul_assoc]
  exact scaled

end SymPlGH.Paper.Section15Steps
