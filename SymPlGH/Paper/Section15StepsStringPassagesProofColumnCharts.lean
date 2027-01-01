module

public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsColumnsListBanksPass
public import SymPlGH.Paper.Section15StepsColumnsStringPassages
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnBase

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the mirror strings at the charts of the mirror shore

The two sides exchanged: the wires of Part D of the mirror shore (`mirrorKindCharts M`) with the lists of the coarse
classes of rows, the leg `A' = R_0`, the fine wire of columns, and the pieces of the passages of the fine classes of
columns through the mirror strings returning to `p = γ_𝔩(e_{rsup})` are realisable maps between them:

* `legWord_wireColumn`, `legString_wireColumn`, `legAWord_wireColumn`: the identities of the mirror legs, of the
  mirror strings and of `A'`;
* `strCarrier_pass_memColumn`, `strTransferCarrier_pass_memColumn`: the passages of the left outer code through a
  mirror string (and beside `A' ⊗ A'`) are members;
* `returning_realisableColumn`, `transferProj_realisableColumn`, `transferPass_realisableColumn`: the cuts by `p`
  and the passage `c_𝒥'` of the transfer wire;
* `cornerSource_realisableColumn`, `listCornerPass_realisableColumn`, `listLeft_place_realisableColumn`,
  `toSingleString_realisableColumn`: the corner wire of the mirror leg;
* `thetaContract_realisableColumn`, `listConcat_realisableColumn`, `gluing_realisableColumn`: the gluing map
  `Θ_{S,S'}` of mirror strings.
-/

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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

open WordChart
open Corner (mirrorKindCharts mirrorLeg mirror_strCarrier)

/-- **The identity of a leg is a member** at its pin chart. -/
theorem legWord_wireColumn (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (b : Bool) :
    ((mirrorKindCharts M).legWord b).Realisable ((mirrorKindCharts M).legWord b) 1 := by
  have h := one_mem_bank_pinChart (thetaData Cy positive)
    (.letter (true, (mirrorKindCharts M).legCurrent b) :
      Word (Letter (FramedCyclicPresentation.localPalette D period))) (Equiv.refl _)
  exact h

/-- **The identity of a string of legs is a member.** -/
theorem legString_wireColumn (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ T : List Bool, ((mirrorKindCharts M).legString T).Realisable ((mirrorKindCharts M).legString T) 1
  | [] => by
    have h := one_mem_bank_pinChart (thetaData Cy positive)
      (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) (Equiv.refl _)
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := ((mirrorKindCharts M).legString []).side) (v' := ((mirrorKindCharts M).legString []).side)
      (p' := ((mirrorKindCharts M).legString []).current) (q' := ((mirrorKindCharts M).legString []).current)
      (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
      (Equiv.refl _) (Equiv.refl _) (A' := ((mirrorKindCharts M).legString []).chart)
      (B' := ((mirrorKindCharts M).legString []).chart) (by ext w z; rfl) (by ext w z; rfl)
    unfold WordChart.Realisable
    convert h2 using 1
    ext a b
    have hab : a = b := Subsingleton.elim (α := Unit) a b
    subst hab
    simp [Matrix.one_apply]
  | b :: T => by
    have h := (legWord_wireColumn (M := M) Cy positive b).tensor (legString_wireColumn Cy positive T)
    rw [Matrix.one_kronecker_one] at h
    exact h


include xfer in
/-- **The passage of the coarse classes of columns through a string of legs is a member**, letter by letter,
at the charts of the shores. -/
theorem strCarrier_pass_memColumn (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ T : List Bool, ((mirrorKindCharts M).strCarrier T).pass false ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period false)) ((mirrorKindCharts M).legString T).side)
        (Fin.append ((mirrorKindCharts M).legString T).side (shores (outerCodeWord D period false)))
        (Fin.append (currents (outerCodeWord D period false)) ((mirrorKindCharts M).legString T).current)
        (Fin.append ((mirrorKindCharts M).legString T).current (currents (outerCodeWord D period false)))
        (orderedProductChart (outerCodeChart S.charts false) ((mirrorKindCharts M).legString T).chart)
        (orderedProductChart ((mirrorKindCharts M).legString T).chart (outerCodeChart S.charts false))
  | [] => by
    have h := outerCode_wire xfer S.charts false
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := Fin.append (shores (outerCodeWord D period false)) ((mirrorKindCharts M).legString []).side)
      (v' := Fin.append ((mirrorKindCharts M).legString []).side (shores (outerCodeWord D period false)))
      (p' := Fin.append (currents (outerCodeWord D period false)) ((mirrorKindCharts M).legString []).current)
      (q' := Fin.append ((mirrorKindCharts M).legString []).current (currents (outerCodeWord D period false)))
      (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
      (by funext i; fin_cases i; rfl) (Equiv.prodPUnit _) (Equiv.punitProd _)
      (A' := orderedProductChart (outerCodeChart S.charts false) ((mirrorKindCharts M).legString []).chart)
      (B' := orderedProductChart ((mirrorKindCharts M).legString []).chart (outerCodeChart S.charts false))
      (by
        ext w ⟨x, u⟩
        change outerCodeChart S.charts false (w ∘ Fin.cast _) x =
          outerCodeChart S.charts false (fun i => w (Fin.castAdd 0 i)) x * 1
        rw [mul_one]; rfl)
      (by
        ext w ⟨u, x⟩
        change outerCodeChart S.charts false (w ∘ Fin.cast _) x =
          1 * outerCodeChart S.charts false (fun j => w (Fin.natAdd 0 j)) x
        rw [one_mul]
        congr 1
        funext j
        fin_cases j
        rfl)
    have e : ((mirrorKindCharts M).strCarrier []).pass false =
        (1 : Matrix ((shoreFamily M).X false) ((shoreFamily M).X false) ℂ).submatrix (Equiv.punitProd _)
          (Equiv.prodPUnit _) := by
      ext ⟨u, x⟩ ⟨x', u'⟩
      change (1 : Matrix ((shoreFamily M).X false × Unit) ((shoreFamily M).X false × Unit) ℂ) (x, u) (x', u') =
        (1 : Matrix ((shoreFamily M).X false) ((shoreFamily M).X false) ℂ) x x'
      obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
      by_cases h : x = x'
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
    rw [e]
    exact h2
  | b :: T => by
    rw [KindCharts.strCarrier, CodeFamily.Carrier.tensor_pass]
    have hleg : ((mirrorKindCharts M).legCarrier b).pass false ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (outerCodeWord D period false)) ((mirrorKindCharts M).legWord b).side)
          (Fin.append ((mirrorKindCharts M).legWord b).side (shores (outerCodeWord D period false)))
          (Fin.append (currents (outerCodeWord D period false)) ((mirrorKindCharts M).legWord b).current)
          (Fin.append ((mirrorKindCharts M).legWord b).current (currents (outerCodeWord D period false)))
          (orderedProductChart (outerCodeChart S.charts false) ((mirrorKindCharts M).legWord b).chart)
          (orderedProductChart ((mirrorKindCharts M).legWord b).chart (outerCodeChart S.charts false)) := by
      cases b
      · exact legRv_pass_memC M xfer
      · exact legR1_pass_memC M xfer
    exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
      (outerCodeChart_iso S.charts false) ((mirrorKindCharts M).legWord b).iso ((mirrorKindCharts M).legString T).iso
      hleg (strCarrier_pass_memColumn Cy positive T) (legWord_wireColumn (M := M) Cy positive b)
      (legString_wireColumn (M := M) Cy positive T)

include xfer roots conj keep in
/-- **The projection onto a string returning to the place `p = γ_𝔯(e_{csup})` is realisable**, at the charts of the
shores, for every string of legs (the empty one included): `l(p) r(p)` on `𝒩 ⊗ T`. -/
theorem returning_realisableColumn (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (N : ℕ) (r : Fin (N + 1))
    (T : List Bool) :
    (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T)).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T))
      (returning (mirrorKindCharts M) (listL (N + 1))
        (placeOne (shoreFamily M) (listL (N + 1)) r S.charts.left.referenceClass) T) := by
  have hl := list_leftMul_memC M xfer roots N _ (list_point_memC M xfer roots N r)
  have hL := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hl
    (legString_wireColumn (M := M) Cy positive T)
  have hR := list_adjRight_memC M xfer conj keep N _ (list_right_memC M xfer roots N r)
    ((mirrorKindCharts M).strCarrier T) ((mirrorKindCharts M).legString T).iso
    (legString_wireColumn (M := M) Cy positive T) (strCarrier_pass_memColumn M xfer Cy positive T)
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (list_isoC M N) ((mirrorKindCharts M).legString T).iso) hR hL
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1))]
  exact h

variable (D period) in
/-- **The leg `A = L_0`**, the left letter of grade zero, read by its pin chart. -/
def legAWordColumn : WordChart (FramedCyclicPresentation.localPalette D period) (Fin q) :=
  ⟨len (rightWord D period 0), shores (rightWord D period 0), currents (rightWord D period 0),
    wordPinChart (rightWord D period 0), wordPinChart_iso _⟩

include xfer roots conj keep in
/-- **The projection `l(p) r(p)` of the transfer wire `𝒩 ⊗ A ⊗ A` is realisable.** -/
theorem transferProj_realisableColumn (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((legAWordColumn D period).tensor (legAWordColumn D period)))
      (Corner.transferProjC M (N + 1) r) := by
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1))]
  exact transferProj_memC M xfer roots conj keep positive N r

include xfer roots conj keep in
/-- **`ι` read in the letterwise chart of `𝒱` is a member** from `𝒩 ⊗ A ⊗ A`. -/
theorem transferIotaV_mem_letterColumn (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferIotaVC M (N + 1) r ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (transShoresC D period N) (vShoresC D period N) (transCurrentsC D period N) (vCurrentsC D period N)
      (transChartC M N) (vLetterChartC M N) := by
  have hI := transferIotaV_memC M xfer roots conj keep positive N r
  have h : len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      ((len (rightWord D period 1) + len (rightWord D period (period - 1))) + len (rightWord D period 1))) =
    len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      (len (rightWord D period 1) + (len (rightWord D period (period - 1)) + len (rightWord D period 1)))) := by
    omega
  have hs : ambShoresC D period N ∘ Fin.cast h = vShoresC D period N := by
    simp only [ambShoresC, vShoresC]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hc : ambCurrentsC D period N ∘ Fin.cast h = vCurrentsC D period N := by
    simp only [ambCurrentsC, vCurrentsC]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hch : (vChartC M N).submatrix (fun pins => pins ∘ Fin.cast h.symm) (Equiv.refl _) = vLetterChartC M N := by
    rw [Equiv.coe_refl]
    exact vChart_eqC M N h.symm
  have k := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hI rfl h
    (u' := transShoresC D period N) (p' := transCurrentsC D period N) (by funext i; rfl) hs (by funext i; rfl) hc
    (Equiv.refl _) (Equiv.refl _) (A' := transChartC M N) (by ext; rfl) hch
  exact k

include xfer roots conj keep in
/-- **The passage `c_𝒥` of the fine classes of columns through the transfer wire is realisable** (Lemma 15.36),
from `D_L ⊗ (𝒩 ⊗ A ⊗ A)` to `(𝒩 ⊗ A ⊗ A) ⊗ D_L`. -/
theorem transferPass_realisableColumn (positive : 0 < q)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ) (r : Fin (N + 1)) :
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        ((legAWordColumn D period).tensor (legAWordColumn D period)))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).tensor
        (shoreFineWires M d).wordR)
      (Corner.transferPassC M (N + 1) r) := by
  have hI := transferIotaV_mem_letterColumn M xfer roots conj keep positive N r
  have hD := rightFine_wire M xfer
  have s1 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hD hI
  have hA := transferAmbPass_memC M xfer roots conj keep positive N
  have s2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d_isoR M) (vLetter_isoC M N)) s1 hA
  have s3' := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel
    (local_adjoint C conj keep hI) hD
  have s3 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (vLetter_isoC M N) (d_isoR M)) s2 s3'
  have hS : pair.leftSupport.card ≠ 0 := (card_leftSupport_pos xfer).ne'
  have scaled := ratio_smul_mem_bank s3 (n := q ^ 2) (d := pair.leftSupport.card ^ 2)
    (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hS)
  rw [rightHostAR_currents] at scaled
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1)), fineWordR_eq M d]
  have e : ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) ^ 2 =
      ((q ^ 2 : ℕ) : ℂ) / ((pair.leftSupport.card ^ 2 : ℕ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  unfold WordChart.Realisable Corner.transferPassC
  rw [e, Matrix.mul_assoc]
  exact scaled


/-- The source of the corner wire of the mirror letter `b`: `U'_m` on `V_(R,-1)`, `Ū'_m` on `V_(R,1)`. -/
def cornerSourceColumn (b : Bool) : Matrix (Fin q) pair.leftSupport ℂ :=
  cond b (Corner.cornerUR S.charts) ((Corner.cornerUR S.charts).map star)

/-- **The corner wire `Y ⊆ V`** (`true`) and its dual `Ȳ ⊆ Vᵛ` (`false`), read by the pin of the leg and the masked
source (its conjugate on `Vᵛ`). -/
def cornerWordColumn (b : Bool) : WordChart (FramedCyclicPresentation.localPalette D period) pair.leftSupport :=
  ⟨1, fun _ => true, fun _ => (mirrorKindCharts M).legCurrent b,
    (mirrorKindCharts M).legChart b * cornerSourceColumn (S := S) b,
    by cases b
       · exact yBar_isoR M
       · exact y_isoR M⟩

include xfer roots conj keep in
/-- **The inclusion of the corner wire into its leg is realisable.** -/
theorem cornerSource_realisableColumn (positive : 0 < q) (b : Bool) :
    (cornerWordColumn M b).Realisable ((mirrorKindCharts M).legWord b) (cornerSourceColumn (S := S) b) := by
  have hP : cornerSourceColumn (S := S) b * (cornerSourceColumn (S := S) b)ᴴ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank ((mirrorKindCharts M).legWord b).side
        ((mirrorKindCharts M).legWord b).side ((mirrorKindCharts M).legWord b).current
        ((mirrorKindCharts M).legWord b).current ((mirrorKindCharts M).legWord b).chart
        ((mirrorKindCharts M).legWord b).chart := by
    cases b
    · have e : cornerSourceColumn (S := S) false * (cornerSourceColumn (S := S) false)ᴴ = (Corner.cornerZR S.charts)ᵀ := by
        ext i j
        simp only [cornerSourceColumn, cond_false, Corner.cornerZR, Corner.cornerUR, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.map_apply, Matrix.transpose_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      exact cornerZRT_mem M xfer roots conj keep positive
    · exact cornerZR_mem M xfer roots conj keep positive
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeIn
    ((mirrorKindCharts M).legWord b).iso hP
    (legWord_wireColumn (M := M) C positive b)
  rw [Matrix.one_mul] at h
  exact h

include xfer roots conj keep in
/-- **The passage of the fine classes of columns through the list wire and the corner wire is realisable**: the
exchange with the list, then `c` (on `V`) or its mate `c̄` (on `Vᵛ`). -/
theorem listCornerPass_realisableColumn (positive : 0 < q)
    (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left) (N : ℕ) (b : Bool) :
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        (cornerWordColumn M b))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor (cornerWordColumn M b)).tensor (shoreFineWires M d).wordR)
      (listPass (shoreFamily M) (listL (N + 1))
        (cond b (Corner.cornerPassC M) (SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPassC M)))) := by
  have hc : cond b (Corner.cornerPassC M) (SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPassC M)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (rightHostAR M).word) (cornerWordColumn M b).side)
        (Fin.append (cornerWordColumn M b).side (shores (rightHostAR M).word))
        (Fin.append (currents (rightHostAR M).word) (cornerWordColumn M b).current)
        (Fin.append (cornerWordColumn M b).current (currents (rightHostAR M).word))
        (orderedProductChart (dChartR M) (cornerWordColumn M b).chart)
        (orderedProductChart (cornerWordColumn M b).chart (dChartR M)) := by
    cases b
    · exact mateCornerPass_memC M xfer conj keep
    · exact cornerPass_memC M xfer conj keep
  have hw : (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (cornerWordColumn M b).side
        (cornerWordColumn M b).side (cornerWordColumn M b).current (cornerWordColumn M b).current (cornerWordColumn M b).chart
        (cornerWordColumn M b).chart := by
    cases b
    · exact yBar_wireC M xfer roots conj keep positive
    · exact y_wireC M xfer roots conj keep positive
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (d_isoR M) (list_isoC M N) (cornerWordColumn M b).iso (list_exchange_memC M xfer conj keep N) hc (list_wireC M xfer N) hw
  rw [rightHostAR_currents] at h
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1)), fineWordR_eq M d]
  exact h

include xfer roots in
/-- **The left multiplication by the place projection is realisable** on the list wire. -/
theorem listLeft_place_realisableColumn (N : ℕ) (r : Fin (N + 1)) :
    ((mirrorKindCharts M).listChart (listL (N + 1))).Realisable ((mirrorKindCharts M).listChart (listL (N + 1)))
      (listLeft (shoreFamily M) (listL (N + 1))
        (placeOne (shoreFamily M) (listL (N + 1)) r S.charts.left.referenceClass)) := by
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1))]
  exact list_leftMul_memC M xfer roots N _ (list_point_memC M xfer roots N r)


/-- **A leg is the string of that one leg.** -/
theorem toSingleString_realisableColumn (positive : 0 < q) (b : Bool) :
    ((mirrorKindCharts M).legWord b).Realisable ((mirrorKindCharts M).legString [b]) (toSingleString (q := q) b) := by
  have h := legWord_wireColumn (M := M) C positive b
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := ((mirrorKindCharts M).legWord b).side) (v' := ((mirrorKindCharts M).legString [b]).side)
    (p' := ((mirrorKindCharts M).legWord b).current) (q' := ((mirrorKindCharts M).legString [b]).current)
    rfl (by funext i; fin_cases i; rfl) rfl (by funext i; fin_cases i; rfl)
    (Equiv.refl _) (Equiv.prodPUnit _) (A' := ((mirrorKindCharts M).legWord b).chart)
    (B' := ((mirrorKindCharts M).legString [b]).chart) (by ext; rfl)
    (by
      ext w ⟨x, u⟩
      change (mirrorKindCharts M).legChart b (w ∘ Fin.cast _) x =
        (mirrorKindCharts M).legChart b (fun i => w (Fin.castAdd 0 i)) x * 1
      rw [mul_one]; rfl)
  have e : (toSingleString (q := q) b) =
      (1 : Matrix (Fin q) (Fin q) ℂ).submatrix (Equiv.prodPUnit (Fin q)) (Equiv.refl _) := by
    ext ⟨x, u⟩ y
    rfl
  unfold WordChart.Realisable
  rw [e]
  exact h2


/-- **The string `S T` of legs is the string `S` beside the string `T`.** -/
theorem legString_split_realisableColumn (positive : 0 < q) :
    ∀ S' T : List Bool, ((mirrorKindCharts M).legString (S' ++ T)).Realisable
      (((mirrorKindCharts M).legString S').tensor ((mirrorKindCharts M).legString T))
      (coordRelabel (strAppendEquiv (q := q) S' T).symm)
  | [], T => (legString_wireColumn (M := M) C positive T).unitLeft
  | b :: S', T => by
    have h1 := (legWord_wireColumn (M := M) C positive b).tensor (legString_split_realisableColumn positive S' T)
    have h2 := Realisable.assocL (legWord_wireColumn (M := M) C positive b) (legString_wireColumn (M := M) C positive S')
      (legString_wireColumn (M := M) C positive T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The string `S` beside the string `T` is the string `S T`.** -/
theorem legString_join_realisableColumn (positive : 0 < q) :
    ∀ S' T : List Bool, (((mirrorKindCharts M).legString S').tensor ((mirrorKindCharts M).legString T)).Realisable
      ((mirrorKindCharts M).legString (S' ++ T)) (coordRelabel (strAppendEquiv (q := q) S' T))
  | [], T => (legString_wireColumn (M := M) C positive T).unitLeft_symm
  | b :: S', T => by
    have h1 := Realisable.assocR (legWord_wireColumn (M := M) C positive b) (legString_wireColumn (M := M) C positive S')
      (legString_wireColumn (M := M) C positive T)
    have h2 := (legWord_wireColumn (M := M) C positive b).tensor (legString_join_realisableColumn positive S' T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The string of one leg is the leg.** -/
theorem singleString_leg_realisableColumn (positive : 0 < q) (b : Bool) :
    ((mirrorKindCharts M).legString [b]).Realisable ((mirrorKindCharts M).legWord b)
      (coordRelabel (singleEquiv (q := q) b).symm) :=
  (legWord_wireColumn (M := M) C positive b).unitRight_symm

/-- **The leg is the string of that one leg.** -/
theorem leg_singleString_realisableColumn (positive : 0 < q) (b : Bool) :
    ((mirrorKindCharts M).legWord b).Realisable ((mirrorKindCharts M).legString [b])
      (coordRelabel (singleEquiv (q := q) b)) :=
  (toSingleString_realisableColumn M positive b).of_eq (by
    ext ⟨x, u⟩ y
    simp only [toSingleString, Matrix.of_apply, coordRelabel_apply]
    rfl)

/-- **The string `S b` is the string `S` beside the leg `b`.** -/
theorem lastLetter_split_realisableColumn (positive : 0 < q) (S' : List Bool) (b : Bool) :
    ((mirrorKindCharts M).legString (S' ++ [b])).Realisable
      (((mirrorKindCharts M).legString S').tensor ((mirrorKindCharts M).legWord b))
      (coordRelabel (lastLetterEquiv (q := q) S' b)) := by
  have h := (legString_split_realisableColumn M positive S' [b]).comp
    ((legString_wireColumn (M := M) C positive S').tensor (singleString_leg_realisableColumn M positive b))
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b).symm, coordRelabel_mul_coordRelabel]
  rfl

/-- **The string `S` beside the leg `b` is the string `S b`.** -/
theorem lastLetter_join_realisableColumn (positive : 0 < q) (S' : List Bool) (b : Bool) :
    (((mirrorKindCharts M).legString S').tensor ((mirrorKindCharts M).legWord b)).Realisable
      ((mirrorKindCharts M).legString (S' ++ [b])) (coordRelabel (lastLetterEquiv (q := q) S' b).symm) := by
  have h := ((legString_wireColumn (M := M) C positive S').tensor (leg_singleString_realisableColumn M positive b)).comp
    (legString_join_realisableColumn M positive S' [b])
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b), coordRelabel_mul_coordRelabel]
  exact coordRelabel_congr fun _ => rfl

/-! ### The products with the leg `A` -/

/-- **The identity of the leg `A = L_0` is a member.** -/
theorem legAWord_wireColumn (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (legAWordColumn D period).Realisable (legAWordColumn D period) 1 :=
  leg_wireR Cy positive 0

/-- **The product of a leg with the leg `A` on its right is realisable**: `V A → V` (and `Vᵛ A → Vᵛ`). -/
theorem legCopyRight_realisableColumn (positive : 0 < q) (b : Bool) :
    (((mirrorKindCharts M).legWord b).tensor (legAWordColumn D period)).Realisable ((mirrorKindCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact rightCopy_mem D period C positive (period - 1) 0 (period - 1) (Nat.add_zero _)
  · exact rightCopy_mem D period C positive 1 0 1 (Nat.add_zero _)

/-- **The product of a leg with the leg `A` on its left is realisable**: `A V → V` (and `A Vᵛ → Vᵛ`). -/
theorem legCopyLeft_realisableColumn (positive : 0 < q) (b : Bool) :
    ((legAWordColumn D period).tensor ((mirrorKindCharts M).legWord b)).Realisable ((mirrorKindCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact rightCopy_mem D period C positive 0 (period - 1) (period - 1) (Nat.zero_add _)
  · exact rightCopy_mem D period C positive 0 1 1 (Nat.zero_add _)

/-- **The string `b T` is the leg `b` beside the string `T`**, as a relabelling of coordinates. -/
theorem cons_split_realisableColumn (positive : 0 < q) (b : Bool) (T : List Bool) :
    ((mirrorKindCharts M).legString (b :: T)).Realisable
      (((mirrorKindCharts M).legWord b).tensor ((mirrorKindCharts M).legString T))
      (coordRelabel (consEquiv (q := q) b T)) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
    (legString_wireColumn (M := M) C positive (b :: T)) rfl rfl rfl rfl rfl rfl (Equiv.refl _) (consEquiv b T)
    (by ext; rfl) (by ext; rfl)

/-- **The leg `b` beside the string `T` is the string `b T`**, as a relabelling of coordinates. -/
theorem cons_join_realisableColumn (positive : 0 < q) (b : Bool) (T : List Bool) :
    (((mirrorKindCharts M).legWord b).tensor ((mirrorKindCharts M).legString T)).Realisable
      ((mirrorKindCharts M).legString (b :: T)) (coordRelabel (consEquiv (q := q) b T).symm) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
    (legString_wireColumn (M := M) C positive (b :: T)) rfl rfl rfl rfl rfl rfl (consEquiv b T) (Equiv.refl _)
    (by ext; rfl) (by ext; rfl)

/-! ### The multiplications by the letters of the transfer wire -/

/-- **The multiplication of the last letter of `S` and of the first letter of `S'` by the two letters of the transfer
wire is realisable**: from `(S ⊗ (A ⊗ A)) ⊗ S'` to the string `S S'`. -/
theorem thetaContract_realisableColumn (positive : 0 < q) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    ((((mirrorKindCharts M).legString (S₀ ++ [b])).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).tensor
        ((mirrorKindCharts M).legString (b' :: S₁))).Realisable
      ((mirrorKindCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))) (Corner.thetaContract (q := q) S₀ b b' S₁) := by
  have wS0 := legString_wireColumn (M := M) C positive S₀
  have wS1 := legString_wireColumn (M := M) C positive S₁
  have wb := legWord_wireColumn (M := M) C positive b
  have wb' := legWord_wireColumn (M := M) C positive b'
  have wA := legAWord_wireColumn (D := D) C positive
  have wAA := wA.tensor_one wA
  have wT' := legString_wireColumn (M := M) C positive (b' :: S₁)
  have wbA := wb.tensor_one wA
  have wSbA := wS0.tensor_one wbA
  have m1 := ((lastLetter_split_realisableColumn M positive S₀ b).tensor wAA).tensor wT'
  have r1 := (Realisable.assocR wS0 wb wAA).tensor wT'
  have r2 := (wS0.tensor (Realisable.assocL wb wA wA)).tensor wT'
  have r3 := (Realisable.assocL wS0 wbA wA).tensor wT'
  have wb'S1 := wb'.tensor_one wS1
  have k1 := (wSbA.tensor_one wA).tensor (cons_split_realisableColumn M positive b' S₁)
  have r4 := Realisable.assocR wSbA wA wb'S1
  have r5 := wSbA.tensor (Realisable.assocL wA wb' wS1)
  have c := (wS0.tensor (legCopyRight_realisableColumn M positive b)).tensor
    ((legCopyLeft_realisableColumn M positive b').tensor wS1)
  have k2 := (wS0.tensor_one wb).tensor (cons_join_realisableColumn M positive b' S₁)
  have j1 := (lastLetter_join_realisableColumn M positive S₀ b).tensor wT'
  have j2 := legString_join_realisableColumn M positive (S₀ ++ [b]) (b' :: S₁)
  refine ((((((((((m1.comp r1).comp r2).comp r3).comp k1).comp r4).comp r5).comp c).comp k2).comp j1).comp
    j2).of_eq ?_
  simp only [one_kron_coordRelabel, coordRelabel_kron_one, coordRelabel_kron, Matrix.mul_assoc,
    coordRelabel_mul_coordRelabel, coordRelabel_mul_coordRelabel_assoc]
  rw [coordRelabel_mul, mul_coordRelabel]
  ext y x
  obtain ⟨⟨t, t₂⟩, rfl⟩ := (strAppendEquiv (q := q) (S₀ ++ [b]) (b' :: S₁)).symm.surjective y
  obtain ⟨⟨s₀, v⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t
  obtain ⟨⟨t', a₁, a₂⟩, x₂⟩ := x
  obtain ⟨⟨s₀', vb⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t'
  simp only [Matrix.submatrix_apply, Corner.thetaContract, Matrix.of_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Equiv.refl_symm, Prod.map, id]
  simp [Prod.map, lastLetterEquiv, apply_ite star, Matrix.one_apply, Matrix.kroneckerMap_apply,
    coordinateCopy, Matrix.conjTranspose_apply, strType_cons_ext_iff]
  by_cases h0 : s₀ = s₀' <;> by_cases h1 : v = vb <;> by_cases h2 : t₂.1 = x₂.1 <;> by_cases h3 : t₂.2 = x₂.2 <;>
    by_cases h4 : a₁ = v <;> by_cases h5 : a₂ = t₂.1 <;> simp_all <;> (try intro) <;> simp_all [eq_comm]

/-! ### The concatenation of strings with lists adjoined -/

include xfer roots conj keep in
/-- **The concatenation `(𝒩 ⊗ X) ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ (X ⊗ Y)` is realisable** over a carrier `Pc` of `X` whose passage
of the left outer code is a member: the list of the second factor passes `X` to the left and the lists multiply. -/
theorem listConcat_realisableColumn (positive : 0 < q) (N : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Pc : (shoreFamily M).Carrier X)
    (H : WordChart (FramedCyclicPresentation.localPalette D period) X)
    (E : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    (hH : H.Realisable H 1) (hE : E.Realisable E 1)
    (pass : Pc.pass false ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period false)) H.side) (Fin.append H.side (shores (outerCodeWord D period false)))
      (Fin.append (currents (outerCodeWord D period false)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period false)))
      (orderedProductChart (outerCodeChart S.charts false) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts false))) :
    ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor H).tensor
        (((mirrorKindCharts M).listChart (listL (N + 1))).tensor E)).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor (H.tensor E)) (Corner.listConcatC M (N + 1) Pc) := by
  have hP : (((mirrorKindCharts M).listChart (listL (N + 1))).tensor H).Realisable
      (H.tensor ((mirrorKindCharts M).listChart (listL (N + 1))))
      ((shoreFamily M).framePassage Pc (listL (N + 1))) := by
    rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1))]
    exact list_framePassage_memC M xfer N Pc H.iso hH pass
  have hPa := hP.adjoint C conj keep
  have hm : (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
      ((mirrorKindCharts M).listChart (listL (N + 1)))).Realisable ((mirrorKindCharts M).listChart (listL (N + 1)))
      ((shoreFamily M).frameMul (listL (N + 1))) := by
    rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1))]
    exact list_mul_memC M xfer roots N
  have wL := listChart_wire (M := M) xfer positive (listL (N + 1))
  have wHE := hH.tensor_one hE
  have s1 := Realisable.assocR wL hH (wL.tensor_one hE)
  have s2 := wL.tensor (Realisable.assocL hH wL hE)
  have s3 := wL.tensor (hPa.tensor hE)
  have s4 := wL.tensor (Realisable.assocR wL hH hE)
  have s5 := Realisable.assocL wL wL wHE
  have s6 := hm.tensor wHE
  refine (((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).of_eq ?_
  ext ⟨z₁, z₂, z₃⟩ ⟨⟨w₁, w₂⟩, w₃, w₄⟩
  simp only [Corner.listConcatC, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Prod.map_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const_zero, Equiv.apply_eq_iff_eq_symm_apply, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, ite_mul, mul_one,
    mul_zero, Finset.sum_const_zero, Finset.sum_ite_irrel]
  done

/-! ### The gluing maps -/

include xfer in
/-- **The passage of the left outer code through `S ⊗ A' ⊗ A'` is a member**, at the charts of the shores. -/
theorem strTransferCarrier_pass_memColumn (positive : 0 < q) (T : List Bool) :
    (((mirrorKindCharts M).strCarrier T).tensor (M.AR.tensor M.AR)).pass false ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period false))
          (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).side)
        (Fin.append (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).side
          (shores (outerCodeWord D period false)))
        (Fin.append (currents (outerCodeWord D period false))
          (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).current)
        (Fin.append (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).current
          (currents (outerCodeWord D period false)))
        (orderedProductChart (outerCodeChart S.charts false)
          (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).chart)
        (orderedProductChart
          (((mirrorKindCharts M).legString T).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).chart
          (outerCodeChart S.charts false)) := by
  rw [CodeFamily.Carrier.tensor_pass]
  have pAA := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts false) (leg_isoR D period 0) (leg_isoR D period 0) (legAR_pass_memC M xfer)
    (legAR_pass_memC M xfer) (leg_wireR C positive 0) (leg_wireR C positive 0)
  have wAA := (legAWord_wireColumn (D := D) C positive).tensor_one (legAWord_wireColumn (D := D) C positive)
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts false) ((mirrorKindCharts M).legString T).iso
    ((legAWordColumn D period).tensor (legAWordColumn D period)).iso
    (strCarrier_pass_memColumn M xfer C positive T) pAA (legString_wireColumn (M := M) C positive T) wAA

include xfer roots conj keep in
/-- **The gluing map `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` is realisable** (7f), at the charts of the
shores. -/
theorem gluing_realisableColumn (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) (S₀ : List Bool) (b b' : Bool)
    (S₁ : List Bool) :
    (((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString (S₀ ++ [b]))).tensor
          (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
            ((legAWordColumn D period).tensor (legAWordColumn D period)))).tensor
        (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString (b' :: S₁)))).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))))
      (Corner.gluingC M (N + 1) r S₀ b b' S₁) := by
  have wL := listChart_wire (M := M) xfer positive (listL (N + 1))
  have wS := legString_wireColumn (M := M) C positive (S₀ ++ [b])
  have wS' := legString_wireColumn (M := M) C positive (b' :: S₁)
  have wA := legAWord_wireColumn (D := D) C positive
  have wAA := wA.tensor_one wA
  have g1 := ((returning_realisableColumn M xfer roots conj keep C positive N r (S₀ ++ [b])).tensor
    (transferProj_realisableColumn M xfer roots conj keep positive N r)).tensor
    (returning_realisableColumn M xfer roots conj keep C positive N r (b' :: S₁))
  have g2 := (listConcat_realisableColumn M xfer roots conj keep positive N ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
    ((mirrorKindCharts M).legString (S₀ ++ [b])) ((legAWordColumn D period).tensor (legAWordColumn D period)) wS wAA
    (strCarrier_pass_memColumn M xfer C positive (S₀ ++ [b]))).tensor (wL.tensor_one wS')
  have g3 := listConcat_realisableColumn M xfer roots conj keep positive N
    (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR))
    (((mirrorKindCharts M).legString (S₀ ++ [b])).tensor ((legAWordColumn D period).tensor (legAWordColumn D period)))
    ((mirrorKindCharts M).legString (b' :: S₁)) (wS.tensor_one wAA) wS'
    (strTransferCarrier_pass_memColumn M xfer positive (S₀ ++ [b]))
  have g4 := wL.tensor (thetaContract_realisableColumn M positive S₀ b b' S₁)
  have g5 := returning_realisableColumn M xfer roots conj keep C positive N r ((S₀ ++ [b]) ++ (b' :: S₁))
  exact g1.comp (g2.comp (g3.comp (g4.comp g5)))


end SymPlGH.Paper.Section15Steps
