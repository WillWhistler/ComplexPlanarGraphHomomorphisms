module

public import SymPlGH.Paper.Section15DualLegSeedHost
public import SymPlGH.Paper.Section15DualLegTransport
public import SymPlGH.Paper.Section15StepsStringPassagesAssemblyK'
public import SymPlGH.Paper.Section15DualLegHost
public import SymPlGH.Paper.Section15DualLegColsUnit
public import SymPlGH.Paper.Section15StepsBothSidesContractionK'

/-!
# Lemma 15.39 for the dual leg: the seeds and the host of the passages at the charts `K′`

The passages of the fine classes at the strings of the charts `K′ = dualLegCharts M` are those of the shore at the
strings with the letters exchanged (`bothSidesFPK'`). Their seeds are the seeds of `K′`, and for the host `Vᵛ′ V′` of
`K′`, which is the string `Vᵛ V` of the shore, the passage of the fine classes of rows is the passage `c'_Z` of the host
read through the conjugate chart, and the unit of the host is transparent, by the facts at the string `Vᵛ V` of the
shore (`rowsPass_hostT`, `rowsPass_unitT`).

* `strSeed_map_not`: the seed of the string `T.map not` of the shore is the seed of the string `T` of `K′`;
* `returning_dualLeg_host`: the string `Vᵛ′ V′` of `K′` returning to the place is `Vᵛ V` of the shore;
* `bothSidesFP_seedK'`, `bothSidesFP_hostCoisoK'`, `bothSidesFP_rowsHostK'`, `bothSidesFP_rowsUnitK'`.

Paper: Lemma 15.39; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include M in
/-- **The seed of the string `T.map not` of the shore is the seed of the string `T` of `K′`.** -/
theorem strSeed_map_not : ∀ (T : List Bool) (t : strType q T),
    strSeed M (T.map not) (strMapEquiv not T t) = strSeedK' M T t
  | [], _ => rfl
  | b :: T, t => by
    change (if !b then legSeed M t.1 else star (legSeed M t.1)) * strSeed M (T.map not) (strMapEquiv not T t.2) =
      legSeedK' M b t.1 * strSeedK' M T t.2
    rw [strSeed_map_not T t.2]
    cases b <;> rfl

include xfer roots conj keep positive d in
/-- **The seeds of the passages at the strings of `K′` are the seeds of `K′`.** -/
theorem bothSidesFP_seedK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    ((bothSidesFPK' M xfer roots conj keep positive d sort hpc T).seed :
      (shoreFamily M).Tup sort × strType q T → ℂ) = stringSeedAtK' M sort pc T := by
  funext ⟨z, t⟩
  change pc z * strSeed M (T.map not) (strMapEquiv not T t) = pc z * strSeedK' M T t
  rw [strSeed_map_not M T t]

/-- **The string `Vᵛ′ V′` of `K′` returning to the place is the string `Vᵛ V` of the shore returning to it.** -/
theorem returning_dualLeg_host {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) :
    returning (dualLegCharts M) sort pc [true, false] = returning (shoreKindCharts M) sort pc [false, true] := by
  rw [dualLegCharts, KindCharts.swapLegs_returning]
  rfl

/-- **The conjugate chart cut by the place maps onto the string `Vᵛ′ V′` of `K′` returning to the place.** -/
theorem bothSidesFP_hostCoisoK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    hostCutChartAtK' M sort pc * (hostCutChartAtK' M sort pc)ᴴ = returning (dualLegCharts M) sort pc [true, false] := by
  have h := hostCutChartAtT_coiso M sort hpc
  unfold hostCutChartAtK'
  rw [returning_dualLeg_host M sort pc]
  exact h

include xfer roots conj keep positive d in
/-- **The passage of the fine classes of rows through the host of `K′` is `c'_Z` read through the conjugate chart.** -/
theorem bothSidesFP_rowsHostK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    finePassRowsK' M d sort pc (bothSidesFPK' M xfer roots conj keep positive d sort hpc [true, false]) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostCutChartAtK' M sort pc) =
      (hostCutChartAtK' M sort pc ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        mixedListPass M sort (hostZPassT M) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have h := rowsPass_hostT M xfer roots conj keep positive d hfin sort hpc
  unfold hostCutChartAtK'
  rw [returning_dualLeg_host M sort pc]
  exact h

include xfer roots conj keep positive d in
/-- **The unit of the host of `K′` is transparent for the passage of the fine classes of rows.** -/
theorem bothSidesFP_rowsUnitK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    Transparent (bothSidesFPK' M xfer roots conj keep positive d sort hpc [true, false]).cL
      (returning (dualLegCharts M) sort pc [true, false] *ᵥ
        fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have h := rowsPass_unitT M xfer roots conj keep positive d hfin sort hpc
  rw [returning_dualLeg_host M sort pc]
  exact h

omit [Nonempty pair.leftSupport] in
include xfer roots conj keep positive in
/-- **The host clause of Lemma 15.38 at `K′`, at one number**: the passage through the string `V Vᵛ` of `K′` is the
passage `c'_Z` of the host read through the conjugate chart. -/
theorem stringPassagesHostK' : StringPassagesHostK' M 1 0 (stringPassK' M 1 0) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  exact stringPass_hostT_one M hfin

include xfer roots conj keep positive d in
/-- **The unit of the host of `K′` is transparent for the passage of the fine classes of columns.** -/
theorem bothSidesFP_colsUnitK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    Transparent (bothSidesFPK' M xfer roots conj keep positive d sort hpc [true, false]).cR
      (returning (dualLegCharts M) sort pc [true, false] *ᵥ
        fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) := by
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  have h := colsPass_unitT M hfinC xfer roots conj keep positive d sort hpc
  rw [returning_dualLeg_host M sort pc]
  exact h

include xfer roots conj keep positive d in
/-- **Lemma 15.39 with its seeds and host at the charts `K′`**: the passages `bothSidesFPK'` have the seeds of `K′`,
pass the lists by the inverse of the passages of the lists through the fine classes, and for the host of `K′` the
passage of the rows is `c'_Z` read through the conjugate chart and the unit of the host is transparent for both
sides. -/
theorem bothSidesFP_seedHostK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    FinePassesSeedHostK' M d sort pc (bothSidesFPK' M xfer roots conj keep positive d sort hpc) :=
  ⟨bothSidesFP_seedK' M xfer roots conj keep positive d sort hpc, fun _ => ⟨rfl, rfl⟩,
    bothSidesFP_hostCoisoK' M sort hpc, bothSidesFP_rowsHostK' M xfer roots conj keep positive d sort hpc,
    bothSidesFP_rowsUnitK' M xfer roots conj keep positive d sort hpc,
    bothSidesFP_colsUnitK' M xfer roots conj keep positive d sort hpc⟩

include xfer roots conj keep positive d in
/-- **The fine classes of rows pass the product of the host of `K′`** (Lemma 15.43(i) for the dual leg): the product
`m_E` of `E = (Vᵛ′ V′)^c` is the left action of the host on it, a contraction at the place, which commutes with the
passages at the strings of the dual leg (Lemma 15.42 at `K′`). -/
theorem rowsPass_hostProductK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    HostProductGen M (dualLegCharts M) sort pc (rowsPassK' M sort pc (padded [])) :=
  (fineHost_of_capConcatGen M (dualLegCharts M) sort pc (bothSidesFPK' M xfer roots conj keep positive d sort hpc)
    (fun b => contractionAtPlaceK' M xfer roots conj keep positive d sort hpc b)).product false

include xfer roots conj keep positive d in
/-- **The fine classes of columns pass the product of the host of `K′`.** -/
theorem colsPass_hostProductK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    HostProductGen M (dualLegCharts M) sort pc (colsPassK' M sort pc (padded [])) :=
  (fineHost_of_capConcatGen M (dualLegCharts M) sort pc (bothSidesFPK' M xfer roots conj keep positive d sort hpc)
    (fun b => contractionAtPlaceK' M xfer roots conj keep positive d sort hpc b)).product true

end Corner

end SymPlGH.Paper.Section15Steps
