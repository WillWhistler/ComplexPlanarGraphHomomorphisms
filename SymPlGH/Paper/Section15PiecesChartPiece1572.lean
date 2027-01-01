module

public import SymPlGH.Paper.Section15PiecesChartUnit
public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15PiecesChartActionMul
public import SymPlGH.Paper.Section15PiecesChartHostSwap
public import SymPlGH.Paper.Section15ChartActionNatural
public import SymPlGH.Paper.Section15PiecesChartActionStar

/-!
# The action laws of the chart of a cut piece

At the family of Lemma 15.67(a), the chart `ch` of a cut piece `eY` on the numbered lift (Lemma 15.71):

* `pieceChartN_unit_exists`: **the chart sends the unit of the lift to the cut piece**, `ch(η ⊗ u) = eG`;
* `pieceProj_comm_liftChart`: the piece commutes with the balanced action of the lift, from the slot naturality of
  the action of the lift and the exchange of the two actions on the doubled wire;
* `leftCut_comm_liftChart_piece`: so does the cut piece, for a central projection acting alike on the two sides of
  the lift;
* `pieceChartN_mul_piece`, `pieceChartN_star_piece`: **the chart respects products and adjoints**.

Paper: Lemma 15.71 (Step 8, the product of the two actions); Lemma 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode)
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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R) B₀

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The chart sends the unit of the lift to the cut piece**: there is a slice vector `u` of the unit of the lift,
`Σ_l u_l B_l = 1`, and `ch(η ⊗ u) = eG` for an idempotent cut. -/
theorem pieceChartN_unit_exists {e : Fin k → ℂ}
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hid : leftCut M xfer roots conj keep positive d lxfer hpc R e G * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G) :
    ∃ u : (Z₀).L → ℂ, ∑ l, u l • B₀ l = 1 ∧
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G (chartPure (frobRegAlg R).unit u) =
        leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  obtain ⟨u, -, hu⟩ := chartSlices_unit_exists M xfer roots conj keep positive d hpc
  exact ⟨_, hu, pieceChartN_unit M xfer roots conj keep positive d lxfer hpc R hid _ hu⟩


/-! ### The two actions through their reads -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "J₀" => pairLoopsBundle M xfer roots conj keep positive d hpc true

/-- **The action of `J` on the doubled wire through the reads of its lift**:
`υ_J(u) = c^{-1/2} Σ_x â_J(x) (T_{u, x} ⊗ 1)`, read on `Vᵛ V`. -/
theorem pieceAction_slice_reads (u : (J₀).L) :
    placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) u =
      ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
        ∑ x, pairHatAct d true (J₀).X.incl x * (liftDualRead (J₀).base u x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))).submatrix
        doubledEquiv doubledEquiv := by
  change (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) u).submatrix doubledEquiv doubledEquiv = _
  rw [bundlePairAct, placeSlice_smul, placeSlice_liftPairAct]

/-- **The action of the lift of `𝖠₀` on the doubled wire through the reads of its lift**:
`B_b = Σ_y â_𝖠(y) (T_{b, y} ⊗ 1)`, read on `Vᵛ V`. -/
theorem chartSlices_reads (b : (Z₀).L) :
    B₀ b = (∑ y, pairHatAct d true (Z₀).X.incl y *
        (liftDualRead (Z₀).base b y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))).submatrix doubledEquiv doubledEquiv := by
  change (placeSlice (liftPairAct (Z₀).base (pairHatAct d true (Z₀).X.incl)) b).submatrix doubledEquiv doubledEquiv = _
  rw [placeSlice_liftPairAct]

/-- **The passage of the bundle of `J` through the numbered lift of `𝖠₀`** is `R̲_{J, 𝖠₀}`. -/
theorem chartCarrier_pass_pieceSort :
    (U₀).pass pieceSort = bundleCross M xfer roots conj keep positive d (J₀) (Z₀) := rfl

/-- **The exchange of the two actions on `Vᵛ V` from the exchange on `Fin q × Fin q`**: it suffices to prove `hb` for the
actions before the relabelling `doubledEquiv` of the strand. -/
theorem exchange_of_doubled {Hj Ha : Type} [Fintype Hj] [Fintype Ha]
    (T : Hj → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (B : Ha → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (L : Hj → Hj → Matrix Ha Ha ℂ)
    (h : ∀ u b, T u * B b = ∑ t, ∑ j, L t u j b • (B j * T t)) (u : Hj) (b : Ha) :
    (T u).submatrix doubledEquiv doubledEquiv * (B b).submatrix doubledEquiv doubledEquiv =
      ∑ t, ∑ j, L t u j b • ((B j).submatrix doubledEquiv doubledEquiv * (T t).submatrix doubledEquiv doubledEquiv) := by
  rw [Matrix.submatrix_mul_equiv, h]
  ext p r
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.submatrix_mul_equiv]
  rfl

set_option maxHeartbeats 800000 in
/-- **`hb` from the exchange of the actions read through their lifts** on `Fin q × Fin q`. -/
theorem hostExchange_of_reads
    (h : ∀ u b,
      ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
          ∑ x, pairHatAct d true (J₀).X.incl x * (liftDualRead (J₀).base u x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (∑ y, pairHatAct d true (Z₀).X.incl y * (liftDualRead (Z₀).base b y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ∑ t, ∑ j, passageBlock (bundleCross M xfer roots conj keep positive d (J₀) (Z₀)) t u j b •
        ((∑ y, pairHatAct d true (Z₀).X.incl y * (liftDualRead (Z₀).base j y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
          ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
            ∑ x, pairHatAct d true (J₀).X.incl x * (liftDualRead (J₀).base t x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))) :
    ∀ u b, placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) u * B₀ b =
      ∑ t, ∑ j, passageBlock ((U₀).pass pieceSort) t u j b •
        (B₀ j * placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) t) := by
  intro u b
  rw [pieceAction_slice_reads, chartSlices_reads, chartCarrier_pass_pieceSort,
    exchange_of_doubled _ _ (fun t u => passageBlock (bundleCross M xfer roots conj keep positive d (J₀) (Z₀)) t u) h u b]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pieceAction_slice_reads, chartSlices_reads]

section Exchange

variable (hn : ∀ s, SymPlGH.Even.Record.PassReaderNatural ((V₀).pass s) ((U₀).pass s) B₀)
  (hb : ∀ u b, placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) u * B₀ b =
    ∑ t, ∑ j, passageBlock ((U₀).pass pieceSort) t u j b •
      (B₀ j * placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) t))

include hn in
/-- The balanced action of the lift is natural for the passages of the numbering. -/
theorem chartSlices_carrierPass_natural :
    SymPlGH.Even.Record.PassReaderNatural (doubledPass M xfer roots conj keep positive d lxfer hpc R).c
      (frobRefPass R (U₀)).c B₀ :=
  carrierPass_chart_natural R (V₀) (U₀) B₀ hn

include hn hb in
/-- **The piece commutes with the balanced action of the lift** (Lemma 15.71: the two actions commute with the
projection of the piece). -/
theorem pieceProj_comm_liftChart (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * X₀ a =
      X₀ a * pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
  liftChart_comm_opened R (V₀) (U₀) B₀ hn pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc) x
    (fun t => carrierPass_conj_z R (U₀) pieceSort x t) hb
    (fun z => numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z) a

include hn hb in
/-- **The cut piece commutes with the balanced action of the lift**, for a central projection whose two actions
agree on the lift. -/
theorem leftCut_comm_liftChart_piece {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * X₀ a =
      X₀ a * leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  have hP := frobRefPass_productLaw R (V₀)
  exact liftChart_comm_cut (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP) (frobRefPass_unit R (V₀)) (frobRefPass R (U₀)) B₀
    (chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R hn) e he _ a
    (pieceProj_comm_liftChart M xfer roots conj keep positive d lxfer hpc R hn hb x a)

include hn hb in
/-- **The chart of a cut piece respects products** (Lemma 15.71). -/
theorem pieceChartN_mul_piece {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hm : ∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) (a b : Fin k × (Z₀).L → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) b =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
        (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ a b) :=
  pieceChartN_mul M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
    (leftCut_comm_liftChart_piece M xfer roots conj keep positive d lxfer hpc R hn hb he x) (frobRefPass R (U₀))
    (chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R hn) μ hm a b


include hn hb in
/-- **The chart of a cut piece respects products**, with the numbered product of the lift of the product of pairs. -/
theorem pieceChartN_mul_exists {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ, ∀ a b : Fin k × (Z₀).L → ℂ,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
          pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) b =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
          (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ a b) := by
  obtain ⟨U, ml, -, -, hm⟩ := chartSlices_mul_exists M xfer roots conj keep positive d lxfer hpc
  exact ⟨ml * Uᴴ, pieceChartN_mul_piece M xfer roots conj keep positive d lxfer hpc R hn hb hc he x _ hm⟩

include hn hb in
/-- **The chart of a cut piece respects adjoints** (Lemma 15.71). -/
theorem pieceChartN_star_piece {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort)
    (hCh : (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (S : Matrix (Z₀).L (Z₀).L ℂ) (hs : ∀ h, (B₀ h)ᴴ = ∑ j, S j h • B₀ j) (a : Fin k × (Z₀).L → ℂ) :
    (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)ᴴ =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
        (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a) :=
  pieceChartN_star M xfer roots conj keep positive d lxfer hpc R
    (leftCut_comm_liftChart_piece M xfer roots conj keep positive d lxfer hpc R hn hb he x) (frobRefPass R (U₀))
    (chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R hn) hCh S hs a

end Exchange


/-! ### The exchange of the two actions, and the laws from the naturality of the chart alone -/

/-- **The action of `J` and the action of the lift of `𝖠₀` exchange on the doubled wire** by the passage `R̲_{J, 𝖠₀}` of
their two bundles (Lemma 15.71: the two actions commute with the projection of the piece). -/
theorem pieceAction_chartSlices_exchange :
    ∀ u b, placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) u * B₀ b =
      ∑ t, ∑ j, passageBlock ((U₀).pass pieceSort) t u j b •
        (B₀ j * placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc) t) :=
  hostExchange_of_reads M xfer roots conj keep positive d lxfer hpc
    (chart_host_reads_swap M xfer roots conj keep positive d lxfer hpc)

section Natural

variable (hn : ∀ s, SymPlGH.Even.Record.PassReaderNatural ((V₀).pass s) ((U₀).pass s) B₀)

include hn in
/-- **The piece commutes with the balanced action of the lift.** -/
theorem pieceProj_comm_liftChart_of_natural (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * X₀ a =
      X₀ a * pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
  pieceProj_comm_liftChart M xfer roots conj keep positive d lxfer hpc R hn
    (pieceAction_chartSlices_exchange M xfer roots conj keep positive d lxfer hpc) x a

include hn in
/-- **The cut piece commutes with the balanced action of the lift**, for a central projection whose two actions
agree on the lift. -/
theorem leftCut_comm_liftChart_of_natural {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * X₀ a =
      X₀ a * leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  leftCut_comm_liftChart_piece M xfer roots conj keep positive d lxfer hpc R hn
    (pieceAction_chartSlices_exchange M xfer roots conj keep positive d lxfer hpc) he x a

include hn in
/-- **The chart of a cut piece respects products** (Lemma 15.71). -/
theorem pieceChartN_mul_of_natural {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ, ∀ a b : Fin k × (Z₀).L → ℂ,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
          pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) b =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
          (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ a b) :=
  pieceChartN_mul_exists M xfer roots conj keep positive d lxfer hpc R hn
    (pieceAction_chartSlices_exchange M xfer roots conj keep positive d lxfer hpc) hc he x

include hn in
/-- **The chart of a cut piece respects adjoints** (Lemma 15.71). -/
theorem pieceChartN_star_of_natural {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort)
    (hCh : (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (S : Matrix (Z₀).L (Z₀).L ℂ) (hs : ∀ h, (B₀ h)ᴴ = ∑ j, S j h • B₀ j) (a : Fin k × (Z₀).L → ℂ) :
    (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)ᴴ =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
        (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a) :=
  pieceChartN_star_piece M xfer roots conj keep positive d lxfer hpc R hn
    (pieceAction_chartSlices_exchange M xfer roots conj keep positive d lxfer hpc) he x hCh S hs a

end Natural


/-! ### The chart on a domain of the lift -/

/-- **The chart of a cut piece on a domain `D` of the numbered lift**: the restriction of `pieceChartN` to `D`. -/
def pieceChartOn (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (D : Submodule ℂ (Fin k × (Z₀).L → ℂ)) :
    D →ₗ[ℂ] Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G).comp D.subtype

/-- **The chart on a domain takes values in the algebra of the cut piece**: the operators fixed by the cut on both
sides that commute with the right action of `𝒩`. -/
theorem pieceChartOn_cut {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x : Cs.X pieceSort)
    (hG : ∀ z, pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x)
    (D : Submodule ℂ (Fin k × (Z₀).L → ℂ)) (a : D) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
        pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a =
      pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a ∧
    pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a *
        leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a ∧
    ∀ z, pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a *
        numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z *
        pieceChartOn M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) D a :=
  pieceChartN_cut_rightLinear M xfer roots conj keep positive d lxfer hpc R e
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x) hG a.1


/-! ### The laws at the printed family -/

/-- The slices of the action of the lift of `𝖠₀` are natural for the passages of every code of the family. -/
theorem chartSlices_natural (s : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural ((V₀).pass s) ((U₀).pass s) B₀ :=
  chartAction_natural_jointLeg M xfer roots conj keep positive d hpc lxfer s

/-- **The piece commutes with the balanced action of the lift** (Lemma 15.71). -/
theorem pieceProj_comm_liftChart_printed (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * X₀ a =
      X₀ a * pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
  pieceProj_comm_liftChart_of_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc) x a

/-- **The cut piece commutes with the balanced action of the lift** (Lemma 15.71), for a central projection whose two
actions agree on the lift. -/
theorem leftCut_comm_liftChart_printed {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * X₀ a =
      X₀ a * leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  leftCut_comm_liftChart_of_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc) he x a

/-- **The chart of a cut piece respects products** (Lemma 15.71): with the numbered product of the lift of the product
of pairs, `ch(a) ch(b) = ch(a b)`. -/
theorem pieceChartN_mul_printed {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ, ∀ a b : Fin k × (Z₀).L → ℂ,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
          pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) b =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
          (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ a b) :=
  pieceChartN_mul_of_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc) hc he x

/-- **The chart of a cut piece respects adjoints** (Lemma 15.71), for slices closed under adjoints. -/
theorem pieceChartN_star_printed {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort)
    (hCh : (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (S : Matrix (Z₀).L (Z₀).L ℂ) (hs : ∀ h, (B₀ h)ᴴ = ∑ j, S j h • B₀ j) (a : Fin k × (Z₀).L → ℂ) :
    (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)ᴴ =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
        (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a) :=
  pieceChartN_star_of_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc) he x hCh S hs a


/-- **The chart of a cut piece respects adjoints** (Lemma 15.71): with the numbered adjoint of the lift,
`ch(a)ᴴ = ch(a^†)`. -/
theorem pieceChartN_star_exists_printed {e : Fin k → ℂ}
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort)
    (hCh : (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :
    ∃ S : Matrix (Z₀).L (Z₀).L ℂ, ∀ a : Fin k × (Z₀).L → ℂ,
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)ᴴ =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
          (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a) := by
  obtain ⟨S, hs⟩ := chartSlices_star_exists M xfer roots conj keep positive d lxfer hpc
  exact ⟨S, pieceChartN_star_printed M xfer roots conj keep positive d lxfer hpc R he x hCh S hs⟩


/-- The cut of a piece by a central projection is self-adjoint. -/
theorem leftCut_pieceProj_herm {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x : Cs.X pieceSort) :
    (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  have hE : (numLeft M xfer roots conj keep positive d lxfer hpc R e)ᴴ = numLeft M xfer roots conj keep positive d lxfer hpc R e := by
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  simp only [leftCut]
  rw [Matrix.conjTranspose_mul, pieceProj_herm, hE]
  exact (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e).symm

/-- **The chart of a cut piece respects adjoints** (Lemma 15.71), for a central projection whose two actions agree on
the lift. -/
theorem pieceChartN_star_central {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) :
    ∃ S : Matrix (Z₀).L (Z₀).L ℂ, ∀ a : Fin k × (Z₀).L → ℂ,
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)ᴴ =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
          (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a) :=
  pieceChartN_star_exists_printed M xfer roots conj keep positive d lxfer hpc R he x
    (leftCut_pieceProj_herm M xfer roots conj keep positive d lxfer hpc R hc x)

end SymPlGH.Paper.Section15Steps
