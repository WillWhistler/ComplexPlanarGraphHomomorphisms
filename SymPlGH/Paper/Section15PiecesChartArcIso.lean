module

public import SymPlGH.Paper.Section15PiecesChartStringIso
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-!
# The string chart along an arbitrary word chain

Each step of a word chain records a minimal numbered cut below the left
end of the piece. The defining property of the left end gives a nonzero
cut piece. This supplies the local range hypotheses at every step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutUnder" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

/-- The steps in an arc already give the cuts needed for the string range proof. -/
theorem chart_arc_ready (O : OuterOpening (shoreFamily M))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (hw : WC O xs e f) :
    ChartStringReady M xfer roots conj keep positive d lxfer hpc R xs e := by
  induction xs generalizing e with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨e', hc', hle', heq, _, hle, hu, _, htail⟩ := hw
    have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
      ⟨hu.1.1, hu.2.2.1, hu.2.1⟩
    have hne : leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) ≠ 0 := fun h0 =>
      hu.2.2.2.2.1 ((leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.2 e hc hle h0)
    exact ⟨honto x e ⟨hu.1, hu.2.1, hu.2.2.1, hle, hu.2.2.2.2⟩ hne, e',
      ⟨hc', hle', heq⟩, ih htail⟩

include hper in
set_option maxHeartbeats 1600000 in
/-- The chart of any arc starting at a numbered cut is a string chart isomorphism. -/
theorem chart_arc_iso (O : OuterOpening (shoreFamily M))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (xs : List (Cs.X pieceSort)) {kk e f : Fin k → ℂ} (he : CutUnder O kk e)
    (hw : WC O xs e f) :
    StringChartIso M xfer roots conj keep positive d lxfer hpc R e xs := by
  have hready := chart_arc_ready M xfer roots conj keep positive d lxfer hpc R O honto xs hw
  obtain ⟨hc, ha⟩ := chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he
  obtain ⟨μ,hB,hμ⟩ := pieceStringChart_mul_printed M xfer roots conj keep positive d lxfer hpc R hc ha
  obtain ⟨u,hu,hη⟩ := pieceStringChart_unit_printed M xfer roots conj keep positive d lxfer hpc R e
  obtain ⟨Sw,hs⟩ := pieceStringChart_star_printed M xfer roots conj keep positive d lxfer hpc R hc ha
  refine ⟨⟨μ,hB,hμ _⟩, ⟨u,hu,hη _⟩, ⟨Sw _, hs _⟩, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨v,rfl⟩
    exact chart_string_supported M xfer roots conj keep positive d lxfer hpc R hc ha _ v
  · exact fun hX => chart_range_onto M xfer roots conj keep positive d lxfer hpc R _ hc
      hready X hX.1 hX.2.1 hX.2.2

end SymPlGH.Paper.Section15Steps
