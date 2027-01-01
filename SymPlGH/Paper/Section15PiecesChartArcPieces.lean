module

public import SymPlGH.Paper.Section15PiecesChartArcCarry
public import SymPlGH.Paper.Section15PiecesChartArcReindex
public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftReal
public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15PiecesChartStringRight
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs

/-!
# Lemma 15.76. Realisability of the projection of a string of pieces
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- The split into the first doubled wire and the remaining wires is an
identification of the carriers of the joint family. -/
theorem chart_arc_split (n : ℕ) :
    SameBlocks (JL (doubledWord (n + 1))) ((V₀).tensor (JL (doubledWord n)))
      (strAppendEquiv [false, true] (doubledWord n)) := by
  intro s a b y y'
  refine (jointLeg_append_block M xfer roots conj keep positive d lxfer hpc Wc [false, true] (doubledWord n) s a b y y').trans ?_
  rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rfl

set_option maxHeartbeats 640000 in
/-- The projection of an entire string of pieces is realisable, in the leg
coordinates of the doubled word. Split off its first piece and carry the
remaining projection past that doubled wire. -/
theorem chart_arc_pieces : ∀ xs : List (Cs.X pieceSort),
    LNR (JL (doubledWord xs.length)) (JL (doubledWord xs.length))
      (Ls (doubledWord xs.length)) (Ls (doubledWord xs.length)) (Ps xs)
  | [] => by
    rw [pieceString]
    exact liftNumberingRealisable_one M xfer roots conj keep positive d lxfer hpc hper R (legString_wire (M := M) C positive [])
  | x :: xs => by
    have hL := legString_wire (M := M) C positive [false, true]
    have hW := legString_wire (M := M) C positive (doubledWord xs.length)
    have hA := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R (JL (doubledWord xs.length)) hL hL hW
      (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
    have hB := liftNumberingRealisable_passOver M xfer roots conj keep positive d lxfer hpc hper R hW hW (chart_arc_pieces xs)
    have h := liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hA hB
    rw [Matrix.submatrix_mul_equiv] at h
    have hs := chart_arc_split M xfer roots conj keep positive d lxfer hpc xs.length
    have hgoal := liftNumberingRealisable_reindex M xfer roots conj keep positive d lxfer hpc hper R hs hs
      (legString_split_realisable (M := M) positive [false, true] (doubledWord xs.length))
      (legString_join_realisable (M := M) positive [false, true] (doubledWord xs.length)) h
    rw [pieceString]
    exact hgoal

/-- A string of pieces satisfies all four requirements of the projection rule. -/
theorem chart_arc_piece_proj (xs : List (Cs.X pieceSort)) :
    StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R xs.length (Ps xs) :=
  ⟨chart_arc_pieces M xfer roots conj keep positive d lxfer hpc hper R xs, chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs,
    fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs z).symm,
    chart_pieceString_right M xfer roots conj keep positive d lxfer hpc R xs⟩

end SymPlGH.Paper.Section15Steps

