module

public import SymPlGH.Paper.Section15PiecesChartGramAppend

/-!
# Active pair selection along an arbitrary word chain

A nonempty chain supplies the initial cut from its first letter. The empty
chain has a unique empty labelling, with both conditions vacuous.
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
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => chartGramChain M xfer roots conj keep positive d lxfer hpc R

local notation "LA" => leftMulR (frobRegAlg R)

local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

include hper in
/-- Choose active pairs with the Gram identities and projection laws on any word chain. -/
theorem chart_arc_selection (O : OuterOpening (shoreFamily M)) {r : ℂ} (hr₀ : r ≠ 0)
    (htr : ∀ x, Codes.ptrR (GG x) = r • LA (LE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (hw : WC O xs e f) :
    ∃ p : Fin xs.length → PA, CT O xs e p ∧
      ChartSelectedProjections M xfer roots conj keep positive d lxfer hpc R e p := by
  cases xs with
  | nil => exact ⟨Fin.elim0, trivial, fun t => Fin.elim0 t⟩
  | cons x xs =>
    have hc : Cp e := by
      rw [WordChain] at hw
      obtain ⟨_, -, -, -, -, -, he, -, -⟩ := hw
      exact ⟨he.1.1, he.2.2.1, he.2.1⟩
    obtain ⟨p, hgram, hproj, -⟩ := chart_gram_append M xfer roots conj keep positive d lxfer hpc hper R O
      (x :: xs) hc hr₀ htr hletter hw
    exact ⟨p, hgram, hproj⟩

end SymPlGH.Paper.Section15Steps
