module

public import SymPlGH.Paper.Section15PiecesChartGramSelection

/-!
# One-letter Gram data on the chosen active summands

Only the pair carrying a nonzero cut needs an orthogonal projection.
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

section Family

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
local notation "CutUnder" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

/-- A pair for each nonzero left cut, with the projection and Gram identities on that pair. -/
def ChartGramActiveLetters (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
    ∃ i j : Cs.X centreSortJ, (Pm e i j * Pm e i j = Pm e i j ∧ (Pm e i j)ᴴ = Pm e i j) ∧
      ∃ a : ℂ, a ≠ 0 ∧
        chartClosedGram (chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)) (LC e (GG x)) =
          a • Pm e i j

/-- Forgetting the projection identity gives the ordinary one-letter Gram data. -/
theorem chart_gram_active_letters_forget (O : OuterOpening (shoreFamily M))
    (h : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ChartGramLetters M xfer roots conj keep positive d lxfer hpc R O := by
  intro x e he hne
  obtain ⟨i, j, _, hg⟩ := h x e he hne
  exact ⟨i, j, hg⟩

end Family

end SymPlGH.Paper.Section15Steps
