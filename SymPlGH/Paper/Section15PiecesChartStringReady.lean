module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# The range hypotheses along a string of pieces

At each letter the chart is onto at the current cut, and the cut
reached through this letter is the initial cut for the tail.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The one-letter range and the successive cuts required to prove
surjectivity of the chart of a string. -/
def ChartStringReady : List (Cs.X pieceSort) → (Fin k → ℂ) → Prop
  | [], _ => True
  | x :: xs, e =>
    (∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T) ∧
    ∃ f, OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e f ∧ ChartStringReady xs f

end SymPlGH.Paper.Section15Steps
