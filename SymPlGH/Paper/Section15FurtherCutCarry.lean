module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector
public import SymPlGH.Paper.Section15NumberingPartialTrace
public import SymPlGH.Paper.Section15PiecesProjRealisable

/-!
# Carrying a further cut through the doubled wire

The passage of the frame word through the doubled wire is realisable at the
printed family. This lets us carry any realisable map through the passage and
take its partial trace from the other side, including a piece after a further cut.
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


open SymPlGH.Evaluation.Odd.Codes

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
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

local notation "DW" => strType q [false, true]
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "DL" => DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R
local notation "NR" => NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "cN" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-- The passage carries every realisable doubled map to a realisable map with the numbering on the right. -/
theorem doubledNumberingRealisable_carry {T : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hT : DR T) :
    DL (cN * T * (cN)ᴴ) :=
  doubledNumberingRealisableL_carry M xfer roots conj keep positive d lxfer hpc hper R
    (framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper) hT

/-- The partial trace of the carried map is realisable on the numbering. -/
theorem partialTraceLNum_carry_realisable {T : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hT : DR T) :
    NR (Codes.ptrL (cN * T * (cN)ᴴ)) :=
  partialTraceLNum_realisable M xfer roots conj keep positive d lxfer hpc hper R
    (doubledNumberingRealisable_carry M xfer roots conj keep positive d lxfer hpc hper R hT)

/-- Both partial traces of a piece after a further realisable cut are realisable on the numbering.
The cut need not commute with the piece for this conclusion. -/
theorem pieceMul_partialTraces_realisable (x : Cs.X pieceSort)
    {Q : Matrix (Fin k × DW) (Fin k × DW) ℂ} (hQ : DR Q) :
    NR (Codes.ptrR (Q * GG x)) ∧ NR (Codes.ptrL (cN * (Q * GG x) * (cN)ᴴ)) := by
  have hT : DR (Q * GG x) :=
    liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hQ
      (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  exact ⟨partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hT,
    partialTraceLNum_carry_realisable M xfer roots conj keep positive d lxfer hpc hper R hT⟩

end SymPlGH.Paper.Section15Steps
