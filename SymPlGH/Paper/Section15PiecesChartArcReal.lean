module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Realisability of the doubled cup at the numbering
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

open WordChart

/-- Relabel the cup on the tensor product as the nested cup on the four legs,
then place it beside the identity of the numbering. -/
theorem chart_arc_real :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (jointLegCarrier lxfer Wc (doubledWord 0)) (jointLegCarrier lxfer Wc (doubledWord 2))
      (Ls (doubledWord 0)) (Ls (doubledWord 2))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) := by
  refine liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
    (doubledCup_hom M xfer roots conj keep positive d lxfer hpc Wc) ?_
  have h := (cupDW_realisable M conj keep positive).comp
    (legString_join_realisable M positive [false, true] [false, true])
  refine h.of_eq ?_
  rw [coordRelabel_mul]
  ext ⟨a, b, c, e, ⟨⟩⟩ ⟨⟩
  change (if ((a,(b,())) : Fin q × Fin q × Unit) = (e,(c,())) then (1 : ℂ) else 0) =
    (if a = e ∧ b = c then 1 else 0)
  simp

end SymPlGH.Paper.Section15Steps
