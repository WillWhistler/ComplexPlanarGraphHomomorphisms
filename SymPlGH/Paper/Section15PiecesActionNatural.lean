module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15BundlesLabelsActNatural

/-!
# The action `υ_J` on the doubled wire is natural for every code of the family

At the family of Lemma 15.67(a) with the coarse label wires: for every code `t` of the joint family, the slices of the
action `υ_J` of the bundle of `J` on the doubled wire `Vᵛ V` are natural for the passage of `t` through `Vᵛ V` and for
its passage through the bundle of `J` (`pieceAction_natural_all`): the coarse codes by Lemma 15.68 for the coarse
classes, the bundles by Lemma 15.68 for the bundles.

Paper: Lemma 15.68; Lemma 15.67.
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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

/-- **Lemma 15.68 at the doubled wire, for every code of the joint family**: the slices of `υ_J` on `Vᵛ V` are natural
for the passage of every code `t` through `Vᵛ V` and for its passage through the bundle of `J`. -/
theorem pieceAction_natural_all (t : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t pieceSort) (placeSlice (pieceAction M xfer roots conj keep positive d lxfer hpc)) := by
  rcases t with s | t
  · exact bundlePairAct_natural_coarse M xfer roots conj keep positive d hpc lxfer s
  · exact bundlePairAct_natural_jointLeg M xfer roots conj keep positive d hpc lxfer
      (partCFamily M xfer roots conj keep positive d hpc) t true

end SymPlGH.Paper.Section15Steps
