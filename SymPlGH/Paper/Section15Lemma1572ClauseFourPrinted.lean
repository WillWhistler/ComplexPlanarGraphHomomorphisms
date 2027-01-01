module

public import SymPlGH.Paper.Section15Lemma1572ClauseFour
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesEndRealisable

/-!
# Lemma 15.72(iv) at the family of Lemma 15.67(a)

At the pieces `G_x = Θ_x` of the labels `x` of `J`, with the end projections `sp′ = leftEndProj G_x` and
`sp = rightEndProj G_x`, realisable by Lemma 15.69, and the realisable central projections of `𝒩` closed under
products:

* `lemma_15_72_iv_of_sideInputs`: clause (iv) from the inputs of (15.transport) at the two ends of every piece.

Paper: Lemma 15.72(iv); step 15.p.9.min; Lemma 15.69; Lemma 15.67.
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

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **Lemma 15.72(iv) at the family of Lemma 15.67(a), from the inputs at the two ends of every piece**: given at
every piece `G_x` the inputs of (15.transport) at its right end and at its left end, with the weights `w_a`, `w_b`,
clause (iv) holds: for minimal realisable `k ≤ sp′` and `k′ ≤ sp` either `kG = Gk′ ≠ 0` or `kGk′ = 0`; for every such
`k` exactly one such `k′` has `kG = Gk′`, and for every such `k′` exactly one such `k`; and the projections of the
classes, sums of minimal realisable central projections, are central idempotents passing every piece. -/
theorem lemma_15_72_iv_of_sideInputs
    (wa wb : Cs.X pieceSort →
      Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ → Fin k → ℂ)
    (D : ∀ x, CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R)
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (wa x) (wb x))
    (D' : ∀ x, CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R).swap
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (wb x) (wa x)) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).ClauseFour
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R)
      (fun x => leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (fun x => rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :=
  lemma_15_72_iv_of_sides M xfer roots conj keep positive d lxfer hpc hper R
    (fun _ _ hx hy => realisableCentralProj_mul M xfer roots conj keep positive d lxfer hpc hper R hx hy)
    (fun x => ⟨leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x,
      rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x⟩) wa wb D D'

end SymPlGH.Paper.Section15Steps
