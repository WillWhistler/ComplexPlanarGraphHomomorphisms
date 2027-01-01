module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLifts

/-!
# The two actions of an element of the numbered cuts agree on the lifts of every word

At the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`.

* `wordRight_eq_wordLeft_of_inNumberedC`: an element `z` of the set `𝒞` of Lemma 15.72(iii) (`InNumberedC`) acts in
  the same way from the left and from the right on the product over `𝒩` of the lifts of every word of objects of grade
  zero, `ρ_W(z) = L_z ⊗ 1`;
* `liftCut_of_inNumberedC`: a central projection of `𝒩` in `𝒞` is a cut of the calculus of the lifts.

Paper: Lemma 15.71 (the hypothesis on `e`: it acts in the same way from the left and from the right on the lift, at
every place, of every object of grade zero), Lemma 15.72(iii).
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **An element of `𝒞` acts in the same way from the left and from the right on the lifts of every word**
(Lemma 15.71, the hypothesis on `e`; Lemma 15.72(iii)): for `z` in the set `𝒞` of the numbered cuts, the right action
`ρ_W(z)` of `z` on the product over `𝒩` of the lifts of every word `W` of objects of grade zero is its left action
`L_z ⊗ 1`. -/
theorem wordRight_eq_wordLeft_of_inNumberedC {O : OuterOpening (shoreFamily M)} {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    (W : List (LiftObj M xfer roots conj keep positive d hpc)) :
    wordRight M xfer roots conj keep positive d lxfer hpc R W z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R W z :=
  wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hz W

/-- **A central projection of `𝒩` in `𝒞` is a cut of the calculus of the lifts** (Lemma 15.71, Lemma 15.72(iii)). -/
def liftCut_of_inNumberedC {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e) :
    SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
  ⟨e, hc, wordRight_eq_wordLeft_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC⟩

/-- The cut of the calculus of the lifts made from a central projection in `𝒞` is that projection. -/
theorem liftCut_of_inNumberedC_e {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e) :
    (liftCut_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC).e = e :=
  rfl

end SymPlGH.Paper.Section15Steps

