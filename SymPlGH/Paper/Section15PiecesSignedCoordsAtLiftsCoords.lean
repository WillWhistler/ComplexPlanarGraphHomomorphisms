module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsGen
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtClosuresL
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsFibre
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsClosed
public import SymPlGH.Paper.Section15PiecesLiftDualsCut

/-!
# Signed coordinates of the calculus of the lifts at the printed cuts

The proof of Lemma 15.72 (*the calculus of the lifts*), Theorem 13.32(a): at a cut `e` of the calculus of the lifts
under a projection of `𝒞`, the calculus of the lifts at the cut has signed coordinates, read through the generation
isometries (`genIsometries`) in the coordinates of the calculus of words of the generating wire, with the unitary super
fibre functor of Lemma 15.44(iii) and the trace read from the closures of the letters.

* `cutSignedCoords_of_inputs`: **signed coordinates at the cut**, from the closures of the letters;
* `cutSignedCoords_of_inputs_S_nil`: the coordinates of the empty word are a point.

Paper: the proof of Lemma 15.72 (*the calculus of the lifts*); Lemma 15.44(iii); Theorem 13.32(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open CategoryTheory MonoidalCategory
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)


set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

/-- **Signed coordinates of the calculus of the lifts at a printed cut** (the proof of Lemma 15.72, *the calculus of
the lifts*; Theorem 13.32(a)): at a cut `e ≠ 0` under a projection `k` of `𝒞`, given that the closures of the letters
of the generating wire preserve the trace, the calculus of the lifts at the cut has signed coordinates. -/
noncomputable def cutSignedCoords_of_inputs (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hcut : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk E.e) (hne : E.e ≠ 0)
    (LC : LetterClosures (wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E))) :
    CutSignedCoords (CL E.e) :=
  (genIsometries M xfer roots conj keep positive d lxfer hpc hper R E).transferCoordsL
    (wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E))
    (exists_unitarySuperFibre_genBundle M xfer roots conj keep positive d lxfer hpc hper R E
      (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E) hne
      (cutLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E O hcut)).choose
    (wordLiftCalc_closedScalars_of_cut M xfer roots conj keep positive d lxfer hpc hper R E O hcut GB)
    (wordLiftCalc_e_ne M xfer roots conj keep positive d lxfer hpc hper R E GB hne) LC

theorem cutSignedCoords_of_inputs_S_nil (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hcut : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk E.e) (hne : E.e ≠ 0)
    (LC : LetterClosures (wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E))) :
    (cutSignedCoords_of_inputs M xfer roots conj keep positive d lxfer hpc hper R E O hcut hne LC).S [] = Unit := rfl

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
