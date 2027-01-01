module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15Lemma1572ClauseOne
public import SymPlGH.Paper.Section15Lemma1572ClauseOneLeft
public import SymPlGH.Paper.Section15PiecesMirror
public import SymPlGH.Paper.Section15PiecesPtrLeftCell
public import SymPlGH.Paper.Section15Lemma1572CellTheta

/-!
# Lemma 15.72(v) at the cells: (15.leftright) from either end and the two closures of a piece

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`.

* `leftRightAt_of_counts`, `rightLeftAt_of_counts`: (15.leftright) at a piece from either end, from the two closures
  of the piece (Step 6) and the chart of the cut piece (Step 8) (Lemma 15.72(i) and its mirror);
* `hostDB_ne_zero_cell`, `ptrR_pieceProj_cell`, `ptrL_pieceProj_cell`: the residual dimension and the two closures of
  every piece of a cell;
* `pieceChart_counts_cell`: the chart of a cut piece at a cell, from the two summands of every active pair at one
  place and their signed reading;
* `leftRightAt_cell`, `rightLeftAt_cell`: (15.leftright) from either end at every piece of a cell.

Paper: Lemma 15.72(i), (v); Lemmas 15.69 and 15.71.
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

/-- **(15.leftright) at a piece from the counts** (Lemma 15.72(i), Steps 6 and 8): from the two partial traces of the
piece and, at every central projection `e ≤ sp′` with `eG ≠ 0`, an injective chart into the algebra of the cut piece
from a domain of dimension `r² tr L_e`. -/
theorem leftRightAt_of_counts
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (dd : ℂ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = dd • leftMulR (frobRegAlg Rs) (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) * (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) * (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) = dd • leftMulR (frobRegAlg Rs) (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hch : ∀ e, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        Rs O e →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e) →
      regAlgProd (frobRegAlg Rs) e (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 →
      ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
        (ch : Dm →ₗ[ℂ] Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ),
        Function.Injective ch ∧
        (∀ y, leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) * ch y = ch y ∧
          ch y * leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = ch y ∧
          ∀ z, ch y * numRight M xfer roots conj keep positive d lxfer hpc Rs z =
            numRight M xfer roots conj keep positive d lxfer hpc Rs z * ch y) ∧
        (Module.finrank ℂ Dm : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg Rs) e).trace) :
    LeftRightAt M xfer roots conj keep positive d lxfer hpc Rs O x := by
  intro e he hC hdiag hle hne
  obtain ⟨Dm, _, _, _, ch, hinj, hc, hd⟩ := hch e he hC hdiag hle hne
  exact lemma_15_72_i_of_counts M xfer roots conj keep positive d lxfer hpc Rs x
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _) he hle
    (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc Rs) dd hR hL ch hinj hc hd

/-- **(15.leftright) at a piece from the right end, from the counts** (the mirror of Lemma 15.72(i)). -/
theorem rightLeftAt_of_counts
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (dd : ℂ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = dd • leftMulR (frobRegAlg Rs) (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) * (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) * (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) = dd • leftMulR (frobRegAlg Rs) (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hch : ∀ f, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs f →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        Rs O f →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) f (T *ᵥ (frobRegAlg Rs).unit) = c • f) →
      regAlgProd (frobRegAlg Rs) f (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = f →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs f (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 →
      ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
        (ch : Dm →ₗ[ℂ] Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ),
        Function.Injective ch ∧
        (∀ y, rightCut M xfer roots conj keep positive d lxfer hpc Rs f (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) * ch y = ch y ∧
          ch y * rightCut M xfer roots conj keep positive d lxfer hpc Rs f (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = ch y ∧
          ∀ z, ch y * numLeft M xfer roots conj keep positive d lxfer hpc Rs z =
            numLeft M xfer roots conj keep positive d lxfer hpc Rs z * ch y) ∧
        (Module.finrank ℂ Dm : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg Rs) f).trace) :
    RightLeftAt M xfer roots conj keep positive d lxfer hpc Rs O x := by
  intro f hf hC hdiag hle hne
  obtain ⟨Dm, _, _, _, ch, hinj, hc, hd⟩ := hch f hf hC hdiag hle hne
  exact lemma_15_72_i_mirror_of_counts Rs x (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _)
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _) hf hle
    (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc Rs) dd hR hL ch hinj hc hd


end Family

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **The closure of every piece of a cell from the left is `d L_(sp)`** (Lemma 15.69, the right weight). -/
theorem ptrL_pieceProj_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort) :
    SymPlGH.Evaluation.Odd.Codes.ptrL (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc) * (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) * (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc))ᴴ) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) :=
  SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd L a hpc Rs x

include hper in
/-- **The chart of a cut piece at a cell** (Lemma 15.71, Step 8): at every central projection `e ≤ sp′` with
`eG ≠ 0`, an injective chart into the algebra of the cut piece from a domain of dimension `d² tr L_e`. -/
theorem pieceChart_counts_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (he : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
        Rs O e)
    (hdiag : (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := Yc.M) (xfer := Yc.xfer) (roots := Yc.roots) (conj := Yc.conj) (keep := Yc.keep)
          (positive := Yc.positive) (d := Yc.d.conjMirror) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) B))
            (Rs.carrierPass (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e))
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0) :
    ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
      (ch : Dm →ₗ[ℂ] Matrix (Fin k × strType q₀ [false, true]) (Fin k × strType q₀ [false, true]) ℂ),
      Function.Injective ch ∧
      (∀ y, leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) * ch y = ch y ∧ ch y * leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) = ch y ∧
        ∀ z, ch y * numRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs z = numRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs z * ch y) ∧
      (Module.finrank ℂ Dm : ℂ) = (Yc.hostDB : ℂ) ^ 2 * (leftMulR (frobRegAlg Rs) e).trace :=
  let K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e) :=
    SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs ⟨e, he, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
        Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (leftCut_e_ne_zero Yc hpc Rs hne)
  pieceChart_counts_cell_of_signedPairs Yc hper hpc Rs O x e he hC hdiag hle hne
    (cutSummand_places_cell Yc hper hpc Rs O x he hC K)
    (fun K' => chartPairSigned_cell Yc hper hpc Rs O x he hC K')

/-- The residual dimension of a cell is not zero. -/
theorem hostDB_ne_zero_cell : (Yc.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne'

/-- The closure of every piece of a cell from the right is `d L_(sp′)`, `d` the residual dimension (Lemma 15.69). -/
theorem ptrR_pieceProj_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) :
    ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR
      (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) =
        (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs)
          (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
            (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) :=
  fun x => SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd L a hpc Rs x

/-- **(15.leftright) from a left cut at every piece of a cell** (Lemma 15.72(i)). -/
theorem leftRightAt_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort) :
    LeftRightAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x :=
  leftRightAt_of_counts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x _
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x)
    (pieceChart_counts_cell Yc hper hpc Rs O x)

/-- **(15.leftright) from a right cut at every piece of a cell** (the mirror of Lemma 15.72(i)). -/
theorem rightLeftAt_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort) :
    RightLeftAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x :=
  rightLeftAt_of_leftRightAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (Yc.hostDB : ℂ) (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) x

end Cell

end SymPlGH.Paper.Section15Steps
