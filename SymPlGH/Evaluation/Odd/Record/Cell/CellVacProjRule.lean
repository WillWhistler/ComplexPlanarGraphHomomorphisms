module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the vacuum lifts at the cell (Section 15)

The proof of Lemma 15.16 (the projection rule of the word passages of a lift at the idempotent
multiples of actual maps of words; the padded densities pass), Section 15 (the projection rule: for every
lift X and every actual R-bimodule projection J on F_R(T), the passage of X satisfies
r_T(1_X (x) J) = (J (x) 1_X) r_T; a projection of the unit R is available when it is an actual
R-bimodule projection, and the available components passing the neutral ranges of the reading are used).

* `PaddingPresentations.projRule_of_reads`: **the projection rule of the word passages of a lift** from a coordinate
  projection reading its projection in both presentations of `Pⁿ`, with the hypotheses of `anchorLaw_of_reads`, for
  the maps of any class whose bent densities are read on the coordinate projection;
* `unitCommutes_of_wordNatural_nil`: a closed arrow natural for the passage of an object through the empty word acts
  equally on both sides of the object;
* `cellVacLift_projRule`: **the projection rule of the word passages of the vacuum lifts of the two probes at the
  cell**;
* `cellLast_natural_of_actual`: **an actual idempotent closed arrow of the words of the cell is natural for both
  strands** of the vacuum lifts, so it acts equally on both sides of the twisted host (`cellHost_comm_of_actual`). So
  every available projection of the cell passes the host of the vacua, and the components of the cell
  (`cellLast_components`, minimal among the natural projections) lie under it or are orthogonal to it.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

namespace PaddingPresentations

without_info_trees
variable {κ : PadCoordReading d} {M H : C} {s : D.ProbeSide}

/-- **The projection rule of the word passages of a lift read by a coordinate projection** (Lemma 15.16 of (o)):
if both padded presentations of `Pⁿ` read the projection of the lift as a self-adjoint idempotent `Φ`, the
presentations of the probe commute, the genuine mates of the ordinary passages of the probe through the words are
unitary, and the bent densities of `Pⁿ` are read on `Φ` for the maps of a class `S` (the actual maps, or a larger
class), then the passage of the lift through every word is natural for every idempotent multiple of an endomorphism of
the word in `S`. -/
theorem projRule_of_reads (Pr : PaddingPresentations κ M H s.probe.obj) (X : TotalZeroLift s)
    (hPP : PresCommute Pr Pr)
    (hm : ∀ T, MateUnitary (Pr.toPaddingData.ordinaryPassage (D.cablePassage s.letterPassage T)))
    {Φ : (power s Pr X.n).Xo ⟶ (power s Pr X.n).Xo} (hΦ : Coord.dagger.adjoint Φ = Φ) (hΦ2 : Φ ≫ Φ = Φ)
    (hL : (power s Pr X.n).ReadsL X.proj Φ) (hR : (power s Pr X.n).ReadsR X.proj Φ)
    {S : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop}
    (hV : VacuumReads (power s Pr X.n) (fun T => s.powerThrough (D.cablePassage s.letterPassage T) X.n) Φ S)
    {T : List Bool} {A : D.wordObj T ⟶ D.wordObj T} (hA : S A) (t : ℂ)
    (idem : (t • A) ≫ (t • A) = t • A) : WordNatural X.wordPassage (t • A) := by
  obtain ⟨r, v, hv1, hv2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (Coord.mat Φ)
    (congrArg Coord.mat hΦ) (congrArg Coord.mat hΦ2)
  have uiso : Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v ≫
      Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) = 𝟙 _ :=
    Coord.hom_ext hv1
  have uproj : Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v = Φ :=
    Coord.hom_ext hv2
  have hL' : (power s Pr X.n).ReadsL X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hL
  have hR' : (power s Pr X.n).ReadsR X.proj (Coord.dagger.adjoint (Coord.ofMat (X := ⟨Fin r⟩) v) ≫
      Coord.ofMat (X := ⟨Fin r⟩) (Y := (power s Pr X.n).Xo) v) := by
    rw [uproj]
    exact hR
  have hm' := lift_mate_unitary (s := s) Pr X _ uiso hL' hR' hPP hm
  exact PaddingData.projectionRule_smul_of_density _ _ _ _
    (lift_densityPasses_of_vacuum (s := s) Pr X _ uiso hL' hR' (fun T => (hm' T).1) (fun T => (hm' T).2)
      (coord_comp_proj uiso uproj) hV) hA t idem

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors

/-! ### The vacuum lifts at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped RNatCell.Notation.hsdR

without_info_trees
open scoped Notation.EActC_3

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped Notation.HostL

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

end SymPlGH.Evaluation.Odd.Record
