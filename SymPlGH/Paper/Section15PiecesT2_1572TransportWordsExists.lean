module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsReal
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable

/-!
# Lemma 15.75 (T2a): the transport along a string exists on every map of the lifts of words

* `wordDWPass_realisable`: the passage of a word of bundles through the doubled wire is realisable, letter by letter;
* `RealDatum.ofWord U`: the lift of a word with its passages at the wire `wordWC U`;
* `wordStrRule_exists`: **for every map `g` of the lifts of words (`IsWordLiftMap`) the transport along a string
  exists**: along a chain of cuts reached with the charts of the cut letters onto their algebras, the transport rule
  `R_{X′,T}(g ⊗ 1) = (1_T ⊗ n) R_{X,T}` on `e X^♮ ⊗_𝒩 T` has a solution `n` whose right multiplication is again a map
  of the lifts of words.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece* and *properties* (letter by letter, (L1));
(15.tpt), (15.tpt-rule), (15.actpass), (15.chartonto).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LsD" => KindCharts.legString (shoreKindCharts M) [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

include conj keep lxfer in
/-- **The passage of a word of bundles through the doubled wire is realisable**, letter by letter. -/
theorem wordDWPass_realisable : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    ((wordWC M xfer roots conj keep positive d hpc U).tensor LsD).Realisable
      ((LsD).tensor (wordWC M xfer roots conj keep positive d hpc U))
      (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
        (hpc := hpc) U)
  | [] => by
    have hL := legString_wire (M := M) C positive [false, true]
    have h := (WordChart.Realisable.unitLeft_symm hL).comp (WordChart.Realisable.unitRight C conj keep hL)
    refine h.of_eq ?_
    ext ⟨s, ⟨⟩⟩ ⟨⟨⟩, s'⟩
    simp [coordRelabel_apply, Matrix.mul_apply, wordDWPass]
  | B :: U => by
    have hL := legString_wire (M := M) C positive [false, true]
    have wB := bundleWC_wire M B
    have wU := wordWC_wire M xfer roots conj keep positive d hpc U
    have hB := bundleString_realisable M xfer roots conj keep positive d B lxfer [false, true]
    have hU := wordDWPass_realisable U
    have s2 := wB.tensor hU
    have s1 := hB.tensor wU
    have pre := WordChart.Realisable.assocR wB wU hL
    have mid := WordChart.Realisable.assocL wB hL wU
    have post := WordChart.Realisable.assocR hL wB wU
    have h := (((pre.comp s2).comp mid).comp s1).comp post
    refine h.of_eq ?_
    ext ⟨s, b, u⟩ ⟨⟨b', u'⟩, s'⟩
    simp [coordRelabel_apply, Matrix.mul_apply, dwTensorPass, wordDWPass, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
    all_goals (rw [Finset.sum_comm]; simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and])

/-- **The lift of a word of bundles with its passages, at the normalized charts of its bundles.** -/
def RealDatum.ofWord (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    RealDatum M xfer roots conj keep positive d lxfer hpc R where
  toLiftDatum := LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U
  W := wordWC M xfer roots conj keep positive d hpc U
  wire := wordWC_wire M xfer roots conj keep positive d hpc U
  strandReal := wordDWPass_realisable M xfer roots conj keep positive d lxfer hpc U

/-- **The transport along a string exists on every map of the lifts of words** (Lemma 15.75 (T2a), the proof,
letter by letter): for a map `g` of the lifts from `X^♮` to `X′^♮`, products over `𝒩` of the lifts of the words `U` and
`U′`, a central projection `e` and a chain of cuts reached from `e` along the string with the charts of the cut letters
onto their algebras and the closures `d L_{sp}` of the pieces from the left (`d ≠ 0`), the transport rule
`R_{X′,T}(g ⊗ 1) = (1_T ⊗ n) R_{X,T}` on `e X^♮ ⊗_𝒩 T` has a solution `n` whose right multiplication is a map of the
lifts of words. -/
theorem wordStrRule_exists {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (V₀) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : HonChain M xfer roots conj keep positive d lxfer hpc R xs e f) :
    ∃ n : wordL M xfer roots conj keep positive d hpc U' → wordL M xfer roots conj keep positive d hpc U → (Fin k → ℂ),
      DatumStrRule M xfer roots conj keep positive d lxfer hpc R (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U)
        (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U') xs g n e ∧
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n) := by
  set X := RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U
  set X' := RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U'
  obtain ⟨n, hn, hD, hR⟩ := datumStrRule_exists_hon (X := X.toLiftDatum) (X' := X'.toLiftDatum)
    (DatumRealisable hper X X') (fun x g _ hR => datumRealisable_transport hper X X' x hR)
    (fun g a hR => datumRealisable_smul hper X X' hR a) hdd hcl xs e f g
    (isDatumLiftMap_of_isWordLiftMap hper hg) hg.1 he hch
  exact ⟨n, hn, isWordLiftMap_of_isDatumLiftMap hper hR hD⟩

/-- **The transport of a map of the lifts of one bundle through one piece is a map of the lifts** (Lemma 15.75, *the
transport through one piece*): for a map `g` of the lifts, a central projection `e` with `eG = Gẽ`, `ẽ` below the right
end projection, the chart of the cut piece onto its algebra and the closure `d L_(sp)` of the piece from the left
(`d ≠ 0`), the transport rule through the piece has a solution `n` whose right multiplication is a map of the lifts. -/
theorem tpOnePiece_transportRel_isLiftMap_ofDatum (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    ∃ n : B'.L → B.L → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n ∧
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n) := by
  set X := RealDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B
  set X' := RealDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B'
  obtain ⟨n, hn, hT, hD⟩ := datum_onePiece_transportRel_isDatumLiftMap (X := X.toLiftDatum) (X' := X'.toLiftDatum) x
    (IsDatumLiftMap.ofBundle hper hg) he he' he'sp hee hon hdd hL
  have hR : DatumRealisable hper X X' (rightMulMat (frobRegAlg R) n) := by
    rw [hT]
    exact datumRealisable_smul hper X X' (datumRealisable_transport hper X X' x hg.1) _
  exact ⟨n, hn, hR, hD.left, hD.right, hD.passed⟩

end SymPlGH.Paper.Section15Steps
