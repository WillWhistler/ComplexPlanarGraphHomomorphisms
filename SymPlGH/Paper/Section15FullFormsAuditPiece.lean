module

public import SymPlGH.Paper.Section15Lemma1571BlocksUnique
public import SymPlGH.Paper.Section15Lemma1571ClosedScalar
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsGen
public import SymPlGH.Paper.Section15PiecesLiftDualsCut
public import SymPlGH.Paper.Section15PiecesCalcAdjoint
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesLiftCrossWords

/-!
# Lemma 15.71 in full

**Lemma 15.71** (Step 8: the algebra of a piece) with all its clauses (`lemma_15_71_full_all`): at every cut `e` of
the statement, the lifts at all places cut by `e`, with the maps of the lifts, are a scalar calculus
(`CutScalarCalculus`: the identities, composites, products over `𝒩`, adjoints and passages are maps of the lifts,
the closed diagrams are scalars, the generating wire has cups with the two snake equations, and every word of lifts is
read through isometries in the words of the generating wire); and the clauses of `Lemma1571PrintedClosed`, the numbered
summands, and the unique ordered pair between which the cut piece lies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Calculus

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
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "KC" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LLk" => liftL M xfer roots conj keep positive d hpc k

/-- **The lifts at all places cut by `e`, with the maps of the lifts, are a scalar calculus**: the identities are
maps; the maps are closed under composition, under the product over `𝒩` and under adjoints; the passages of two words
of lifts are maps; the closed diagrams are scalars on `e`; the generating wire has a cup and a cap among the maps with
the two snake equations; and every word of lifts is read through isometries in the words of the generating wire, the
maps, products and passages read as those of the words of the generating wire. -/
def CutScalarCalculus (E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R) : Prop :=
  (∀ U, (KC E.e).idm U ∈ (KC E.e).maps U U) ∧
  (∀ {U U' U'' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Matrix (LLk U') (LLk U) ℂ)
      (h' : Matrix (LLk U'') (LLk U') ℂ), h ∈ (KC E.e).maps U U' → h' ∈ (KC E.e).maps U' U'' →
      h' * h ∈ (KC E.e).maps U U'') ∧
  (∀ {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Matrix (LLk U') (LLk U) ℂ)
      (h' : Matrix (LLk V') (LLk V) ℂ), h ∈ (KC E.e).maps U U' → h' ∈ (KC E.e).maps V V' →
      liftWordProd M xfer roots conj keep positive d lxfer hpc R h h' ∈ (KC E.e).maps (U ++ V) (U' ++ V')) ∧
  (∀ {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Matrix (LLk U') (LLk U) ℂ),
      h ∈ (KC E.e).maps U U' → hᴴ ∈ (KC E.e).maps U' U) ∧
  (∀ U V, (KC E.e).cross U V ∈ (KC E.e).maps (U ++ V) (V ++ U)) ∧
  (∀ h ∈ (KC E.e).maps [] [], ∃ c : ℂ, h = c • (KC E.e).idm []) ∧
  Nonempty (SignedCoordsAt.LiftDuals M xfer roots conj keep positive d lxfer hpc hper R E
    (genBundle M xfer roots conj keep positive d hpc)) ∧
  Nonempty (SignedCoordsAt.GenIsometries
    (SignedCoordsAt.liftPassages M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc))
    (SignedCoordsAt.liftPassages_naturalGen M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc)) (KC E.e))

include conj keep in
/-- **The scalar calculus at a cut** on which the closed diagrams of the lifts are scalars. -/
theorem cutScalarCalculus (E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (hdiag : ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R E.e) :
    CutScalarCalculus M xfer roots conj keep positive d lxfer hpc hper R E :=
  ⟨fun U => cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R E.e U,
    fun _ _ hh hh' => cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 hh hh',
    fun _ _ hh hh' => cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1
      E.central.1 E.alike hh hh',
    fun _ hh => cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R E.central.2.2 hh,
    fun U V => Submodule.subset_span ⟨_, isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper
      R U V, rfl⟩,
    cutLiftCalc_closedScalars_of_printed M xfer roots conj keep positive d lxfer hpc hper R hdiag,
    ⟨liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E⟩,
    ⟨SignedCoordsAt.genIsometries M xfer roots conj keep positive d lxfer hpc hper R E⟩⟩

end Calculus

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 1500000 in
/-- **Lemma 15.71 (Step 8: the algebra of a piece)** in full, at every cell, place, numbering and opening: at every
numbered central projection `e` of the statement (central, idempotent, self-adjoint, acting alike on both sides of
every lift, with the closed diagrams of the lifts scalars on it), the lifts cut by `e` with the maps of the lifts are a
scalar calculus; with the clauses of `Lemma1571PrintedClosed`, the numbered summands indexing the graded-simple
summands bijectively, and the unique ordered pair of numbers whose labels fix a nonzero cut piece. -/
theorem lemma_15_71_full_all :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Yc : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
      {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
        Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)),
      (∀ E : SignedCoordsAt.LiftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs,
        ClosedLiftDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
          (two_lt_two_pow hs) Rs E.e →
        CutScalarCalculus Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
          (two_lt_two_pow hs) Rs E) ∧
      type_of% (lemma_15_71_printed_full_blocks_and_unique C hs finite roots pair S Yc hpc Rs O) := by
  intro q P Rp D s C hs finite roots pair _ _ S Yc pc hpc Cs k Rs O
  exact ⟨fun E hdiag => cutScalarCalculus Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc (two_lt_two_pow hs) Rs E hdiag,
    lemma_15_71_printed_full_blocks_and_unique C hs finite roots pair S Yc hpc Rs O⟩

/-- **Lemma 15.71 (Step 8: the algebra of a piece).** The printed statement: `lemma_15_71_full_all`. -/
alias LocalCharts.chartgram := lemma_15_71_full_all

end SymPlGH.Paper.Section15Steps
