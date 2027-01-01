module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCentre
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostFaithful
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block units of the uncut host of the cell (Lemmas 15.16 and 15.17)

Lemma 15.17 (the block units `p_i` are orthogonal central idempotents of squared norm `d_B`,
so `p_i p_j = [i = j] p_i` becomes the coordinate COPY of the vectors `p_i / d_B^(1/2)`, with unit the sum of the
`p_i / d_B^(1/2)`; the blocks live on one common unit component; a vector that `B` passes literally and
that commutes with `B`), Lemma 15.16 (the components of the unit).

For two vacua of lifts with the components of the identity (`LiftCentres` at `e = 1`):

* each component acts equally on both sides of the host (`LiftCentres.host_lact_eq_ract`), so its action is literal
  (`RangeCentre.isLiteral_lact`), and every literal unit of the whole host lies on exactly one component
  (`LiftCentres.exists_comp`, `LiftCentres.literalComp`);
* with the block facts of the literal units on their components and the Gram of the unit, the components with the
  literal units form `RangeCentre.ComponentData` (`LiftCentres.componentData`).

At the cell of the last pair of slots: the literal units of the uncut host (`cellLiteralUnits`), their components
(`cellLiteralComp`; the components sum to the identity, `cellCentresOne_sum`; the unit has the scalar Gram
`cellHost_unit_gram`), and, given the block facts on the components (`d_B o_j` norms and the cut centre projection,
from `RangeCentre.blockCut_of_closures_at` on each component), **the block units of the cell host**
(`cellBlockUnits : (cellHostRange …).BlockUnits (Fin _) 1`), the labelled sums of the literal units over the
components, complete (`cellBlockUnits_complete`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}

namespace LiftCentres

without_info_trees
variable (L : LiftCentres real ru X hru fix hut law V symm (𝟙 _))

/-- **A component acts equally on both sides of the host**: it is natural for both strands, so it acts equally on
both sides of each vacuum (`lact_eq_ract`), hence of their tensor product. -/
theorem host_lact_eq_ract (j : Fin L.k) :
    lact (L.o j) (liftHost real ru X hru fix hut law V symm).obj =
      ract (L.o j) (liftHost real ru X hru fix hut law V symm).obj := by
  have hA : ∀ p, lact (L.o j) (V p).alg.obj = ract (L.o j) (V p).alg.obj := fun p =>
    lact_eq_ract (L.o j) (fun Y => (liftStrand real ru X hru fix hut law p).pass Y) (L.natural j p)
      ((liftStrand real ru X hru fix hut law p).unit)
  exact Fine.unitCommutes_tensor (hA true) (hA false)

/-- A component is nonzero: it acts nonzero on the vacua. -/
theorem o_ne_zero (j : Fin L.k) : L.o j ≠ 0 := by
  intro h
  apply L.vacua j true
  rw [h]
  simp [lact]

without_info_trees

variable {L} {n : ℕ} (U : L.wholeRange.LiteralUnits n)

/-- **Every literal unit lies on a component** when the components sum to the identity: a literal unit is `0` or
fixed on each component (`LiteralUnits.comp_eq_or`), and it is not killed by all of them. -/
theorem exists_comp (hsum : 𝟙 _ = ∑ j, L.o j) (i : Fin n) : ∃ j, L.o j ≫ U.p i = U.p i := by
  by_contra hne
  simp only [not_exists] at hne
  have h0 : ∀ j, L.o j ≫ U.p i = 0 := fun j =>
    (U.comp_eq_or (he := rfl) i (L.proj j).idem (L.proj j).sa
      (RangeCentre.isLiteral_lact rfl (L.host_lact_eq_ract j))).resolve_right (hne j)
  apply U.ne_zero i
  rw [← Category.id_comp (U.p i), hsum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ => h0 j

/-- **The component of a literal unit.** -/
def literalComp (hsum : 𝟙 _ = ∑ j, L.o j) (i : Fin n) : Fin L.k := (exists_comp U hsum i).choose
/-- The literal component of a block unit fixes it. -/
theorem literalComp_spec (hsum : 𝟙 _ = ∑ j, L.o j) (i : Fin n) : L.o (literalComp U hsum i) ≫ U.p i = U.p i :=
  (exists_comp U hsum i).choose_spec

/-- **The components with the literal units on them**, given the block facts of the units on their components and
the Gram of the unit. -/
def componentData (hsum : 𝟙 _ = ∑ j, L.o j) (gram : ℂ)
    (hgram : L.wholeRange.unit ≫ (AWords.dagger d (lobj X)).adjoint L.wholeRange.unit = gram • 𝟙 _)
    (hnorm : ∀ i, U.p i ≫ (AWords.dagger d (lobj X)).adjoint L.wholeRange.unit =
      (L.wholeRange.dB : ℂ) • L.o (literalComp U hsum i))
    (hcentre : ∀ i, sepMorW (AWords.dagger d (lobj X)) L.wholeRange.mul L.wholeRange.unit L.wholeRange.self ≫
      stateLMul L.wholeRange.mul (U.p i) = ((L.wholeRange.dB : ℂ))⁻¹ •
        ((AWords.dagger d (lobj X)).adjoint (U.p i) ≫ U.p i)) :
    RangeCentre.ComponentData L.wholeRange L.k U where
  o := L.o
  o_idem j := (L.proj j).idem
  o_adj j := (L.proj j).sa
  o_orth := L.orth
  o_sum := hsum.symm
  o_ne := L.o_ne_zero
  comp := literalComp U hsum
  comp_p := literalComp_spec U hsum
  norm := hnorm
  centre := hcentre
  gram := gram
  unit_gram := hgram


end LiftCentres

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell of the last pair of slots -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.Evaluation.Symmetric (sepMorW)


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.Corec

without_info_trees
open scoped RNatCell.Notation.EDagC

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
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.BraidedN

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped RNatCell.Notation.CentresOne

without_info_trees
open scoped RNatCell.Notation.HostR

without_info_trees
open scoped RNatCell.Notation.LitU

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LitComp" => cellLiteralComp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw vacLaw symm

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

/-- **The literal units of the uncut host of the cell**, with the row states and the finite dimension of the words. -/
noncomputable def cellLiteralUnits : (HostR).LiteralUnits ((HostR).literalCount rfl
    (Detectors.Alpha.AWords.rowState (LObj) (fun Y => ReadWords.wordRows _ Y) (HostN).obj)
    (fin := Detectors.Alpha.AWords.finiteDimensional (LObj) (fun Y Z => ReadWords.word_finiteDimensional _ Y Z) _ _)) :=
  (HostR).literalUnits rfl (Detectors.Alpha.AWords.rowState (LObj) (fun Y => ReadWords.wordRows _ Y) (HostN).obj)
    (fin := Detectors.Alpha.AWords.finiteDimensional (LObj) (fun Y Z => ReadWords.word_finiteDimensional _ Y Z) _ _)

/-- **The components of the identity of the cell sum to the identity** (faithfulness of the host). -/
theorem cellCentresOne_sum : 𝟙 _ = ∑ j, (CentresOne).o j :=
  cellHost_eq_sum_of_lact M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw vacLaw symm Finset.univ _ (CentresOne).o (CentresOne).cover

/-- **The component of a literal unit of the cell host.** -/
noncomputable def cellLiteralComp :=
  Detectors.Alpha.LiftCentres.literalComp (cellLiteralUnits M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm) (cellCentresOne_sum M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)

/-- **The block facts of the literal units of the cell host on their components** (Lemma 15.17, on one common unit
component): the norm `p_i η^* = d_B o_(c i)` and the cut centre projection `Z L(p_i) = d_B⁻¹ p_i^* p_i`. -/
structure CellBlockFacts : Prop where
  norm : ∀ i, (LitU).p i ≫ (AW).adjoint (HostR).unit = ((HostR).dB : ℂ) • (CentresOne).o (LitComp i)
  centre : ∀ i, sepMorW (AW) (HostR).mul (HostR).unit (HostR).self ≫ stateLMul (HostR).mul ((LitU).p i) =
    (((HostR).dB : ℂ))⁻¹ • ((AW).adjoint ((LitU).p i) ≫ (LitU).p i)

end SymPlGH.Evaluation.Odd.Record
