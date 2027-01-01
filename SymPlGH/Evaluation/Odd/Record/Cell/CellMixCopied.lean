module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLift
public import SymPlGH.Evaluation.Odd.Fine.PairReadCopied
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The copied point passes the readings of the host of the cell (Section 15)

Lemma 15.16 (for every right position `k`, `z^R_k P = P z^R_k`; for every left position `i`,
`l := z^L_i` satisfies `l P = P l`; `z^L_k Q = Q z^L_k` for every left position `k`; the
old positions survive), Lemma 15.17.

The shore packages of the cell are those of the family of the support pair at the two slots of the cell, reindexed to
one position on each side (`ShorePackages.reindex`, "no package depends on the positions"). So the shores of the
family at those slots, with all the positions, give Lemma 15.16 for the probes of the cell at every slot:

* `cellRightPosW`, `cellLeftPosW`: the positions `z_i` of the copied points at every slot, on the words of the cell with
  the projection letters; `cellRightPosW_P`, `cellRightPosW_Q`, `cellLeftPosW_P`, `cellLeftPosW_Q`: each acts equally on
  both sides of the two probes;
* `cellPosW_lift`, `cellPosW_natural`, `cellHost_posComm`: a closed arrow acting equally on both sides of the two probes
  does so on the letters of the vacuum lifts, is natural for their strands, and acts equally on both sides of the
  twisted host;
* `extHom_comp_lact`, `extHom_comp_ract`, `realize_comp_lact`, `realize_comp_ract`: a map followed by an action of a
  closed arrow, transported to the base words;
* `cellLastRead_copied`: **the copied point passes the reading at the cell of a map into the host**: the block
  `B_{x,x₀}` of the passage of the code of the copied point `x₀` through the base word of the host vanishes on the
  reading for every other point `x` (`Fine.PairReads.copied_sum`, the fibres over the pairs of outer points separated
  by `cellLastRead_left` at the point states).

At a cell of a support pair (`RNatCell`): `copiedPt`, `cellPosA` and `host_posComm`; `pairReadAll_copied`; and
`centre_copied`: on the reading of the centre projection at every point pair, the block of the passage at the copied
point is the identity.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### A map followed by an action of a closed arrow, transported to the base words -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀}

/-- **A closed arrow transported to the base words** is the same arrow. -/
theorem extHom_unitHom (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    (p : 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)) ⟶ 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B))) :
    (ReadWords.extHom j p : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀)) =
      (InducedCategory.homMk p.hom : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀)) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _) ≫ p.hom ≫ 𝟙 _ = p.hom
  rw [(BimCat.bimMonoidalDagger (F := Fr)).adjoint_id, Category.id_comp, Category.comp_id]

/-- **The transport of a map followed by the left action of a closed arrow** is the transport followed by the left
action of its transport. -/
theorem extHom_comp_lact (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    (p : 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)) ⟶ 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⟶ w) :
    ReadWords.extHom j (g ≫ lact p w) =
      ReadWords.extHom j g ≫ lact (ReadWords.extHom j p : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀))
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      (g.hom ≫ lact p.hom (Words.real (ReadWords.extRead act₀ B) w)) ≫ ReadWords.extJ j w =
    ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ g.hom ≫ ReadWords.extJ j w) ≫
      lact ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _) ≫ p.hom ≫ 𝟙 _)
        (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w))
  rw [(BimCat.bimMonoidalDagger (F := Fr)).adjoint_id, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [lact_natural p.hom (ReadWords.extJ j w)]

/-- **The transport of a map followed by the right action of a closed arrow** is the transport followed by the right
action of its transport. -/
theorem extHom_comp_ract (j : ∀ a, B a ⟶ Words.real read₀ (β a))
    (p : 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)) ⟶ 𝟙_ (ReadWords.Words (ReadWords.extRead act₀ B)))
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (g : u ⟶ w) :
    ReadWords.extHom j (g ≫ ract p w) =
      ReadWords.extHom j g ≫ ract (ReadWords.extHom j p : 𝟙_ (ReadWords.Words read₀) ⟶ 𝟙_ (ReadWords.Words read₀))
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫
      (g.hom ≫ ract p.hom (Words.real (ReadWords.extRead act₀ B) w)) ≫ ReadWords.extJ j w =
    ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (ReadWords.extJ j u) ≫ g.hom ≫ ReadWords.extJ j w) ≫
      ract ((BimCat.bimMonoidalDagger (F := Fr)).adjoint (𝟙 _) ≫ p.hom ≫ 𝟙 _)
        (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w))
  rw [(BimCat.bimMonoidalDagger (F := Fr)).adjoint_id, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [ract_natural p.hom (ReadWords.extJ j w)]

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of a map followed by the left action of a closed arrow** is the realization followed by the left
action on the realization word. -/
theorem realize_comp_lact {U W : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj W) (z : 𝟙_ C ⟶ 𝟙_ C) :
    A.realize (g ≫ lact z (aread A.obj W)) = A.realize g ≫ lact z (D.wordObj (A.rword W)) := by
  unfold Realized.realize
  simp only [Category.assoc]
  rw [lact_natural z (A.rincl W)]

/-- **The realization of a map followed by the right action of a closed arrow** is the realization followed by the
right action on the realization word. -/
theorem realize_comp_ract {U W : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj W) (z : 𝟙_ C ⟶ 𝟙_ C) :
    A.realize (g ≫ ract z (aread A.obj W)) = A.realize g ≫ ract z (D.wordObj (A.rword W)) := by
  unfold Realized.realize
  simp only [Category.assoc]
  rw [ract_natural z (A.rincl W)]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-! ### The positions of every slot on the probes and the host of the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Copied

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The copied point of the outer code of sort `s`**: the reference class of its chart. -/
abbrev copiedPt (S : ChargedSupportInputs D period pair) : ∀ s : Bool, S.outer.X s
  | false => S.charts.left.referenceClass
  | true => S.charts.right.referenceClass

end Copied

section Cell


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PRC

without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.EActC

without_info_trees
open scoped RNatCell.Notation.Rng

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
open scoped RNatCell.Notation.LObj_2

without_info_trees
open scoped RNatCell.Notation.Alph

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Strand" => Detectors.Alpha.liftStrand (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped RNatCell.Notation.YB_3

without_info_trees
open scoped RNatCell.Notation.CBase

without_info_trees
open scoped RNatCell.Notation.CR

without_info_trees
open scoped RNatCell.Notation.PB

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

/-- **The shore of the family at the right slot of the cell, with all the positions** (Lemma 15.16). -/
abbrev cellFamShoreL :=
  (M.toPair.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).toShoreData
    (M.toPair.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))

/-- **The mirror shore of the family at the left slot of the cell, with all the positions** (Lemma 15.16), read on `W`
along the source identification. -/
abbrev cellFamShoreR :=
  BimCat.shoreDataT (M.toPair.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))
    (M.toPair.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))
    (M.toPair.srcWire O hV hp pR1 pL1) (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed

/-- **The position of the copied point of `O_R` at a slot of sort `true`**, on the words of the cell with the
projection letters. -/
abbrev cellRightPosW (k : Fin (M.outerFamily.slotCount O.sort true)) :=
  ReadWords.inlHom (B' := PRC) ((Pre).toShores.hmU (M.toPair.rightPosS O hV k))

/-- **The position of the copied point of `O_L` at a slot of sort `false`**, on the words of the cell with the
projection letters. -/
abbrev cellLeftPosW (l : Fin (M.outerFamily.slotCount O.sort false)) :=
  ReadWords.inlHom (B' := PRC) ((Pre).toShores.hmU (M.toPair.leftPosS O hV l))

/-- **(for Lemma 15.17) at every slot**: every right position acts equally on both sides of the
descended probe of the cell. -/
theorem cellRightPosW_P (k : Fin (M.outerFamily.slotCount O.sort true)) :
    UnitCommutes (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ k)
      (ExtC).P.obj := by
  apply ReadWords.unitCommutes_inl
  have h := (cellFamShoreL M O hV hp pDL pAR pL1 pLv pAL r₀).opp_commute k
  unfold UnitCommutes at *
  ext
  exact h

/-- **(for Lemma 15.17) at every slot**: every left position acts equally on both sides of the
descended probe of the cell. -/
theorem cellLeftPosW_P (l : Fin (M.outerFamily.slotCount O.sort false)) :
    UnitCommutes (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ l)
      (ExtC).P.obj := by
  apply ReadWords.unitCommutes_inl
  have h := (cellFamShoreL M O hV hp pDL pAR pL1 pLv pAL r₀).own_commute l
  unfold UnitCommutes at *
  ext
  exact h

/-- **(for Lemma 15.17) at every slot**: every right position acts equally on both sides of the
mirror probe of the cell. -/
theorem cellRightPosW_Q (k : Fin (M.outerFamily.slotCount O.sort true)) :
    UnitCommutes (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ k)
      (ExtC).Q.obj := by
  apply ReadWords.unitCommutes_inl
  have h := (cellFamShoreR M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).own_commute k
  unfold UnitCommutes at *
  ext
  exact h

/-- **(for Lemma 15.17) at every slot**: every left position acts equally on both sides of the
mirror probe of the cell. -/
theorem cellLeftPosW_Q (l : Fin (M.outerFamily.slotCount O.sort false)) :
    UnitCommutes (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ l)
      (ExtC).Q.obj := by
  apply ReadWords.unitCommutes_inl
  have h := (cellFamShoreR M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).opp_commute l
  unfold UnitCommutes at *
  ext
  exact h

/-- **A closed arrow acting equally on both sides of the two probes does so on the letter of each vacuum lift.** -/
theorem cellPosW_lift (z : 𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots C finite) (Pre).toShores.read)) ⟶
      𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots C finite) (Pre).toShores.read)))
    (hP : UnitCommutes z (ExtC).P.obj) (hQ : UnitCommutes z (ExtC).Q.obj) (p : Bool) :
    UnitCommutes z ((Lifts) p).range :=
  Detectors.Alpha.unitCommutes_of_isometry _
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw p)
    (by cases p; exacts [hP, hQ])

/-- **A closed arrow acting equally on both sides of the two probes is natural for the strands of the vacuum lifts.** -/
theorem cellPosW_natural (z : 𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots C finite) (Pre).toShores.read)) ⟶
      𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots C finite) (Pre).toShores.read)))
    (hP : UnitCommutes z (ExtC).P.obj) (hQ : UnitCommutes z (ExtC).Q.obj) (p : Bool) :
    (Strand p).Natural
      (InducedCategory.homMk z : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) :=
  Detectors.Alpha.liftStrand_natural_of_comm (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw z
    (cellPosW_lift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw z hP hQ) p

/-- **A closed arrow acting equally on both sides of the two probes acts equally on both sides of the twisted host**
(for Lemma 15.17). -/
theorem cellHost_posComm (z : 𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots C finite) (Pre).toShores.read)) ⟶
      𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots C finite) (Pre).toShores.read)))
    (hP : UnitCommutes z (ExtC).P.obj) (hQ : UnitCommutes z (ExtC).Q.obj) :
    lact (InducedCategory.homMk z : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj)))
        (HostN).obj =
      ract (InducedCategory.homMk z : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj)))
        (HostN).obj :=
  Detectors.Alpha.liftHost_lact_eq_ract (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw (Vac) symm
    (cellPosW_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      z hP hQ)

include M in
/-- The copied points are carried by the point flips. -/
theorem copiedPt_flips : ∀ s : Bool, S.outer.PointFlips s (copiedPt S s)
  | false => M.flipsL
  | true => M.flipsR

/-- The left position at a slot is the central unit of the position of the copied point there. -/
theorem cellLeftPosW_hom (l : Fin (S.outer.slotCount O.sort false)) :
    (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ l).hom =
      BimCat.centralUnit (O.cornerPos hV (copiedPt S false) (S.outer.slotAt O.sort false l))
        (O.cornerPos_central hV (copiedPt_flips M false) (S.outer.slotAt O.sort false l)) := by
  show (ReadWords.realIso _ _ Word.empty).hom ≫ ((Pre).toShores.hmU (M.toPair.leftPosS O hV l)).hom ≫
    (ReadWords.realIso _ _ Word.empty).inv = _
  rw [ReadWords.realIso_empty_hom, ReadWords.realIso_empty_inv]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The right position at a slot is the central unit of the position of the copied point there. -/
theorem cellRightPosW_hom (k : Fin (S.outer.slotCount O.sort true)) :
    (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ k).hom =
      BimCat.centralUnit (O.cornerPos hV (copiedPt S true) (S.outer.slotAt O.sort true k))
        (O.cornerPos_central hV (copiedPt_flips M true) (S.outer.slotAt O.sort true k)) := by
  show (ReadWords.realIso _ _ Word.empty).hom ≫ ((Pre).toShores.hmU (M.toPair.rightPosS O hV k)).hom ≫
    (ReadWords.realIso _ _ Word.empty).inv = _
  rw [ReadWords.realIso_empty_hom, ReadWords.realIso_empty_inv]
  exact (Category.id_comp _).trans (Category.comp_id _)

end Cell

/-! ### At the cell of a support pair -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes


without_info_trees
open scoped Notation.PBY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.CentreY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The position of the copied point of the outer code `s` at its slot `j`**, as a closed arrow of the words over the
alphabet of the cell. -/
def cellPosA : ∀ s : Bool, Fin (S.outer.slotCount Y.O.sort s) →
    (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
  | false, l => InducedCategory.homMk (cellLeftPosW Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotR l)
  | true, k => InducedCategory.homMk (cellRightPosW Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotR k)

/-- **Every position of a copied point acts equally on both sides of the host** (for Lemma 15.17). -/
theorem host_posComm (s : Bool) (j : Fin (S.outer.slotCount Y.O.sort s)) :
    lact (cellPosA Y s j) (HostY).obj = ract (cellPosA Y s j) (HostY).obj := by
  cases s
  · exact cellHost_posComm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm _
      (cellLeftPosW_P Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j)
      (cellLeftPosW_Q Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j)
  · exact cellHost_posComm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm _
      (cellRightPosW_P Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j)
      (cellRightPosW_Q Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
