module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBridge
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellVacua
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The one-letter vacuum lifts of all the shores of a support pair (Section 15)

Lemma 15.16 (for a pure word `B` in `D_L` and `D_L^v` and a total-zero projection `P_B`, the
vacuum projection when `B` is one letter, `X` is the lift of `P_B B`; `P_B` passes the S-host
and the seed cables, so in the representative of the chain it induces a projection by acting on the probe in the
middle; the vacua of the two probes).

At the matrices `M : ShoreMatrices`, a `FineCodeData` `d` with both charts of `M`, on a joint old opening, over the
actual class `pairAct` of the joint opening of the two shores, on the chain datum of a cell `c₀` with the projection
letters (`famExt`):

* `famProbeVac`: **the vacuum of the probe of every shore**, the descent of the cut opened vacuum `F(P₀)` of `D_L` at
  the left shores and of `D_R` at the mirror shores (`probeVac`); it is idempotent and self-adjoint
  (`famProbeVac_idem`, `famProbeVac_adjoint`), a supported actual map (`famProbeVac_actual`), and natural for the chain
  of its shore and for the genuine mate of the chain (`famProbeVac_chain`, `famProbeVac_mate`);
* `famVacE`: the vacuum read on the words with the projection letters, natural for the passages of the probe side of
  its shore through `W` and `Wᵛ` (`famVacE_toW`, `famVacE_toWd`);
* `famVacLift`: **the one-letter vacuum lift at every shore**, the range of the vacuum on the first power of the probe,
  split by its projection letter: a total-zero lift of length `1` (`famVacLift_n`, `famVacLift_proj`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- A map natural for two passages of words in `L` is natural for their images on the words in `L ⊕ Ξ`. -/
theorem objNatural_inl {X Y Z : Words B} {p : Passage (dagger B d) X Z} {q : Passage (dagger B d) Y Z} {f : X ⟶ Y}
    (h : ObjNatural p q f) : ObjNatural (passageInl (B' := B') p) (passageInl q) (inlHom f) := by
  unfold ObjNatural at h ⊢
  have h' := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight] at h'
  exact h'

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (d : FineCodeData M.X S.charts.right S.charts.left)

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
local notation "FAct" => famAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

without_info_trees
open scoped Notation.EAct

without_info_trees
open scoped Notation.EDag

/-! ### The vacuum of the probe of every shore -/

/-- **The vacuum of the probe of every shore of the family** (Lemma 15.16): the descent of the cut opened
vacuum `F(P₀)`, of `D_L` at the left shores and of `D_R` at the mirror shores. -/
abbrev famProbeVac : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, (Fm).toShores.read (.P k) ⟶ (Fm).toShores.read (.P k)
  | .inl j => M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)
  | .inr l => M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)

without_info_trees
set_option hygiene false in
local notation "Vac" => famProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d

/-- The vacuum of the probe of every shore is idempotent. -/
theorem famProbeVac_idem : ∀ k, (Vac) k ≫ (Vac) k = (Vac) k
  | .inl _ => M.leftSide.probeVac_idem (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _
  | .inr _ => M.rightSide.probeVac_idem (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _

/-- The vacuum of the probe of every shore is self-adjoint. -/
theorem famProbeVac_adjoint : ∀ k, BimCat.adj ((Vac) k) = (Vac) k
  | .inl _ => M.leftSide.probeVac_adjoint (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _
  | .inr _ => M.rightSide.probeVac_adjoint (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _

/-- **The vacuum of the probe of every shore is natural for the chain of the shore** (Lemma 15.16:
`P_B` passes the S-host
and the seed cables). -/
theorem famProbeVac_chain : ∀ k, ((Vac) k ▷ (Fm).toShores.Wi.W) ≫ ((Fm).toShores.sh k).S.chainPassage.map =
    ((Fm).toShores.sh k).S.chainPassage.map ≫ ((Fm).toShores.Wi.W ◁ (Vac) k)
  | .inl j => ShoreData.chain_descend ((Fm).toShores.sh (.inl j)).S
      (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _)
  | .inr l => ShoreData.chain_descend ((Fm).toShores.sh (.inr l)).S
      (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _)

/-- **The vacuum of the probe of every shore is natural for the genuine mate of the chain of the shore.** -/
theorem famProbeVac_mate : ∀ k, ((Vac) k ▷ (Fm).toShores.Wi.Wd) ≫ ((Fm).toShores.sh k).S.matePassage.map =
    ((Fm).toShores.sh k).S.matePassage.map ≫ ((Fm).toShores.Wi.Wd ◁ (Vac) k)
  | .inl j => ShoreData.mate_descend ((Fm).toShores.sh (.inl j)).S
      (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _)
  | .inr l => ShoreData.mate_descend ((Fm).toShores.sh (.inr l)).S
      (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _)

set_option maxHeartbeats 600000 in
/-- **The vacuum of the probe of every shore is a supported actual map** (Lemma 15.16,
the contraction rule for one letter): the descent of the cut opened vacuum, the opened vacuum being a member of the
fine palette. -/
theorem famProbeVac_actual : ∀ k,
    (InducedCategory.homMk ((Vac) k) :
      @Quiver.Hom (ReadWords.Words (Fm).toShores.read) _ (.letter (.P k)) (.letter (.P k))) ∈ (FAct).actual
  | .inl j => by
    have hg : (InducedCategory.homMk
        (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true j)) :
        @Quiver.Hom (ReadWords.Words (Fm).toShores.read) _ (.letter (.D (.inl j))) (.letter (.D (.inl j)))) ∈
          (FAct).actual :=
      mem_rangeLetterAct_of_transport _
        (((famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).j_d.comp
          (((jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
            pRv pDR positive conj keep roots).rangeActual_vacOpenL d).comp
            (famLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).j_d.adjoint)).congr
          rfl)
    exact mem_rangeLetterAct_of_transport _ (transport_mem_of_rangeLetterAct
      (EndAlgebra.FrobeniusProbe.descend_actual (FAct)
        (famLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).c
        (famLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).ev
        (famLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw j).ι hg))
  | .inr l => by
    have hg : (InducedCategory.homMk
        (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false l)) :
        @Quiver.Hom (ReadWords.Words (Fm).toShores.read) _ (.letter (.D (.inr l))) (.letter (.D (.inr l)))) ∈
          (FAct).actual :=
      mem_rangeLetterAct_of_transport _
        (((famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).j_d.comp
          (((jointBase_jointAct M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
            pRv pDR positive conj keep roots).rangeActual_vacOpenR d).comp
            (famRight M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).j_d.adjoint)).congr
          rfl)
    exact mem_rangeLetterAct_of_transport _ (transport_mem_of_rangeLetterAct
      (EndAlgebra.FrobeniusProbe.descend_actual (FAct)
        (famRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).c
        (famRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).ev
        (famRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw l).ι hg))

/-- The vacuum of the probe of a shore as a map of the words of the family. -/
abbrev famProbeVacW (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    @Quiver.Hom (ReadWords.Words (Fm).toShores.read) _ (.letter (.P k)) (.letter (.P k)) :=
  InducedCategory.homMk ((Vac) k)

without_info_trees
set_option hygiene false in
local notation "VacW" => famProbeVacW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d

/-! ### The vacuum on the words with the projection letters -/

without_info_trees
variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
open scoped Notation.Sides

/-- **The vacuum of the probe of a shore on the words with the projection letters**: the image of the vacuum read in
the words of the family. -/
abbrev famVacE : ∀ k : Fin (Fm).hR ⊕ Fin (Fm).hL, ((Sides) k).probe.obj ⟶ ((Sides) k).probe.obj
  | .inl j => ReadWords.inlHom (B' := ReadWords.projRead (act₀ := Act)) ((VacW) (.inl j))
  | .inr l => ReadWords.inlHom (B' := ReadWords.projRead (act₀ := Act)) ((VacW) (.inr l))

without_info_trees
open scoped Notation.VacE

/-- The vacuum on the words with the projection letters is a supported actual map. -/
theorem famVacE_actual : ∀ k, (VacE) k ∈ (EAct).actual
  | .inl j => ReadWords.extAct_inl _ _ _ _ _ _
      (famProbeVac_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d (.inl j))
  | .inr l => ReadWords.extAct_inl _ _ _ _ _ _
      (famProbeVac_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d (.inr l))

/-- The vacuum on the words with the projection letters is idempotent. -/
theorem famVacE_idem : ∀ k, (VacE) k ≫ (VacE) k = (VacE) k
  | .inl j => by
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ (Vac) (.inl j) ≫ 𝟙 _) ≫ (𝟙 _ ≫ (Vac) (.inl j) ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) (.inl j) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact famProbeVac_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl j)
  | .inr l => by
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ (Vac) (.inr l) ≫ 𝟙 _) ≫ (𝟙 _ ≫ (Vac) (.inr l) ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) (.inr l) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact famProbeVac_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l)

/-- The vacuum on the words with the projection letters is self-adjoint. -/
theorem famVacE_adjoint : ∀ k, (EDag).adjoint ((VacE) k) = (VacE) k
  | .inl j => by
    apply InducedCategory.hom_ext
    change BimCat.adj (𝟙 _ ≫ (Vac) (.inl j) ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) (.inl j) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact famProbeVac_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl j)
  | .inr l => by
    apply InducedCategory.hom_ext
    change BimCat.adj (𝟙 _ ≫ (Vac) (.inr l) ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) (.inr l) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact famProbeVac_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l)

/-- **The vacuum is natural for the passage of the probe side of its shore through `W`.** -/
theorem famVacE_toW : ∀ k, ObjNatural ((Sides) k).toW ((Sides) k).toW ((VacE) k)
  | .inl j => ReadWords.objNatural_inl (B' := ReadWords.projRead (act₀ := Act))
      (p := ((Fm).toShores.shoreToWords (.inl j) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inl j))).chainPassage)
      (q := ((Fm).toShores.shoreToWords (.inl j) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inl j))).chainPassage)
      (InducedCategory.hom_ext (famProbeVac_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl j)))
  | .inr l => ReadWords.objNatural_inl (B' := ReadWords.projRead (act₀ := Act))
      (p := ((Fm).toShores.shoreToWords (.inr l) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inr l))).chainPassage)
      (q := ((Fm).toShores.shoreToWords (.inr l) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inr l))).chainPassage)
      (InducedCategory.hom_ext (famProbeVac_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l)))

/-- **The vacuum is natural for the passage of the probe side of its shore through `Wᵛ`.** -/
theorem famVacE_toWd : ∀ k, ObjNatural ((Sides) k).toWd ((Sides) k).toWd ((VacE) k)
  | .inl j => ReadWords.objNatural_inl (B' := ReadWords.projRead (act₀ := Act))
      (p := ((Fm).toShores.shoreToWords (.inl j) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inl j))).matePassage)
      (q := ((Fm).toShores.shoreToWords (.inl j) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inl j))).matePassage)
      (InducedCategory.hom_ext (famProbeVac_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl j)))
  | .inr l => ReadWords.objNatural_inl (B' := ReadWords.projRead (act₀ := Act))
      (p := ((Fm).toShores.shoreToWords (.inr l) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inr l))).matePassage)
      (q := ((Fm).toShores.shoreToWords (.inr l) (FAct)
        (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
          (.inr l))).matePassage)
      (InducedCategory.hom_ext (famProbeVac_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l)))

/-! ### The one-letter vacuum lifts -/

/-- The vacuum on the first power of the probe of a shore. -/
abbrev famVacPow (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : ((Sides) k).power 1 ⟶ ((Sides) k).power 1 :=
  (VacE) k ▷ 𝟙_ _

without_info_trees
open scoped Notation.VacPow

/-- The vacuum power of each family index is actual. -/
theorem famVacPow_actual (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : (VacPow) k ∈ (EAct).actual :=
  (EAct).whiskerRight_mem _
    (famVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)

/-- The vacuum power of each family index is idempotent. -/
theorem famVacPow_idem (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : (VacPow) k ≫ (VacPow) k = (VacPow) k :=
  (comp_whiskerRight _ _ _).symm.trans (congrArg (fun f => f ▷ 𝟙_ _)
    (famVacE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k))

/-- The vacuum power of each family index is self-adjoint. -/
theorem famVacPow_adjoint (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : (EDag).adjoint ((VacPow) k) = (VacPow) k :=
  ((EDag).adjoint_whiskerRight _ _).trans (congrArg (fun f => f ▷ 𝟙_ _)
    (famVacE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k))

/-- The vacuum on the first power of the probe passes the passages of the power through `W` and `Wᵛ`. -/
theorem famVacPow_natural (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ∀ b, ObjNatural (((Sides) k).powerPassage b 1) (((Sides) k).powerPassage b 1) ((VacPow) k)
  | false => Detectors.ObjNatural.whiskerRight (Structure.Passage.ofUnit _)
      (famVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)
  | true => Detectors.ObjNatural.whiskerRight (Structure.Passage.ofUnit _)
      (famVacE_toWd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)

/-- The splitting of the vacuum on the first power of the probe by its projection letter. -/
abbrev famVacSplit (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :=
  ReadWords.extSplit (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      a).iso)
    (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)
    ((VacPow) k)
    (famVacPow_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)
    (famVacPow_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)
    (famVacPow_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k)

without_info_trees
set_option hygiene false in
local notation "VSplit" => famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

without_info_trees
open scoped Notation.Ext

/-- The range projection of the splitting passes the passages of the first power of the probe. -/
theorem famVacSplit_passes (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (b : Bool) :
    (((EDag).adjoint ((VSplit) k).incl ≫ ((VSplit) k).incl) ▷ (Ext).letter b) ≫ (((Sides) k).powerPassage b 1).map =
      (((Sides) k).powerPassage b 1).map ≫
        ((Ext).letter b ◁ ((EDag).adjoint ((VSplit) k).incl ≫ ((VSplit) k).incl)) := by
  simp only [((VSplit) k).incl_proj]
  exact famVacPow_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k b

/-- **The one-letter vacuum lift at every shore** (Lemma 15.16 with `B` one letter and `P_B` the vacuum projection), on
the chain datum of the cell `c₀` with the projection letters: the range of the vacuum on the first power of the probe,
split by its projection letter; the vacuum passes the passages of the probe through `W` and `Wᵛ`. -/
def famVacLift (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : TotalZeroLift ((Sides) k) where
  n := 1
  range := (famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k).range
  incl := (famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k).incl
  incl_actual :=
    (famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k).incl_actual
  incl_iso := (famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k).incl_iso
  passes := famVacSplit_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k

without_info_trees
open scoped Notation.VacLift

/-- **The projection of the one-letter vacuum lift is the vacuum of the probe.** -/
theorem famVacLift_proj (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : ((VacLift) k).proj = (VacPow) k :=
  (famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ k).incl_proj

end SymPlGH.Evaluation.Odd.Record
