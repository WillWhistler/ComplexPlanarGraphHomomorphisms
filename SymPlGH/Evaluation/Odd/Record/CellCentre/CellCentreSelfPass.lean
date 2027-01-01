module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortRealized
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CompressSelfPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The passage of the code of the centre of the cell through its own word (Section 15)

Lemma 15.17 (the passage of a code through its own word, natural for its product), Lemma 15.16 and Section 15
(the passage of the host through a word is the cable of the passages of the strands; the structural maps are
natural for the passages through `W` and `Wᵛ`), Lemma 15.17 (the points of the centre are crossed
central: the centre is braided commutative), Lemma 15.16 and Section 15 (realized detectors).

* `cellHost_compresses`: the host of the cell is a realized detector (the cable of the two realized strands);
* `cellHost_centreSelf`: the self-passage of the host fixes the unscaled product of the centre on the centre;
* `centreSortCode`: the code of the centre with the passages of the host through `W` and `Wᵛ` as a code of the cell;
* `centreSortCode_selfPassMul`: **its passage through its own word fixes its product on the range**: the cable of the
  realized passages through the realization list is the realized passage of the host through the realization word
  (`onePairRead_cab_conj`, from `conjCab_nil`, `conjCab_cons`), natural for the realization
  (`centre_sortIota_natural`), and `conjCab_mul` with `cellHost_centreSelf`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.VacuumPassage

open CategoryTheory MonoidalCategory

universe u' v'

without_info_trees
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} (V : VacuumPassage D)

/-- **The self-passage of a vacuum fixes an unscaled product between the centre projections on the centre**:
`(Z ⊗ Z) s (Z ⊗ Z) m₀ Z = (Z ⊗ Z) m₀ Z` for `m = k m₀`, `k ≠ 0`, from the braided commutativity of the centre
(`tensor_loopProj_self_mul`). -/
theorem self_centreMul₀ {k : ℂ} {m₀ : V.obj ⊗ V.obj ⟶ V.obj} (hk : k ≠ 0) (hm : V.mul = k • m₀) :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ V.centreMul₀ m₀ =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.centreMul₀ m₀ := by
  have hM : m₀ = k⁻¹ • V.mul := by rw [hm, smul_smul, inv_mul_cancel₀ hk, one_smul]
  show (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ m₀ ≫ V.regular.loopProj =
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ m₀ ≫
      V.regular.loopProj
  rw [reassoc_of% V.tensor_loopProj_self, reassoc_of% V.tensor_loopProj_idem, hM]
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [reassoc_of% V.tensor_loopProj_self_mul]

end SymPlGH.Evaluation.Odd.Structure.VacuumPassage

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker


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
open scoped RNatCell.Notation.HostR

without_info_trees
open scoped Notation.CentreN

without_info_trees
open scoped RNatCell.Notation.CentresOne

without_info_trees
open scoped Notation.AlphC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "FamC" => cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw vacLaw

without_info_trees
open scoped Notation.M0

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


/-- **The host of the cell is a realized detector** (Section 15): the cable of the strands of the two vacuum lifts,
each realized from its passages through `W` and `Wᵛ`. -/
theorem cellHost_compresses :
    (AlphC).Compresses (BraidedN).hostDetector (fun b => ((FamC).q true b).tensorLeft ((FamC).q false b)) :=
  ((FamC).compresses_letter true).cable ((FamC).compresses_letter false)

/-- **The self-passage of the host fixes the unscaled product of the centre on the centre**: `(Z ⊗ Z) s (Z ⊗ Z) m₀ Z
= (Z ⊗ Z) m₀ Z`, from the braided commutativity of the centre (`tensor_loopProj_self_mul`). -/
theorem cellHost_centreSelf :
    ((HostN).regular.loopProj ⊗ₘ (HostN).regular.loopProj) ≫ (BraidedN).hostDetector.pass (HostN).obj ≫
        (HostN).centreMul₀ (M0) =
      ((HostN).regular.loopProj ⊗ₘ (HostN).regular.loopProj) ≫ (HostN).centreMul₀ (M0) :=
  (HostN).self_centreMul₀ (cellHostScaleMul_ne_zero M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHost_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm)

end SymPlGH.Evaluation.Odd.Record


namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.RY

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LB " b:max => ((RY).letter b).obj

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL " l:max => ((RY).wire l).obj

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The code of the centre of the cell as a code of the cell with its passages** (Lemma 15.17): the code
of the centre on the host word, with the passages of the uncut host through `W` and `Wᵛ`, and the data `Hd` of the
code at its opened word. -/
def centreSortCode (Hd : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) : CellSortCode Y where
  U := (HostY).obj
  e := (zWordCode Y).eOf
  mu := (zWordCode Y).muOf
  u := (zWordCode Y).uOf
  K := zWordCode Y
  Pi := 𝟙 _
  Pw := centreLetterPasses Y
  Hd := Hd

set_option maxHeartbeats 1250000 in
/-- The realization of the word of a code in the word of its realization list is a section of its adjoint. -/
theorem sortIota_section (c : CellSortCode Y) : Y.sortIota c ≫ (AWY).adjoint (Y.sortIota c) = 𝟙 _ := by
  apply InducedCategory.hom_ext
  change ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) ≫
      (EDagY).adjoint ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) = 𝟙 _
  rw [(EDagY).adjoint_comp, adjoint_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (AlphY).rincl_iso c.U

/-- The cons step of the conjugated cable, with the passage of the letter and of the tensor given as equations. -/
theorem conjCab_cons_of {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {U W : 𝒞} {ι : U ⟶ W} {r : W ⟶ U}
    (hι : ι ≫ r = 𝟙 U) {ℓ T : 𝒞} (P : U ⊗ ℓ ⟶ ℓ ⊗ U) {cW : W ⊗ T ⟶ T ⊗ W} {cU : U ⊗ T ⟶ T ⊗ U}
    (ih : ((r ≫ ι) ▷ T) ≫ cW = (r ▷ T) ≫ cU ≫ (T ◁ ι)) {πb : W ⊗ ℓ ⟶ ℓ ⊗ W}
    (hπ : πb = (r ▷ ℓ) ≫ P ≫ (ℓ ◁ ι)) {Q : U ⊗ (ℓ ⊗ T) ⟶ (ℓ ⊗ T) ⊗ U}
    (hQ : Q = (α_ U ℓ T).inv ≫ (P ▷ T) ≫ (α_ ℓ U T).hom ≫ (ℓ ◁ cU) ≫ (α_ ℓ T U).inv) :
    ((r ≫ ι) ▷ (ℓ ⊗ T)) ≫ ((α_ W ℓ T).inv ≫ (πb ▷ T) ≫ (α_ ℓ W T).hom ≫ (ℓ ◁ cW) ≫ (α_ ℓ T W).inv) =
      (r ▷ (ℓ ⊗ T)) ≫ Q ≫ ((ℓ ⊗ T) ◁ ι) := by
  subst hπ hQ
  exact conjCab_cons hι P ih

set_option maxHeartbeats 970000 in
/-- **The cable through the word of a list of passages conjugated by a section is the conjugated passage of a
detector through the word**, cut by `r ι` on the source. -/
theorem onePairRead_cab_conj {Xp : (RY).𝒜} (Xd : DetectorPassage (AWY)) {ι : Xd.obj ⟶ Xp.obj}
    {r : Xp.obj ⟶ Xd.obj} (hι : ι ≫ r = 𝟙 _) {π : ∀ b, Xp ⊗ (RY).letter b ⟶ (RY).letter b ⊗ Xp}
    (hπ : ∀ b, (π b).hom = (r ▷ LB b) ≫ Xd.pass (LB b) ≫ (LB b ◁ ι)) :
    ∀ l : List Bool, ((r ≫ ι) ▷ WL l) ≫ ((RY).cab π (WireTree.ofList l)).hom =
      (r ▷ WL l) ≫ Xd.pass (WL l) ≫ (WL l ◁ ι) := by
  intro l
  induction l with
  | nil =>
    change ((r ≫ ι) ▷ 𝟙_ _) ≫ (ρ_ Xp.obj).hom ≫ (λ_ Xp.obj).inv = (r ▷ 𝟙_ _) ≫ Xd.pass (𝟙_ _) ≫ (𝟙_ _ ◁ ι)
    rw [Xd.unit]
    exact conjCab_nil
  | cons b l ih =>
    change ((r ≫ ι) ▷ (LB b ⊗ WL l)) ≫ ((α_ Xp.obj (LB b) (WL l)).inv ≫ ((π b).hom ▷ WL l) ≫
        (α_ (LB b) Xp.obj (WL l)).hom ≫ (LB b ◁ ((RY).cab π (WireTree.ofList l)).hom) ≫
        (α_ (LB b) (WL l) Xp.obj).inv) = (r ▷ (LB b ⊗ WL l)) ≫ Xd.pass (LB b ⊗ WL l) ≫ ((LB b ⊗ WL l) ◁ ι)
    exact conjCab_cons_of hι _ ih (hπ b) (Xd.tensor _ _)

set_option maxHeartbeats 980000 in
/-- **The host of the cell is natural for the realization of the word of the code of the centre** in the word of its
realization list: the realization is a coherence between equal realization words. -/
theorem centre_sortIota_natural (Hd : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    (BraidedY).hostDetector.Natural (Y.sortIota (Y.centreSortCode Hd)) := by
  have hUW : (AlphY).rword (Y.centreSortCode Hd).U =
      (AlphY).rword ((RY).wire (Y.sortList (Y.centreSortCode Hd))).obj := by
    rw [Y.sortWire_obj, rword_wire Y]
  refine (cellHost_compresses Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).natural_of_rincl _ hUW ?_
  change ((AlphY).rincl _ ≫ eqToHom (Y.sortWire_aread _)) ≫ (AlphY).rincl _ = _
  rw [Y.rincl_sortWire, Category.assoc, eqToHom_trans]

set_option maxHeartbeats 570000 in
/-- **The passage of the code of the centre of the cell through its own word fixes its product on the range**
(for Lemma 15.17): the passages through the letters of the realization list are the
realizations of the passages of the host, whose cable is the passage of the host through the realization word; it is
natural for the realization, and the self-passage of the host fixes the product of the centre on the centre (the centre
is braided commutative). -/
theorem centreSortCode_selfPassMul (Hd : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    (Y.centreSortCode Hd).SelfPassMul := by
  unfold CellSortCode.SelfPassMul
  apply ObjectProperty.hom_ext
  have hc := Y.onePairRead_cab_conj (BraidedY).hostDetector (Y.sortIota_section (Y.centreSortCode Hd))
    (π := Y.sortPass (Y.centreSortCode Hd)) (fun b => rfl) (Y.sortList (Y.centreSortCode Hd))
  have hμ : ((zWordCode Y).eOf ⊗ₘ (zWordCode Y).eOf) ≫ (BraidedY).hostDetector.pass (HostY).obj ≫
      (zWordCode Y).muOf = ((zWordCode Y).eOf ⊗ₘ (zWordCode Y).eOf) ≫ (zWordCode Y).muOf := by
    have hE := zWordCode_e Y
    refine (congrArg (fun E => (E ⊗ₘ E) ≫ (BraidedY).hostDetector.pass (HostY).obj ≫ (zWordCode Y).muOf =
      (E ⊗ₘ E) ≫ (zWordCode Y).muOf) hE).mpr ?_
    exact cellHost_centreSelf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  exact conjCab_mul (BraidedY).hostDetector (Y.sortIota_section (Y.centreSortCode Hd)) (Y.centre_sortIota_natural Hd)
    hc hμ (zWordCode Y).a

end SymPlGH.Evaluation.Odd.Record.RNatCell
