module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitJoin
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostReads
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedFlips
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Detectors.RelatesTensorLeft
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product of the comparison code as a crossing of a pair through the third letter (Lemma 15.17)

Lemma 15.17 (`r_(J,C)` the passage of the pair through the third letter; only the passage
of a pair through the third letter is used; the range `J′ = (Λ ⊗ Λ) T₀`), Section 15 (the passages
of a lift through a word are the compressions of the cabled passages through its realization word).

* `pairThird_relates`, `rangeProj_pairPass_conj`: a self-passage related to a cable along an isometry gives the
  crossing of a pair related to the cable of the pair; the passage of a sub-object of the pair through the third letter
  is the crossing of the pair after the range projection of the sub-object;
* `cJRange_eq_lambdaT0_cell`: **the range `J′` is `(Λ ⊗ Λ) T₀`** at the cell, read from the carriers of a fine cut of
  the conjugate-mirror datum;
* `cellJPair3_eq_pairCross`: **after `T₀`, the passage `r_(J,C)` of `X_t ⊗ X_f` through the third letter is the
  crossing `α (C ◁ S) α⁻¹ (S ▷ C) α` of the pair** for a self-passage `S` of the host related to the cable of the host
  through the realization of the word `P_t P_f` of the two probes;
* `cJMul₀_eq_pairCross_cell`: the product before scaling between the range projections is
  `(g ⊗ g) (α⁻¹ (X ▷ C) α (C ◁ α) α⁻¹) (μ ⊗ μ) g` with `g = (Λ ⊗ Λ) T₀` and `X` the crossing of the pair.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A self-passage related to a cable along a map gives the crossing of a pair related to the cable of the pair**:
if `(A ◁ g) P = S (g ▷ A)`, then `(A A ◁ g) α (A ◁ P) α⁻¹ (P ▷ A) α = α (A ◁ S) α⁻¹ (S ▷ A) α (g ▷ A A)`. -/
theorem pairThird_relates {A Z : 𝒞} (g : A ⟶ Z) (S : A ⊗ A ⟶ A ⊗ A) (P : A ⊗ Z ⟶ Z ⊗ A)
    (h : (A ◁ g) ≫ P = S ≫ (g ▷ A)) :
    ((A ⊗ A) ◁ g) ≫ (α_ A A Z).hom ≫ (A ◁ P) ≫ (α_ A Z A).inv ≫ (P ▷ A) ≫ (α_ Z A A).hom =
      ((α_ A A A).hom ≫ (A ◁ S) ≫ (α_ A A A).inv ≫ (S ▷ A) ≫ (α_ A A A).hom) ≫ (g ▷ (A ⊗ A)) := by
  calc ((A ⊗ A) ◁ g) ≫ (α_ A A Z).hom ≫ (A ◁ P) ≫ (α_ A Z A).inv ≫ (P ▷ A) ≫ (α_ Z A A).hom
      = (α_ A A A).hom ≫ (A ◁ ((A ◁ g) ≫ P)) ≫ (α_ A Z A).inv ≫ (P ▷ A) ≫ (α_ Z A A).hom := by
        monoidal
    _ = (α_ A A A).hom ≫ (A ◁ (S ≫ (g ▷ A))) ≫ (α_ A Z A).inv ≫ (P ▷ A) ≫ (α_ Z A A).hom := by
        rw [h]
    _ = (α_ A A A).hom ≫ (A ◁ S) ≫ (α_ A A A).inv ≫ (((A ◁ g) ≫ P) ▷ A) ≫ (α_ Z A A).hom := by
        monoidal
    _ = (α_ A A A).hom ≫ (A ◁ S) ≫ (α_ A A A).inv ≫ ((S ≫ (g ▷ A)) ▷ A) ≫ (α_ Z A A).hom := by
        rw [h]
    _ = _ := by monoidal

/-- **The passage of a sub-object through a letter is the passage of the ambient object after the range projection**:
if `ι` carries the cable `c_V` of `L` to the cable `c_Q` of `X` through `Z`, the passage `w` of `L` through `P` is
related to `c_V` along `r`, and the passage `S` of `X` through `P` is related to `c_Q` along `r`, an isometry, then
`(ι^* ι ▷ P) S = (ι^* ▷ P) w (P ◁ ι)`. -/
theorem rangeProj_pairPass_conj {L X P Z : 𝒞} (ι : L ⟶ X) (ι' : X ⟶ L) (r : P ⟶ Z) (r' : Z ⟶ P)
    (cQ : X ⊗ Z ⟶ Z ⊗ X) (cV : L ⊗ Z ⟶ Z ⊗ L) (w : L ⊗ P ⟶ P ⊗ L) (S : X ⊗ P ⟶ P ⊗ X)
    (hN : (ι ▷ Z) ≫ cQ = cV ≫ (Z ◁ ι)) (hR : (L ◁ r) ≫ cV = w ≫ (r ▷ L)) (hS : (X ◁ r) ≫ cQ = S ≫ (r ▷ X))
    (hiso : r ≫ r' = 𝟙 P) :
    ((ι' ≫ ι) ▷ P) ≫ S = (ι' ▷ P) ≫ w ≫ (P ◁ ι) := by
  have key : (((ι' ≫ ι) ▷ P) ≫ S) ≫ (r ▷ X) = ((ι' ▷ P) ≫ w ≫ (P ◁ ι)) ≫ (r ▷ X) := by
    calc (((ι' ≫ ι) ▷ P) ≫ S) ≫ (r ▷ X) = ((ι' ≫ ι) ▷ P) ≫ (X ◁ r) ≫ cQ := by
          rw [Category.assoc, ← hS]
      _ = (ι' ▷ P) ≫ (L ◁ r) ≫ (ι ▷ Z) ≫ cQ := by
          rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
      _ = (ι' ▷ P) ≫ ((L ◁ r) ≫ cV) ≫ (Z ◁ ι) := by
          rw [hN, Category.assoc]
      _ = (ι' ▷ P) ≫ w ≫ (r ▷ L) ≫ (Z ◁ ι) := by
          rw [hR, Category.assoc]
      _ = ((ι' ▷ P) ≫ w ≫ (P ◁ ι)) ≫ (r ▷ X) := by
          rw [← whisker_exchange]
          simp only [Category.assoc]
  have h2 := congrArg (· ≫ (r' ▷ X)) key
  simp only [Category.assoc, ← comp_whiskerRight, hiso, id_whiskerRight, Category.comp_id] at h2
  exact h2

end Generic

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Corner


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.JUnit

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.LPs

without_info_trees
open scoped Notation.QP

without_info_trees
open scoped Notation.VLL

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFix

without_info_trees
open scoped Notation.PLaw

without_info_trees
open scoped Notation.PFam_2

without_info_trees
open scoped Notation.PLL

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped RNatCell.Notation.T0c

without_info_trees
open scoped Notation.QQ

without_info_trees
open scoped Notation.matC

without_info_trees
open scoped Notation.AlphC

without_info_trees
open scoped Notation.AlphP

without_info_trees
open scoped Notation.PWc

without_info_trees
open scoped Notation.CabQ

without_info_trees
open scoped Notation.JPass

without_info_trees
open scoped Notation.TPW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CabL" x:max => (ExtC).cablePassage ((PLift) x).letterPassage (TPW)

without_info_trees
open scoped Notation.muC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "pTC" Sw:max => (α_ (Co) (Co) (Co)).hom ≫ ((Co) ◁ Sw) ≫ (α_ (Co) (Co) (Co)).inv ≫ (Sw ▷ (Co)) ≫
  (α_ (Co) (Co) (Co)).hom

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RawS" Sw:max => (α_ ((Co) ⊗ (Co)) (Co) (Co)).inv ≫ ((pTC Sw) ▷ (Co)) ≫
  (α_ (Co) ((Co) ⊗ (Co)) (Co)).hom ≫ ((Co) ◁ (α_ (Co) (Co) (Co)).hom) ≫ (α_ (Co) (Co) ((Co) ⊗ (Co))).inv ≫
  ((muC) ⊗ₘ (muC))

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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The passage of a vacuum lift through a probe -/

/-! ### The total-zero lifts and the range `J′` -/

/-! ### The range `J′` -/

/-! ### The passage of the pair through the third letter -/

/-- **The inclusion of `X_t ⊗ X_f` carries the cable of the lifts through the realization of `P_t P_f` to the cable
of two host letters** (`cellJIncl_objNatural`, cabled). -/
theorem cellJIncl_probeWordCable :
    ((Incl) ▷ (ExtC).wordObj (TPW)) ≫ ((CabQ).tensorLeft (CabQ)).map =
      ((CabL true).tensorLeft (CabL false)).map ≫ ((ExtC).wordObj (TPW) ◁ (Incl)) := by
  have hN0 := Detectors.Alpha.objNatural_cablePassage (D := ExtC)
    (cellJIncl_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz) (TPW)
  have hTQ := Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtC) (fun b => QP b) (fun b => QP b) (TPW)
  have hTL := Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtC) ((PLift) true).letterPassage
    ((PLift) false).letterPassage (TPW)
  have e := (congrArg (fun f => ((Incl) ▷ (ExtC).wordObj (TPW)) ≫ f) hTQ).symm.trans
    (hN0.trans (congrArg (fun f => f ≫ ((ExtC).wordObj (TPW) ◁ (Incl))) hTL))
  exact e

/-- **The passage of `X_t ⊗ X_f` through the host is related to the cable of the lifts through the realization of
`P_t P_f`** (`Realized.relates_rincl` for the two total-zero lifts). -/
theorem cellJPass_probeWord_relates :
    ((((PLift) true).range ⊗ ((PLift) false).range) ◁ (AlphP).rincl (PWc)) ≫
        ((CabL true).tensorLeft (CabL false)).map =
      (JPass).map ≫ ((AlphP).rincl (PWc) ▷ (((PLift) true).range ⊗ ((PLift) false).range)) := by
  have hRt := (AlphP).relates_rincl ((PFam).rule true) (PWc)
  have hRf := (AlphP).relates_rincl ((PFam).rule false) (PWc)
  have hR := Passage.relates_tensorLeft hRt hRf
  exact hR

/-- A map conjugated by an isometry ends in the range projection of the isometry. -/
theorem conj_comp_rangeProj {𝒞 : Type*} [Category 𝒞] {A B : 𝒞} (i : A ⟶ B) (i' : B ⟶ A) (J : A ⟶ A)
    (h : i ≫ i' = 𝟙 A) : (i' ≫ J ≫ i) ≫ (i' ≫ i) = i' ≫ J ≫ i := by
  simp only [Category.assoc]
  rw [reassoc_of% h]

/-- **After `T₀`, the passage `r_(J,C)` of `X_t ⊗ X_f` through the third letter is the crossing of the pair**
(Section 15): for a self-passage `S` of the host related to the cable of the host through the realization
of the word `P_t P_f` of the two probes, `(T₀ ▷ C) α (C ◁ S) α⁻¹ (S ▷ C) α = r_(J,C)`. The inclusion of
`X_t ⊗ X_f` carries the cable of the lifts to that of two host letters (`cellJIncl_objNatural`), and the passages of
the lifts through the probes are the compressed cables (`Realized.relates_rincl`). -/
theorem cellJPair3_eq_pairCross {Sw : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co)}
    (hrel : ((Co) ◁ (AlphC).rincl (PWc)) ≫ (CabQ).map = Sw ≫ ((AlphC).rincl (PWc) ▷ (Co))) :
    ((T0c) ▷ (Co)) ≫ ((α_ (Co) (Co) (Co)).hom ≫ ((Co) ◁ Sw) ≫ (α_ (Co) (Co) (Co)).inv ≫ (Sw ▷ (Co)) ≫
      (α_ (Co) (Co) (Co)).hom) =
      cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz := by
  have hS := pairThird_relates ((AlphC).rincl (PWc)) Sw (CabQ).map hrel
  have hN := cellJIncl_probeWordCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz
  have hR := cellJPass_probeWord_relates M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer
  have hiso := (AlphC).rincl_iso (PWc)
  have e := rangeProj_pairPass_conj (Incl) ((EDagC).adjoint (Incl)) ((AlphC).rincl (PWc))
    ((EDagC).adjoint ((AlphC).rincl (PWc))) _ _ (JPass).map _ hN hR hS hiso
  exact e

/-- The range `J′` ends in the total-zero projection. -/
theorem cJRange_comp_cellT0 : (Rg) ≫ (T0c) = (Rg) :=
  conj_comp_rangeProj (Incl) ((EDagC).adjoint (Incl)) _
    (cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

end Corner

namespace RNatCell


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.LamY

without_info_trees
open scoped Notation.T0Y_2

without_info_trees
open scoped Notation.HostJY

without_info_trees
open scoped Notation.CoY

without_info_trees
open scoped Notation.PWY

without_info_trees
open scoped Notation.PWcY

without_info_trees
open scoped Notation.QPY

without_info_trees
open scoped Notation.ΛW

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.MW

without_info_trees
open scoped Notation.gW

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
