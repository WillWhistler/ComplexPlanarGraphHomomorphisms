module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagComm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutMaps
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutFrob
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left product by the diagonal on the cut range passes the crossing of a pair through a pair (Lemma 15.17)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections
are kept by the crossings; `J = (D ⊗ D) J′`), Lemma 15.17 (the diagonal components are even commutative ideals).

With `L` the product with the diagonal of the centre on the left and `J` the cut range:

* `CutVacuumCentre.jDiagMul_natural`, `CutVacuumCentre.jCutRange_natural`: `L` and `J` are natural for the pair
  detector (the diagonal and the end cuts are natural for both strands);
* `CutVacuumCentre.jUncutRange_pass_pairCrossT`: on `J′` in the passing slot, the compressed passage of a pair through
  a pair passes every map natural for the pair detector from the passed slot;
* `CutVacuumCentre.EndCutUnits.jCutRange_jDiagMul`: `J L J = L J`, since `J` is a left module for the product holding
  the diagonal;
* the same on the carriers of a fine cut and, read from them, at the cell (`cellJCross_pass_cutDiag`,
  `cellJCutDiag_comm`), with the crossing keeping the cut range of the passing pair (`cellJCross_keep_cutRange`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossings K} (W : CutVacuumCentre Cr.toCutCrossingsCore)

/-- **The product with the diagonal on the left is natural for the pair detector**: the diagonal and the host
product are natural for both strands. -/
theorem jDiagMul_natural : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural W.jDiagMul := by
  have hs : ∀ p, (Cr.Xs p).Natural W.jDiagMul := fun p => by
    unfold jDiagMul RangeCentre.insertMul
    exact DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (DetectorPassage.natural_comp
      (DetectorPassage.natural_rightUnitor_inv _) (DetectorPassage.natural_whiskerLeft _ (W.jDiag_natural p))) _)
      (DetectorPassage.natural_comp (DetectorPassage.natural_associator _ _ _) (DetectorPassage.natural_comp
        (DetectorPassage.natural_whiskerLeft _ (DetectorPassage.natural_associator _ _ _))
        (DetectorPassage.natural_comp (DetectorPassage.natural_associator_inv _ _ _)
          (DetectorPassage.natural_tensorHom (Cr.strand_natural_hostMul p) (Cr.strand_natural_hostMul p)))))
  exact DetectorPassage.cable_natural (Cr.hostDetector_natural hs) (Cr.hostDetector_natural hs)

/-- A cable of a pair through two letters, after `J′` on the passing pair, depends only on the cable after `J′`. -/
theorem jUncutRange_left_cable_eq
    (K3 : (K.hostObj ⊗ K.hostObj) ⊗ K.hostObj ⟶ K.hostObj ⊗ (K.hostObj ⊗ K.hostObj))
    (hK : (W.jUncutRange ▷ K.hostObj) ≫ K3 = Cr.hostCable3 ≫ (K.hostObj ◁ W.jUncutRange)) :
    (W.jUncutRange ▷ (K.hostObj ⊗ K.hostObj)) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫
      (K3 ▷ K.hostObj) ≫ (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ K3) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv =
    (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) ≫
      (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
      (K.hostObj ◁ (Cr.hostCable3 ≫ (K.hostObj ◁ W.jUncutRange))) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hK, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hK]

/-- **On `J′` in the passing slot the compressed passage of a pair through a pair is the passage.** -/
theorem jUncutRange_left_pairCrossT (hP : Cr.PairsPass) :
    (W.jUncutRange ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairCrossT =
      (W.jUncutRange ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairCross := by
  have e : Cr.pairCross = (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) ≫
      (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable3) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv :=
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).tensor K.hostObj K.hostObj
  rw [e, W.jUncutRange_left_cable_eq _ (W.jUncutRange_cable3 hP)]
  exact W.jUncutRange_left_cable_eq _ ((W.jUncutRange_cable3T hP).trans (W.jUncutRange_cable3 hP))

/-- **On `J′` in the passing slot, the compressed passage of a pair through a pair passes a map natural for the pair
detector from the passed slot.** -/
theorem jUncutRange_pass_pairCrossT (hP : Cr.PairsPass) {g : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj}
    (hg : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural g) :
    (W.jUncutRange ▷ (K.hostObj ⊗ K.hostObj)) ≫ ((K.hostObj ⊗ K.hostObj) ◁ g) ≫ Cr.pairCrossT =
      (W.jUncutRange ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairCrossT ≫ (g ▷ (K.hostObj ⊗ K.hostObj)) := by
  have hN : ((K.hostObj ⊗ K.hostObj) ◁ g) ≫ Cr.pairCross = Cr.pairCross ≫ (g ▷ (K.hostObj ⊗ K.hostObj)) := hg
  rw [← whisker_exchange_assoc, W.jUncutRange_left_pairCrossT hP, whisker_exchange_assoc, hN, ← Category.assoc,
    ← W.jUncutRange_left_pairCrossT hP, Category.assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}

namespace EndCutUnits

variable {W} (hp : W.EndCutUnits p)
include hp

end EndCutUnits

variable {Dw : K.hostObj ⟶ K.hostObj}

/-- **The cut range of an end cut is natural for the pair detector** when the end cut is natural for both strands. -/
theorem jCutRangeW_natural (hm : W.EndCutMaps Dw) :
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural (W.jCutRangeW Dw) := by
  have hE : Cr.hostDetector.Natural Dw := Cr.hostDetector_natural fun q => hm.natural q
  rw [CutVacuumCentre.jCutRangeW_eq]
  exact DetectorPassage.natural_comp (DetectorPassage.cable_natural (DetectorPassage.natural_tensorHom hE hE)
    (DetectorPassage.natural_tensorHom hE hE)) W.jUncutRange_natural

namespace EndCutMaps

variable {W} (hm : W.EndCutMaps Dw)
include hm

/-- **The diagonal of the centre lies in the cut range of an end cut**: it lies in the vacuum on both letters, which
the end cut fixes, and in `J′`. -/
theorem jDiag_jCutRangeW : W.jDiag ≫ W.jCutRangeW Dw = W.jDiag := by
  have hL : W.jDiag ≫ (Dw ▷ K.hostObj) = W.jDiag := by
    conv_lhs => rw [← W.jDiag_vacL]
    rw [Category.assoc, ← comp_whiskerRight, hm.vac_endCut W.V.e_idem, W.jDiag_vacL]
  have hR : W.jDiag ≫ (K.hostObj ◁ Dw) = W.jDiag := by
    conv_lhs => rw [← W.jDiag_vacR]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hm.vac_endCut W.V.e_idem, W.jDiag_vacR]
  rw [CutVacuumCentre.jCutRangeW_eq, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [reassoc_of% hL, reassoc_of% hR, W.jDiag_range]

/-- **The cut range of an end cut commutes with the left product by the diagonal on its range**: `J L J = L J`. -/
theorem jCutRangeW_jDiagMul (hP : Cr.PairsPass) :
    W.jCutRangeW Dw ≫ W.jDiagMul ≫ W.jCutRangeW Dw = W.jDiagMul ≫ W.jCutRangeW Dw := by
  have hd := hm.jDiag_jCutRangeW
  have hl := hm.jCutRange_pairMul_left hP
  have hs := hm.jCutRange_pairMul_supp hP
  have e : W.jDiagMul = (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw :=
    W.jDiag_pairMulRaw.symm
  have hJJ : (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) =
      (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.jCutRangeW Dw) := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, hd]
  have hJ1 : (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ (W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) =
      W.jDiag ▷ (K.hostObj ⊗ K.hostObj) := by
    rw [MonoidalCategory.tensorHom_id, ← comp_whiskerRight, hd]
  rw [e]
  calc W.jCutRangeW Dw ≫ ((λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw) ≫
        W.jCutRangeW Dw
      = (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
          (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw := by
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, reassoc_of% hJJ]
    _ = (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
          (W.jCutRangeW Dw ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw := by
        rw [hs, ← hl]
    _ = ((λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw) ≫
          W.jCutRangeW Dw := by
        rw [reassoc_of% hJ1]
        simp only [Category.assoc]

end EndCutMaps

end CutVacuumCentre

end Strand

/-! ### On the carriers of a fine cut -/

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d) {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)} {cp : ι → (c.cw .empty ⟶ c.cHost)}

variable {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}

/-- **On the carriers, on `J′` in the passing slot, the compressed crossing passes `J L J` from the passed slot**,
for the carrier map opened by an end cut with the maps of an end cut. -/
theorem cJRange_pass_cutDiagW (hm : c.vacuum.EndCutMaps Dw) (hg : c.Op Dw Dc) :
    (c.cJRange ▷ (c.cHost ⊗ c.cHost)) ≫
        ((c.cHost ⊗ c.cHost) ◁ (c.cJCutRangeW Dc ≫ c.cJDiagMul ≫ c.cJCutRangeW Dc)) ≫ c.cJCross =
      (c.cJRange ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJCross ≫
        ((c.cJCutRangeW Dc ≫ c.cJDiagMul ≫ c.cJCutRangeW Dc) ▷ (c.cHost ⊗ c.cHost)) := by
  have hJ := c.opens_jCutRangeW hg
  have hg' := hJ.comp (c.opens_jDiagMul.comp hJ)
  have hN := DetectorPassage.natural_comp (c.vacuum.jCutRangeW_natural hm)
    (DetectorPassage.natural_comp c.vacuum.jDiagMul_natural (c.vacuum.jCutRangeW_natural hm))
  exact Opens.eq c.r_pos ((c.opens_jUncutRange.whiskerRight _).comp ((hg'.whiskerLeft _).comp c.opens_pairCrossT))
    ((c.opens_jUncutRange.whiskerRight _).comp (c.opens_pairCrossT.comp (hg'.whiskerRight _)))
    (c.vacuum.jUncutRange_pass_pairCrossT c.pairsPass hN)

/-- **On the carriers, `J L J = L J`** for the carrier map opened by an end cut with the maps of an end cut. -/
theorem cJCutRangeW_jDiagMul (hm : c.vacuum.EndCutMaps Dw) (hg : c.Op Dw Dc) :
    c.cJCutRangeW Dc ≫ c.cJDiagMul ≫ c.cJCutRangeW Dc = c.cJDiagMul ≫ c.cJCutRangeW Dc := by
  have hJ := c.opens_jCutRangeW hg
  exact Opens.eq c.r_pos (hJ.comp (c.opens_jDiagMul.comp hJ)) (c.opens_jDiagMul.comp hJ)
    (hm.jCutRangeW_jDiagMul c.pairsPass)

end FineCut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A passage keeping an endomorphism of the passing object keeps it after its cable through two letters.** -/
theorem cable_keep_left {A B : 𝒞} {e : A ⟶ A} {P : A ⊗ B ⟶ B ⊗ A}
    (h : ((e ▷ B) ≫ P) ≫ (B ◁ e) = (e ▷ B) ≫ P) :
    ((e ▷ (B ⊗ B)) ≫ (α_ A B B).inv ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ P) ≫ (α_ B B A).inv) ≫ ((B ⊗ B) ◁ e) =
      (e ▷ (B ⊗ B)) ≫ (α_ A B B).inv ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ P) ≫ (α_ B B A).inv := by
  have h' : (e ▷ B) ≫ P ≫ (B ◁ e) = (e ▷ B) ≫ P := by rw [← Category.assoc]; exact h
  have h1 : ((e ▷ B) ▷ B) ≫ (P ▷ B) = ((e ▷ B) ▷ B) ≫ (P ▷ B) ≫ ((B ◁ e) ▷ B) := by
    simp only [← comp_whiskerRight, h']
  have h2 : (B ◁ (e ▷ B)) ≫ (B ◁ P) = (B ◁ (e ▷ B)) ≫ (B ◁ P) ≫ (B ◁ (B ◁ e)) := by
    simp only [← MonoidalCategory.whiskerLeft_comp, h']
  symm
  calc (e ▷ (B ⊗ B)) ≫ (α_ A B B).inv ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ P) ≫ (α_ B B A).inv
      = (α_ A B B).inv ≫ ((e ▷ B) ▷ B) ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ P) ≫ (α_ B B A).inv := by
        rw [associator_inv_naturality_left_assoc]
    _ = (α_ A B B).inv ≫ ((e ▷ B) ▷ B) ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ (e ▷ B)) ≫ (B ◁ P) ≫
          (α_ B B A).inv := by
        rw [reassoc_of% h1, associator_naturality_middle_assoc]
    _ = (α_ A B B).inv ≫ ((e ▷ B) ▷ B) ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ (e ▷ B)) ≫ (B ◁ P) ≫
          (α_ B B A).inv ≫ ((B ⊗ B) ◁ e) := by
        rw [reassoc_of% h2, associator_inv_naturality_right]
    _ = ((e ▷ (B ⊗ B)) ≫ (α_ A B B).inv ≫ (P ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ P) ≫ (α_ B B A).inv) ≫
          ((B ⊗ B) ◁ e) := by
        rw [← associator_naturality_middle_assoc, ← reassoc_of% h1]
        simp only [Category.assoc]
        rw [associator_inv_naturality_left_assoc]

end Generic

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


open scoped Notation.Shc Notation.ExtC Notation.Co Notation.Rg Notation.JCR
set_option hygiene false in
local notation "LC" => cellJDiagMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz
set_option hygiene false in
local notation "XC" => cellJCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz
open scoped Notation.PJ Notation.QCn Notation.QC2 Notation.PXo Notation.hLr Notation.hLc

set_option maxHeartbeats 4000000 in
/-- **The product with the diagonal on the left at the cell is read with the coordinates of the carrier
insertion of the diagonal.** -/
theorem cellJDiagMul_reads (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ∃ Φ : (PXo) ⊗ (PXo) ⟶ (PXo) ⊗ (PXo), Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (LC) Φ ∧
      SymPlGH.Evaluation.Frames.Coord.mat Φ = PassedCarrier.mat c.cJDiagMul := by
  obtain ⟨T, hT, hTc⟩ := hcab
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hmr := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    d.conjMirror_exch_ft c hTc
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Fine.readsL₂_leftUnitor_inv (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hQ) hM)
  have hLc' := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hmr
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
            hu)).trans (PassedCarrier.mat_whiskerRight c.cJDiag (c.cHost ⊗ c.cHost)).symm))).trans
        (PassedCarrier.mat_comp (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) c.cPairMulRawT).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv _).trans (PassedCarrier.mat_leftUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (λ_ (c.cHost ⊗ c.cHost)).inv ((c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRawT)).symm
  exact ⟨_, hL, hLc'.trans (congrArg PassedCarrier.mat c.cJDiag_pairMulRawT)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
/-- **The cut range commutes with the left product by the diagonal at the cell, on its range**: `J L J = L J`, read
from the carriers of a fine cut. -/
theorem cellJCutDiag_comm (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      Dm Dw Dc) (hm : c.vacuum.EndCutMaps Dw)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    (JCR Dm) ≫ (LC) ≫ (JCR Dm) = (LC) ≫ (JCR Dm) := by
  obtain ⟨ΦJ, hJr, hJc⟩ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  obtain ⟨ΦL, hLr', hLc'⟩ := cellJDiagMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv hcab
  have e1 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp ΦL ΦJ).trans (congrArg₂ HMul.hMul hJc hLc')).trans
    (PassedCarrier.mat_comp c.cJDiagMul (c.cJCutRangeW Dc)).symm
  have e2 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp ΦJ (ΦL ≫ ΦJ)).trans (congrArg₂ HMul.hMul e1 hJc)).trans
    (PassedCarrier.mat_comp (c.cJCutRangeW Dc) (c.cJDiagMul ≫ c.cJCutRangeW Dc)).symm
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hJr
      (Detectors.PaddingPresentations.readsL₂_comp hLr' hJr))
    (Detectors.PaddingPresentations.readsL₂_comp hLr' hJr)
    ((e2.trans (congrArg PassedCarrier.mat (c.cJCutRangeW_jDiagMul hm h.opens))).trans e1.symm)

set_option maxHeartbeats 1000000 in
/-- **The crossing of a pair through a pair at the cell passes a read map from the passed slot after a read map in
the passing slot** when the carrier crossing of a fine cut does on the carrier coordinates. -/
theorem cellJCross_pass_of (c : FineCut d.conjMirror) {e g : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co)}
    {Φe Φg : (PXo) ⊗ (PXo) ⟶ (PXo) ⊗ (PXo)}
    {ΦX : ((PXo) ⊗ (PXo)) ⊗ ((PXo) ⊗ (PXo)) ⟶ ((PXo) ⊗ (PXo)) ⊗ ((PXo) ⊗ (PXo))}
    (he : Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) e Φe)
    (hg : Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) g Φg)
    (hX : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC2) (QC2))
      (Detectors.PaddingPresentations.tensor (QC2) (QC2)) (XC) ΦX)
    {ec eg : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost}
    (hec : SymPlGH.Evaluation.Frames.Coord.mat Φe = PassedCarrier.mat ec)
    (hgc : SymPlGH.Evaluation.Frames.Coord.mat Φg = PassedCarrier.mat eg)
    (hXc : SymPlGH.Evaluation.Frames.Coord.mat ΦX = PassedCarrier.mat c.cJCross)
    (hcar : (ec ▷ (c.cHost ⊗ c.cHost)) ≫ ((c.cHost ⊗ c.cHost) ◁ eg) ≫ c.cJCross =
      (ec ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJCross ≫ (eg ▷ (c.cHost ⊗ c.cHost))) :
    (e ▷ ((Co) ⊗ (Co))) ≫ (((Co) ⊗ (Co)) ◁ g) ≫ (XC) = (e ▷ ((Co) ⊗ (Co))) ≫ (XC) ≫ (g ▷ ((Co) ⊗ (Co))) := by
  have wR := (SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight Φe ((PXo) ⊗ (PXo))).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hec (rfl : (1 : Matrix ((PXo) ⊗ (PXo)).ι ((PXo) ⊗ (PXo)).ι ℂ) = 1)).trans
      (PassedCarrier.mat_whiskerRight ec (c.cHost ⊗ c.cHost)).symm)
  have wg := (SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight Φg ((PXo) ⊗ (PXo))).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hgc (rfl : (1 : Matrix ((PXo) ⊗ (PXo)).ι ((PXo) ⊗ (PXo)).ι ℂ) = 1)).trans
      (PassedCarrier.mat_whiskerRight eg (c.cHost ⊗ c.cHost)).symm)
  have wL := (SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft ((PXo) ⊗ (PXo)) Φg).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) (rfl : (1 : Matrix ((PXo) ⊗ (PXo)).ι ((PXo) ⊗ (PXo)).ι ℂ) = 1) hgc).trans
      (PassedCarrier.mat_whiskerLeft (c.cHost ⊗ c.cHost) eg).symm)
  have hA := ((SymPlGH.Evaluation.Frames.Coord.mat_comp (Φe ▷ ((PXo) ⊗ (PXo))) ((((PXo) ⊗ (PXo)) ◁ Φg) ≫ ΦX)).trans
    (congrArg₂ HMul.hMul (((SymPlGH.Evaluation.Frames.Coord.mat_comp (((PXo) ⊗ (PXo)) ◁ Φg) ΦX).trans
      (congrArg₂ HMul.hMul hXc wL)).trans (PassedCarrier.mat_comp ((c.cHost ⊗ c.cHost) ◁ eg) c.cJCross).symm)
      wR)).trans (PassedCarrier.mat_comp (ec ▷ (c.cHost ⊗ c.cHost)) (((c.cHost ⊗ c.cHost) ◁ eg) ≫ c.cJCross)).symm
  have hB := ((SymPlGH.Evaluation.Frames.Coord.mat_comp (Φe ▷ ((PXo) ⊗ (PXo))) (ΦX ≫ (Φg ▷ ((PXo) ⊗ (PXo))))).trans
    (congrArg₂ HMul.hMul (((SymPlGH.Evaluation.Frames.Coord.mat_comp ΦX (Φg ▷ ((PXo) ⊗ (PXo)))).trans
      (congrArg₂ HMul.hMul wg hXc)).trans (PassedCarrier.mat_comp c.cJCross (eg ▷ (c.cHost ⊗ c.cHost))).symm)
      wR)).trans (PassedCarrier.mat_comp (ec ▷ (c.cHost ⊗ c.cHost)) (c.cJCross ≫ (eg ▷ (c.cHost ⊗ c.cHost)))).symm
  exact readsL₂_eq_of_reading_eq
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) he)
      (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC2) hg) hX))
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) he)
      (Detectors.PaddingPresentations.readsL₂_comp hX (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hg)))
    ((hA.trans (congrArg PassedCarrier.mat hcar)).trans hB.symm)

set_option maxHeartbeats 4000000 in
/-- **On `J′` in the passing slot, the crossing of a pair through a pair at the cell passes `J L J` from the passed
slot**, read from the carriers of a fine cut. -/
theorem cellJCross_pass_cutDiag (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      Dm Dw Dc) (hm : c.vacuum.EndCutMaps Dw)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ((Rg) ▷ ((Co) ⊗ (Co))) ≫ (((Co) ⊗ (Co)) ◁ ((JCR Dm) ≫ (LC) ≫ (JCR Dm))) ≫ (XC) =
      ((Rg) ▷ ((Co) ⊗ (Co))) ≫ (XC) ≫ (((JCR Dm) ≫ (LC) ≫ (JCR Dm)) ▷ ((Co) ⊗ (Co))) := by
  obtain ⟨ΦJ, hJr, hJc⟩ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  obtain ⟨ΦL, hLr', hLc'⟩ := cellJDiagMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv hcab
  obtain ⟨T, hT, hTc⟩ := hcab
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz (hLr hv)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c (hLc c)
  have hχ := cellJCross_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hT
  have hx := cellJCross_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c hTc
  have hg := Detectors.PaddingPresentations.readsL₂_comp hJr (Detectors.PaddingPresentations.readsL₂_comp hLr' hJr)
  have e1 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp ΦL ΦJ).trans (congrArg₂ HMul.hMul hJc hLc')).trans
    (PassedCarrier.mat_comp c.cJDiagMul (c.cJCutRangeW Dc)).symm
  have e2 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp ΦJ (ΦL ≫ ΦJ)).trans (congrArg₂ HMul.hMul e1 hJc)).trans
    (PassedCarrier.mat_comp (c.cJCutRangeW Dc) (c.cJDiagMul ≫ c.cJCutRangeW Dc)).symm
  exact cellJCross_pass_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hR hg hχ hjW e2 hx (c.cJRange_pass_cutDiagW hm h.opens)

set_option maxHeartbeats 1000000 in
/-- **The crossing of a pair through a pair at the cell keeps the cut range of the passing pair**, from the passage
`r_(J,C)` of the pair through one host letter. -/
theorem cellJCross_keep_cutRange (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      Dm Dw Dc) (hm : c.vacuum.EndCutMaps Dw)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    (((JCR Dm) ▷ ((Co) ⊗ (Co))) ≫ (XC)) ≫ (((Co) ⊗ (Co)) ◁ (JCR Dm)) = ((JCR Dm) ▷ ((Co) ⊗ (Co))) ≫ (XC) := by
  have k := cable_keep_left (cellJPair3_keep_cutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
    (hm.jCutRange_cable3 c.pairsPass))
  exact k

end SymPlGH.Evaluation.Odd.Record
