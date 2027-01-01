module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentReadsR
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Two passages through a carrier of the cell compared on the vacuum range at the full frame (Section 15)

Lemma 15.16 (two passages of a fine probe with a common transparent state agree on its total-zero words; at
the cut they give ordinary passages `D ⊗ pY → pY ⊗ D`), at an outer opening whose last two slots
carry the cell, for a carrier `T` that is a bimodule read as a range (a word of the cell, or the range of an actual
orthogonal projection, Section 15), with range-actual unitary passages of the descended probe of a shore through it and
an isometry `ι` onto the range of the member `E_T` of the range projection of its padded carrier:

* `cellCarrierPass_vacuumAgree`: **two such passages with a common literal state agree on the vacuum range** `P_0 D_L`
  at the frame: the restricted full-frame padded passages `cellCarrierPass` are scaled members of the fine palette at
  the range chart with checkerboard block projections (`cellCarrierPass_mem`, `cellCarrierPass_blocks`), so
  `FineCodeData.vacuumAgree_of_scaled` (Section 15) applies;
* `cellCarrierPassR_vacuumAgree`: the same at the mirror shore, on `P_0 D_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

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

open scoped Notation.Shc Notation.rlc Notation.actc RNatCell.Notation.Yc RNatCell.Notation.Bc_2
set_option quotPrecheck false in
set_option hygiene false in
local notation "P0L" =>
  @id (Matrix (Fine.wordTy Yc (rlc (.D false)).base) (Fine.wordTy Yc (rlc (.D false)).base) ℂ) (d.vacuumProj false)
set_option quotPrecheck false in
set_option hygiene false in
local notation "P0R" =>
  @id (Matrix (Fine.wordTy Yc (rlc (.D true)).base) (Fine.wordTy Yc (rlc (.D true)).base) ℂ) (d.vacuumProj true)

/-! ### The left shore -/

section Left

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P false) ⊗ T ⟶ T ⊗ (Shc).read (.P false))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P false)) rT) (rangeTensor _ rT (rlc (.P false))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT)
    (rlc (.Md false))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT) (rlc (.Md false))))

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer in
/-- **Two passages through a carrier with a common literal state agree on the vacuum range at the frame** (Lemma 15.16
at `P_0 D_L`, `FineCodeData.vacuumAgree_of_scaled`): the compressions `(1 ⊗ P_0) c^A (P_0 ⊗ 1)` of their restricted
full-frame padded passages are equal. -/
theorem cellCarrierPass_vacuumAgree
    (F₂ : (Shc).read (.P false) ⊗ T ⟶ T ⊗ (Shc).read (.P false))
    (hF₂ : RangeActual (actc) (rangeTensor _ (rlc (.P false)) rT) (rangeTensor _ rT (rlc (.P false))) F₂)
    (ur₂ : F₂ ≫ BimCat.bimMonoidalDagger.adjoint F₂ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₂ ≫ F₂ = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens F₂ F₂) F₂ ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict T) F₂ ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP)
    {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv rT F hF ur iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (P0L)) *
        Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw h_vv rT F hF ur iso range).map * ((P0L) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (P0L)) *
        Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw h_vv rT F₂ hF₂ ur₂ iso range).map * ((P0L) ⊗ₖ (1 : Matrix K K ℂ)) := by
  by_cases hK : Nonempty K
  · exact d.vacuumAgree_compress false (d.vacuumAgree_of_scaled false _ _
      (cellCarrierPass_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range hmul hunit)
      (cellCarrierPass_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F₂ hF₂ ur₂ iso range hmul₂ hunit₂)
      (cellCarrierChart_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        iso)
      (cell_carrier_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        iso range lxfer)
      (cellCarrierPass_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F hF ur iso range lxfer d)
      (cellCarrierPass_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F₂ hF₂ ur₂ iso range lxfer d)
      hyK h₁ h₂)
  · ext i j
    exact absurd ⟨i.1⟩ hK

end Left

/-! ### The mirror shore -/

section Right

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT)
    (rlc (.Md true))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT) (rlc (.Md true))))

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer in
/-- **Two passages through a carrier with a common literal state agree on the vacuum range at the frame** at the
mirror shore (Lemma 15.16 at `P_0 D_R`). -/
theorem cellCarrierPassR_vacuumAgree
    (F₂ : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
    (hF₂ : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) F₂)
    (ur₂ : F₂ ≫ BimCat.bimMonoidalDagger.adjoint F₂ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₂ ≫ F₂ = 𝟙 _)
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens F₂ F₂) F₂ ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict T) F₂ ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP)
    {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv rT F hF ur iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (P0R)) *
        Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw h_vv rT F hF ur iso range).map * ((P0R) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (P0R)) *
        Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw h_vv rT F₂ hF₂ ur₂ iso range).map * ((P0R) ⊗ₖ (1 : Matrix K K ℂ)) := by
  by_cases hK : Nonempty K
  · exact d.vacuumAgree_compress true (d.vacuumAgree_of_scaled true _ _
      (cellCarrierPassR_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range hmul hunit)
      (cellCarrierPassR_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F₂ hF₂ ur₂ iso range hmul₂ hunit₂)
      (cellCarrierChartR_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        iso)
      (cell_carrier_wire_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        iso range lxfer)
      (cellCarrierPassR_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F hF ur iso range lxfer d)
      (cellCarrierPassR_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        rT F₂ hF₂ ur₂ iso range lxfer d)
      hyK h₁ h₂)
  · ext i j
    exact absurd ⟨i.1⟩ hK

end Right

end SymPlGH.Evaluation.Odd.Record
