module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The anchor rule with a cut retraction for the slot-conjugate class of a map (Section 15)

Lemma 15.16 (the anchor rule on the block of each position), Lemma 15.16 (the realized unit,
cut by a position, as the anchor).

* `conjClass_natural_of_conjAnchorZ`: **a map whose opened transport is a conjugate of that of an actual map `h` is
  natural for every lift of the cell, from conjugated anchors natural for the lifts whose target anchor retracts to a
  scalar `z` absorbed by the map on the right** (the anchor rule at the position `z`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY


/-- **The anchor rule with a cut retraction for a conjugate class** (Section 15): if `g₀ h = h₀`, the
conjugated anchors `gα`, `hα` are natural for the lifts and `hα` retracts onto a scalar `z` of the words, then every map
`ψ` supported over the whole bank whose opened transport is the conjugate of that of `h`, and which absorbs the right
action of `z`, is natural for the word passages of the lifts. -/
theorem conjClass_natural_of_conjAnchorZ {A B : (onePairRead Y).𝒜} {h : A ⟶ B} (hh : (onePairRead Y).act h)
    {g₀ : (onePairRead Y).wire [] ⟶ A} {h₀ : (onePairRead Y).wire [] ⟶ B} (e : g₀ ≫ h = h₀)
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hu : αᴴ * α = 1)
    {gα : (onePairRead Y).wire [] ⟶ A} {hα : (onePairRead Y).wire [] ⟶ B}
    (tg : OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom))) (th : OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)))
    (ng : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom))
    (nh : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom))
    {z : 𝟙_ _ ⟶ 𝟙_ _} {ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _}
    (hρ : (AlphY).realize hα.hom.hom ≫ ρ = z) {ψ : A ⟶ B}
    (tψ : OpenedTr Y ψ.hom (kronConj α (cmpFM Y h))) (fψ : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual)
    (hz : (AlphY).realize ψ.hom.hom ≫ ract z _ = (AlphY).realize ψ.hom.hom)
    (y : Bool ⊕ Bool) : WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
  have hψ : (CTY) ψ.hom = kronConj α ((CTY) h.hom) :=
    (cellTransport_of_openedTr Y tψ).trans
      (congrArg (kronConj α) (cellTransport_of_openedTr Y (openedTr_of_act Y hh).1).symm)
  have e' : gα.hom ≫ ψ.hom = hα.hom :=
    conj_anchor_eq₂ (𝒞 := Detectors.Alpha.AWords (LObjY)) (fun A => Fine.wordTy (YB) ((CBaseY) A))
      (fun f => (CTY) f) (fun h => (CTinjY) h) (fun f g => (CTcompY) f g) hu (congrArg (fun φ => φ.hom) e) hψ
      (cellTransport_of_openedTr Y tg) (cellTransport_of_openedTr Y th)
  have er : (AlphY).realize gα.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize hα.hom.hom :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) _ _).symm.trans
      (congrArg (AlphY).realize (congrArg InducedCategory.Hom.hom e'))
  exact Y.codeLifts_anchorLawOn_full y _ _ _ fψ _ _ z ρ er (ng y) (nh y) hρ hz

end RNatCell

end SymPlGH.Evaluation.Odd.Record
