module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartIso
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The initial projection of the chart of the host letters on the wire twin (Section 15)

Section 15 (the chart is a partial isometry onto `S`, its initial projection the position),
Section 15 (the probes are realized isometrically in their wire twin `X = Wᵛ W Wᵛ W ⊗ Wᵛ W Wᵛ W`).

The chart of the host letters on the probe letters has initial projection the position of the cell
(`jHostChartL_comp_adjoint`). Read through the adjoint of the realization `ι` of the two probes in their wire twin, the
chart on the wire twin has initial projection the position followed by the range `ιᴴ ι` of the realization
(`jHostChartW_comp_adjoint`): `χ χᴴ = p E` with `p` the position acting on `X` from the left and `E = ιᴴ ι`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **Initial projection of a map read through the adjoint of an isometry**: if `L Lᴴ = p` for the left action `p` of
`z`, then `(ιᴴ L) (ιᴴ L)ᴴ = p (ιᴴ ι)`. -/
theorem adjoint_comp_initial_of_unitLeft (z : 𝟙_ C ⟶ 𝟙_ C) {P X Z : C} (ι : P ⟶ X) (L : P ⟶ Z)
    (hL : L ≫ d.adjoint L = unitLeft z P) :
    (d.adjoint ι ≫ L) ≫ d.adjoint (d.adjoint ι ≫ L) = unitLeft z X ≫ (d.adjoint ι ≫ ι) := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc L, hL, ← Category.assoc,
    ← unitLeft_natural, Category.assoc]

end Generic

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- A map followed by an isometry has the same initial projection as the map. -/
theorem comp_iso_comp_adj {A B E : BimCat F} (f : A ⟶ B) (i : B ⟶ E) (hi : i ≫ adj i = 𝟙 B) :
    (f ≫ i) ≫ adj (f ≫ i) = f ≫ adj f := by
  rw [adj_comp_bim', Category.assoc, ← Category.assoc i, hi, Category.id_comp]

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters Notation.XW

/-- **The chart on the wire twin is the chart on the probe letters after the adjoint of the realization of the two
probes in their wire twin**, as maps of words. -/
theorem jHostChartW_eq_adjoint_comp :
    Y.jHostChartW = (AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) ≫ Y.jHostChartL :=
  InducedCategory.hom_ext (jHostChartW_eq Y)

/-- The position of the cell as a closed arrow of the words is the central unit of the position. -/
theorem cellPosAW_hom_hom : (cellPosAW Y).hom.hom = BimCat.centralUnit (F := cornerRefFrobenius (corner_one Y.O.res))
    (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) := jCorner_e_hom Y

set_option maxHeartbeats 1000000 in
/-- **The initial projection of the chart of the host letters on the probe letters is the position of the cell**
(Section 15): `χ χᴴ = p`, the position acting on the probe letters from the left. -/
theorem jHostChartL_comp_adjoint :
    Y.jHostChartL ≫ (AWY).adjoint Y.jHostChartL = unitLeft (cellPosAW Y) (probeLetters) := by
  have h1 : Y.jHostChartL.hom.hom ≫ BimCat.adj Y.jHostChartL.hom.hom = Y.jHostChart ≫ BimCat.adj Y.jHostChart :=
    BimCat.comp_iso_comp_adj _ _ (BimCat.cutPairIncl_iso _ _ _ _ _)
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  refine h1.trans ((jHostChart_comp_adj Y).trans ?_)
  rw [← cellPosAW_hom_hom Y]
  rfl

/-- **The initial projection of the chart of the host letters on the wire twin of the two probes**
(Section 15): `χ χᴴ = p (ιᴴ ι)`, the position acting on the wire twin from the left followed by the range of the
realization `ι` of the two probes in their wire twin. -/
theorem jHostChartW_comp_adjoint :
    Y.jHostChartW ≫ (AWY).adjoint Y.jHostChartW = unitLeft (cellPosAW Y) (XW) ≫
      ((AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) ≫
        (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))) :=
  (congrArg (fun c => c ≫ (AWY).adjoint c) (jHostChartW_eq_adjoint_comp Y)).trans
    (adjoint_comp_initial_of_unitLeft (AWY) (cellPosAW Y) _ Y.jHostChartL (jHostChartL_comp_adjoint Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
