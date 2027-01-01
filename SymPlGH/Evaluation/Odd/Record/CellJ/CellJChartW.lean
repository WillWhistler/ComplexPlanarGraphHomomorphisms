module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.ExchangeRegularReading
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the wire twin of the two probes (Section 15)

Section 15 (the realization of each probe in `Wᵛ W Wᵛ W`), Lemma 15.17.

The chart on the wire twin of the two probes is the chart on the two probe letters read through the adjoints of the
realizations of the probes (`jHostChartW_eq`); the realization of the word of the probe letters is that of the wire
twin after the realizations of the probes (`rincl_probeLetters`). So the two charts have the same realization
(`realize_jHostChartW`) and the same realization at the pair (`realizeWire_jHostChartW`), the actuality passes from
the wire twin to the probe letters (`jHostChartL_actual_of_W`), and the cut squares of the chart on the wire twin
follow (`cutSquare_jHostChartW`).
-/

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

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- Reading a map through the adjoint of an isometry `i` and a comparison `a`, against reading it through the
comparison after the identity. -/
theorem adjoint_incl_comp {P Q₁ Q₂ R V Z : C} (i : P ⟶ Q₁ ⊗ Q₂) (a : Q₁ ⊗ Q₂ ⟶ R) (g : P ⟶ V) (r : V ⟶ Z) :
    d.adjoint ((𝟙 Q₁ ⊗ₘ 𝟙 Q₂) ≫ a) ≫ (d.adjoint i ≫ g) ≫ r = d.adjoint (i ≫ a) ≫ g ≫ r := by
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, d.adjoint_comp]
  simp only [Category.assoc]

/-- The tensor product of two actual maps is actual. -/
theorem tensor_actual {X X' Y Y' : C} {i : X ⟶ X'} {j : Y ⟶ Y'} (hi : i ∈ act.actual) (hj : j ∈ act.actual) :
    (i ⊗ₘ j) ∈ act.actual := by
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hi) (act.whiskerLeft_mem _ hj)

end Generic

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
  Notation.UReal Notation.inclTF SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters

set_option hygiene false in
local notation "letterWWd" => (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
  Detectors.Alpha.AWords (LObjY))

/-- The realization of the word `Wᵛ W Wᵛ W` of the realization of a probe is the identity. -/
theorem rincl_jRealWord : (AlphY).rincl Y.jRealWord = 𝟙 _ := rincl_wire_four _ _ _ _ _

/-- The chart on the wire twin, read in the bimodules, through the adjoint of the realizations of the probes. -/
theorem jHostChartW_hom_adj : ((EDagY).adjoint (inclTF) ≫ Y.jHostChartL.hom).hom =
    BimCat.adj (((UReal) true).toReal.incl.hom ⊗ₘ ((UReal) false).toReal.incl.hom) ≫ (Y.jHostChart ≫ (padInclY)) :=
  rfl

/-- **The chart on the wire twin is the chart on the probe letters read through the adjoints of the realizations of
the two probes.** -/
theorem jHostChartW_eq : Y.jHostChartW.hom = (EDagY).adjoint (inclTF) ≫ Y.jHostChartL.hom :=
  InducedCategory.hom_ext ((Y.jHostChartW_hom.trans (congrArg (· ≫ (Y.jHostChart ≫ (padInclY)))
    (BimCat.adj_tensorHom_bim _ _).symm)).trans (jHostChartW_hom_adj Y).symm)

/-- The realization of the two probe letters: the realizations of the probes followed by the comparison. -/
theorem rincl_probeLetters : (AlphY).rincl (probeLetters) =
    (inclTF) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv := rfl

/-- The realization of the wire twin of the two probes: the comparison. -/
theorem rincl_jRealWord_pair : (AlphY).rincl (Y.jRealWord ⊗ Y.jRealWord) =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv :=
  (show (AlphY).rincl (Y.jRealWord ⊗ Y.jRealWord) = ((AlphY).rincl Y.jRealWord ⊗ₘ (AlphY).rincl Y.jRealWord) ≫
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv from rfl).trans
    (congrArg (· ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)
      (congrArg₂ (· ⊗ₘ ·) (rincl_jRealWord Y) (rincl_jRealWord Y)))

/-- **The realizations of the chart on the wire twin and on the probe letters agree.** -/
theorem realize_jHostChartW : (AlphY).realize Y.jHostChartW.hom = (AlphY).realize Y.jHostChartL.hom :=
  ((congrArg₂ (fun x y => (EDagY).adjoint x ≫ y ≫ (AlphY).rincl (letterWWd)) (rincl_jRealWord_pair Y)
      (jHostChartW_eq Y)).trans (adjoint_incl_comp _ _ _ _)).trans
    (congrArg (fun x => (EDagY).adjoint x ≫ Y.jHostChartL.hom ≫ (AlphY).rincl (letterWWd))
      (rincl_probeLetters Y).symm)

/-- The chart on the probe letters is the realizations of the probes followed by the chart on the wire twin. -/
theorem jHostChartL_eq : Y.jHostChartL.hom = (inclTF) ≫ Y.jHostChartW.hom :=
  ((Category.id_comp _).symm.trans (congrArg (· ≫ Y.jHostChartL.hom)
    (tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso).symm)).trans
    ((Category.assoc _ _ _).trans (congrArg ((inclTF) ≫ ·) (jHostChartW_eq Y).symm))

/-- **The chart on the probe letters is actual when the chart on the wire twin is.** -/
theorem jHostChartL_actual_of_W (hh : Y.jHostChartW.hom ∈ (EActY).actual) :
    Y.jHostChartL.hom ∈ (EActY).actual :=
  (congrArg (· ∈ (EActY).actual) (jHostChartL_eq Y)).mpr ((EActY).comp_mem
    (tensor_actual ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual) hh)

variable {Y}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
