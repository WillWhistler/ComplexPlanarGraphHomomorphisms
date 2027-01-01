module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the left leg of the chart on the wire twin of the two probes kills the atoms off the vacuum (Lemma 15.17)

Lemmas 15.16 and 15.17
(the realizations of the probes in `Wᵛ W Wᵛ W` are isometries).

At the cell of a support pair, for the chart `jHostChartW` of the host letters on the wire twin of the two probes and
the unit `hostWireUnit` of the host followed by the realizations of the two probes:

* `hostWireUnit_jHostChartW`: the unit on the wire twin through the chart on the wire twin is the unit on the probe
  letters through the chart on the probe letters (the realizations are isometries, `inclTF_iso_hom`);
* `hostWireUnit_jHostChartW_gram`: sent through the chart and back it is moved by the position of the cell;
* `jHostChartW_midTrace_kills`: **the trace of the left leg of the action in the middle from `jHostChartW` kills the
  columns of every hermitian matrix killing the unit on the wire twin read at the copied point pair.**
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### Isometries before a chart -/

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A state through a section `i` of `i'` and then through `i'` is the state. -/
theorem state_iso_cancel {X X' W : C} (u : 𝟙_ C ⟶ X) (i : X ⟶ X') (i' : X' ⟶ X) (h : i ≫ i' = 𝟙 X)
    (g : X ⟶ W) : (u ≫ i) ≫ (i' ≫ g) = u ≫ g := by
  rw [Category.assoc, reassoc_of% h]

end Generic

section BimIso

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A state through an isometry `i`, its adjoint and a map `g`, with `g gᴴ` moving the state by `e`**: sent back
through `gᴴ` and `i`, the state followed by `i` is moved by `e`. -/
theorem state_iso_gram {X X' W : BimCat F} (u : 𝟙_ (BimCat F) ⟶ X) (i : X ⟶ X') (i' : X' ⟶ X)
    (hi' : BimCat.adj i = i') (h : i ≫ i' = 𝟙 X) (g : X ⟶ W) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (hg : u ≫ g ≫ BimCat.adj g = e ≫ u) : (u ≫ i) ≫ (i' ≫ g) ≫ BimCat.adj (i' ≫ g) = e ≫ u ≫ i := by
  subst hi'
  rw [BimCat.adj_comp_bim', BimCat.adj_adj_host]
  simp only [Category.assoc]
  rw [reassoc_of% h, reassoc_of% hg]

end BimIso

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY


/-! ### The chart of the host letters on the wire twin of the two probes -/

open scoped Notation.UReal Notation.inclTF

/-- **The unit of the host on the wire twin of the two probes**: the unit `η_R ⊗ η_L` followed by the realizations
of the two probes in `Wᵛ W Wᵛ W`. -/
def hostWireUnit : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jRealWord ⊗ Y.jRealWord :=
  hostLetterUnit (Y := Y) ≫ InducedCategory.homMk (inclTF)

/-- The unit of the host on the wire is actual. -/
theorem hostWireUnit_actual : (hostWireUnit Y).hom ∈ (EActY).actual := by
  have hincl := Detectors.Alpha.actual_tensorHom (EActY) ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual
  exact (EActY).comp_mem hostLetterUnit_actual hincl

/-- The realizations of the two probes followed by their adjoints are the identity, in the bimodules. -/
theorem inclTF_iso_hom : (inclTF).hom ≫ (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ
    BimCat.adj ((UReal) false).toReal.incl.hom) = 𝟙 _ := by
  have ht := congrArg (fun f => f.hom) ((UReal) true).toReal.incl_iso
  have hf := congrArg (fun f => f.hom) ((UReal) false).toReal.incl_iso
  exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·) ht hf).trans (MonoidalCategory.id_tensorHom_id _ _))

/-- **The unit of the host on the wire twin sent through the chart on the wire twin is the unit on the probe letters
sent through the chart on the probe letters.** -/
theorem hostWireUnit_jHostChartW : hostWireUnit Y ≫ Y.jHostChartW = hostLetterUnit (Y := Y) ≫ Y.jHostChartL := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  change ((hostLetterUnit (Y := Y)).hom.hom ≫ (inclTF).hom) ≫ ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ
      BimCat.adj ((UReal) false).toReal.incl.hom) ≫ Y.jHostChart ≫ (padInclY)) =
    (hostLetterUnit (Y := Y)).hom.hom ≫ (Y.jHostChart ≫ (padInclY))
  exact state_iso_cancel _ _ _ (inclTF_iso_hom Y) _

/-- **The unit of the host on the wire twin sent through the chart on the wire twin and back is moved by the position
of the cell** (for Lemma 15.17). -/
theorem hostWireUnit_jHostChartW_gram :
    hostWireUnit Y ≫ Y.jHostChartW ≫ (AWY).adjoint Y.jHostChartW = cellPosAW Y ≫ hostWireUnit Y := by
  have h := cellJHostChart_selfGram_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hadj : BimCat.adj (inclTF).hom = BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ
      BimCat.adj ((UReal) false).toReal.incl.hom := BimCat.adj_tensorHom_bim _ _
  have key := state_iso_gram _ (inclTF).hom _ hadj (inclTF_iso_hom Y) _ _ h
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  change ((hostLetterUnit (Y := Y)).hom.hom ≫ (inclTF).hom) ≫
      ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY)) ≫
      BimCat.adj ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫
        Y.jHostChart ≫ (padInclY)) =
    (PosEY).hom ≫ ((hostLetterUnit (Y := Y)).hom.hom ≫ (inclTF).hom)
  exact key.trans (congrArg (· ≫ _) (posE_hom Y).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
