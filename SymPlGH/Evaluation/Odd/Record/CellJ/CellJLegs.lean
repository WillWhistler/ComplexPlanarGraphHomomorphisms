module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The legs of the action in the middle at the cell from a chart of the host letters (Section 15)

Lemma 15.17 (act on W^v e and eW in the middle by the C-actions), Lemma 15.17 (the two C legs act by the right action
on S^v and the left action on S at the matching cut), Section 15 (the action of `E = M Mᵛ` on `M` by contracting
`Mᵛ M`).

At the cell of a support pair (`RNatCell`), the words of the letters `W`, `Wᵛ` of a list (`cellWireWordOf`) have the
list as realization word; the wire twin of the word of two probes is `jHostWire`. From a chart `χ` of a word `H` into
`W Wᵛ`, the left leg `cellLegL χ : H W → W` contracts `Wᵛ W` by the evaluation `cupᵛ` and cuts by the position `e` of
the cell on the left, the right leg `cellLegR χ : Wᵛ H → Wᵛ` contracts `Wᵛ W` and cuts by `e` on the right
(`S = eW`, `Sᵛ = Wᵛe`). Both are actual when the chart is (`cellLegL_actual`, `cellLegR_actual`), and the left leg is
fixed by the position of the cell on `W` (`cellLegL_lact`, `cellLegL_cut`): the premise `hz` of `cellMidAct_eq`. So the
action in the middle of the legs of an actual chart is the product action of the legs (`cellLegs_midAct_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.EDagY

/-- **The word of the letters `W`, `Wᵛ` of a list.** -/
def cellWireWordOf : List Bool → Detectors.Alpha.AWords (LObjY)
  | [] => 𝟙_ _
  | b :: l => FreeMonoidalCategory.of (Sum.inl b) ⊗ cellWireWordOf l

/-- The word of a list of wire letters is a wire word. -/
theorem cellWireWordOf_wire : ∀ l : List Bool, cellWireWords Y (cellWireWordOf Y l)
  | [] => trivial
  | _ :: l => ⟨rfl, cellWireWordOf_wire l⟩

/-- **The wire twin of the word of two probes**: the words of the realization words of the two probes. -/
abbrev jHostWire : Detectors.Alpha.AWords (LObjY) :=
  cellWireWordOf Y [true, false, true, false] ⊗ cellWireWordOf Y [true, false, true, false]

/-- The host wire word is a wire word. -/
theorem jHostWire_wire : cellWireWords Y (jHostWire Y) :=
  ⟨cellWireWordOf_wire Y _, cellWireWordOf_wire Y _⟩

/-- **The evaluation of `Wᵛ W`**: the adjoint of the cup. -/
abbrev cellCapWvW : cellWv Y ⊗ cellW Y ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk ((EDagY).adjoint (ExtCY).cup)

/-- The left action of the position of the cell on `W`. -/
abbrev cellPosL : cellW Y ⟶ cellW Y := InducedCategory.homMk (lact (PosEY) _)

/-- The right action of the position of the cell on `Wᵛ`. -/
abbrev cellPosR : cellWv Y ⟶ cellWv Y := InducedCategory.homMk (ract (PosEY) _)

/-- **The left leg from a chart** `χ : H → W Wᵛ`: `χ` beside `W`, `Wᵛ W` contracted, cut by the position on the
left. -/
def cellLegL {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : H ⊗ cellW Y ⟶ cellW Y :=
  (χ ▷ cellW Y) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫ (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom ≫
    cellPosL Y

/-- **The right leg from a chart** `χ : H → W Wᵛ`: `χ` beside `Wᵛ`, `Wᵛ W` contracted, cut by the position on the
right. -/
def cellLegR {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : cellWv Y ⊗ H ⟶ cellWv Y :=
  (cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom ≫
    cellPosR Y

/-- The cap of `Wᵛ W` is actual. -/
theorem cellCapWvW_actual : (cellCapWvW Y).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (ExtCY).cup_actual

/-- The left position map is actual. -/
theorem cellPosL_actual : (cellPosL Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    ((EActY).comp_mem ((EActY).whiskerRight_mem _
      (cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw))
      ((EActY).leftUnitor_mem _))

/-- The right position map is actual. -/
theorem cellPosR_actual : (cellPosR Y).hom ∈ (EActY).actual := by
  have hri : (ρ_ (Detectors.Alpha.aread (LObjY) (cellWv Y))).inv ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  exact (EActY).comp_mem hri
    ((EActY).comp_mem ((EActY).whiskerLeft_mem _
      (cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw))
      ((EActY).rightUnitor_mem _))

/-- **The left leg of an actual chart is actual.** -/
theorem cellLegL_actual {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (cellLegL Y χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ hχ) ((EActY).comp_mem ((EActY).associator_mem _ _ _)
    ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellCapWvW_actual Y))
      ((EActY).comp_mem ((EActY).rightUnitor_mem _) (cellPosL_actual Y))))

/-- **The right leg of an actual chart is actual.** -/
theorem cellLegR_actual {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (cellLegR Y χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerLeft_mem _ hχ)
    ((EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellCapWvW_actual Y))
        ((EActY).comp_mem ((EActY).leftUnitor_mem _) (cellPosR_actual Y))))

/-- **The left leg is fixed by the position of the cell on `W`.** -/
theorem cellLegL_lact {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    (cellLegL Y χ).hom ≫ lact (PosEY) _ = (cellLegL Y χ).hom := by
  have e : lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y)) ≫ lact (PosEY) _ = lact (PosEY) _ :=
    (lact_comp (PosEY) (PosEY) _).trans (congrArg (fun o => lact o _)
      (cellPosE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw))
  have hL : (cellLegL Y χ).hom = ((χ ▷ cellW Y) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y)).hom ≫
      (cellW Y ◁ cellCapWvW Y) ≫ (ρ_ (cellW Y)).hom).hom ≫ lact (PosEY) _ := by
    unfold cellLegL
    simp only [InducedCategory.comp_hom, Category.assoc]
    rfl
  rw [hL]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e)

/-- **The left leg reads only at the copied point pair** (the premise `hz` of `cellMidAct_eq`). -/
theorem cellLegL_cut {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom :=
  ((AlphY).realize_comp_lact (cellLegL Y χ).hom (PosEY)).symm.trans
    (congrArg (AlphY).realize (cellLegL_lact Y χ))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
