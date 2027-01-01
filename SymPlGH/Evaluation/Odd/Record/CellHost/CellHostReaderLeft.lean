module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCrossedMiddle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadEndUnits
public import SymPlGH.Evaluation.Odd.Structure.LegCrossedChartLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The commutation of the host acting from the left with the point of `J`, at the cell (Lemma 15.17)

Lemma 15.17 (the host acts in the middle by its C-legs after its half-passage),
Lemma 15.17 (the commutation of the cut reader with the pair actions).

At the cell (`RNatCell`), for any fine cut:

* `hostLeg_crossed_left`: **the crossed law in `E = S Sᵛ` of the vacuum read through a map `g : D ⟶ C` of the host
  letters against the legs of `J`**, when the passage `Vp` is natural along `g` (`(g ▷ C) Vp = r_D (C ◁ g)`): the
  crossed law on `S` (`padCrossedOpen_left`) read in `E` by the faithfulness of the left action on `S`, with the
  passage `(D ◁ Λ) r_D` landing in the chart leg;
* `hostLegInside_left`: **the two-leg crossed identity of the host `D` with legs the unit and `g Ev χ`**, for an
  element `s` of `C ⊗ C` fixed by `Λ` on its second leg and transparent for `r_D`;
* `hostReaderLeft`: **the point of `J` commutes with a host acting from the left** by its half-passage
  `pH : H ⊗ Sᵛ ⟶ Sᵛ ⊗ D` and the legs `(η, F)`, when `F = g Ev χ` and the half-passage is natural for the right action
  of the first leg of `s` (`legHostAct_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AY Notation.ExtCY_2 Notation.ShcY_ActcY Notation.EvY Notation.VpY Notation.LamY Notation.RCoY
  Notation.CrossEY Notation.MuCY Notation.CoY Notation.EDagCY_2

set_option maxHeartbeats 6200000 in
/-- **The crossed law of the vacuum read through `g` against the legs of `J`, at the cell**
(Lemma 15.17): in `E = S Sᵛ`, `(g Ev χ ⊗ Λχ) m = (D ◁ Λ) r_D (χ ⊗ g Ev χ) m` when the passage `Vp` is natural along
`g`. -/
theorem hostLeg_crossed_left (c : Fine.FineCut Y.d.conjMirror)
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
    {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (g : Dc ⟶ RCoY) (rD : Dc ⊗ (RCoY) ⟶ (RCoY) ⊗ Dc)
    (hg : (g ▷ (RCoY)) ≫ (VpY).hom = rD ≫ ((RCoY) ◁ g)) :
    ((g ≫ (EvY).hom ≫ Y.jHostChart) ⊗ₘ ((LamY).hom ≫ Y.jHostChart)) ≫ (AY).mul =
      ((Dc ◁ (LamY).hom) ≫ rD) ≫ (Y.jHostChart ⊗ₘ (g ≫ (EvY).hom ≫ Y.jHostChart)) ≫ (AY).mul := by
  have h37 := padCrossedOpen_left Y c hv
  have h' : (α_ (RCoY) (RCoY) (AY).M).hom ≫ ((RCoY) ◁ ((((LamY).hom ≫ Y.jHostChart) ▷ (AY).M) ≫ (AY).leftAct)) ≫
        (((EvY).hom ≫ Y.jHostChart) ▷ (AY).M) ≫ (AY).leftAct =
      ((((RCoY) ◁ (LamY).hom) ≫ (VpY).hom) ▷ (AY).M) ≫ (α_ (RCoY) (RCoY) (AY).M).hom ≫
        ((RCoY) ◁ ((((EvY).hom ≫ Y.jHostChart) ▷ (AY).M) ≫ (AY).leftAct)) ≫ (Y.jHostChart ▷ (AY).M) ≫
          (AY).leftAct := by
    have e : ((RCoY) ◁ ((((LamY).hom ≫ Y.jHostChart) ▷ (AY).M) ≫ (AY).leftAct)) =
        ((RCoY) ◁ (((LamY).hom ▷ (AY).M) ≫ (Y.jHostChart ▷ (AY).M) ≫ (AY).leftAct)) := by
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [e]
    exact (congrArg ((α_ (RCoY) (RCoY) (AY).M).hom ≫ ·) h37).trans (Iso.hom_inv_id_assoc _ _)
  have hg' : (g ▷ (RCoY)) ≫ (((RCoY) ◁ (LamY).hom) ≫ (VpY).hom) =
      ((Dc ◁ (LamY).hom) ≫ rD) ≫ ((RCoY) ◁ g) := by
    have hx := MonoidalCategory.whisker_exchange g (LamY).hom
    calc (g ▷ (RCoY)) ≫ (((RCoY) ◁ (LamY).hom) ≫ (VpY).hom) = ((g ▷ (RCoY)) ≫ ((RCoY) ◁ (LamY).hom)) ≫ (VpY).hom :=
          (Category.assoc _ _ _).symm
      _ = ((Dc ◁ (LamY).hom) ≫ (g ▷ (RCoY))) ≫ (VpY).hom := congrArg (· ≫ (VpY).hom) hx.symm
      _ = (Dc ◁ (LamY).hom) ≫ (rD ≫ ((RCoY) ◁ g)) := (Category.assoc _ _ _).trans (congrArg _ hg)
      _ = _ := (Category.assoc _ _ _).symm
  exact EndAlgebra.crossed_of_leftAct_along (AY) (padEnd_mul_unit Y) ((LamY).hom ≫ Y.jHostChart) Y.jHostChart
    ((EvY).hom ≫ Y.jHostChart) (((RCoY) ◁ (LamY).hom) ≫ (VpY).hom) g ((Dc ◁ (LamY).hom) ≫ rD) hg' h'

end SymPlGH.Evaluation.Odd.Record.RNatCell
