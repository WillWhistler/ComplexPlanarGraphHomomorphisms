module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Maps cut by the position of the cell read only at the copied point pair (Section 15)

Lemma 15.17 (`e = l p`, the position of the cell, with `p`, `l` the images of the copied points).

At the cell of a support pair (`RNatCell`), a map of words over the alphabet of the cell whose realization is fixed by
the left action of the position `e` of the cell on its target (`cellPosE`; e.g. a map into the cut wire `S = eW`
followed by its inclusion) reads at the pairs of outer points (`pairReadAll`) as zero off the columns over the copied
point pair `cellPairPt` (`pairReadAll_rSupp_of_cut`). In the reading at the points of the one-slot algebra
(`cellPtRead`) such a map reads as zero at every point but `cellPairPt` (`cellPtRead_cut`), so the action in the middle
of a right action and such a left action is the product of its legs at `cellPairPt` (`cellPtRead_midTensor_cut`).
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- **The copied point pair of the cell** among the pairs of outer points: the reference classes of the left and the
right chart. -/
abbrev cellPairPt (S : ChargedSupportInputs D period pair) : oneSlotPt S :=
  (S.charts.left.referenceClass, S.charts.right.referenceClass)

/-- The copied point pair is the copied tuple of the last two slots. -/
theorem cellPairEquiv_cellPairPt :
    cellPairEquiv Y (cellPairPt S) = cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec :=
  rfl

/-- **A map whose realization is fixed by the position of the cell on its target reads as zero off the columns over
the copied point pair** (Lemma 15.17). -/
theorem pairReadAll_rSupp_of_cut {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hz : (AlphY).realize g.hom ≫ lact (PosEY) _ = (AlphY).realize g.hom)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) W)) (s : oneSlotPt S) (b : Fine.wordTy (YB) ((CBaseY) U))
    (hs : s ≠ cellPairPt S) : pairReadAll Y g u (s, b) = 0 := by
  have hz' : lact (PosEY) _ ≫ (AlphY).realize g.hom = (AlphY).realize g.hom :=
    (lact_natural (PosEY) ((AlphY).realize g.hom)).trans hz
  have h := cellRead_lact_rSupp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (PosEY)
    (cell_extHom_cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
    (cellRead_cellPos_rSupp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv)
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
  rw [hz'] at h
  exact h _ (cellPairEquiv Y s) b fun e => hs ((cellPairEquiv Y).injective (e.trans (cellPairEquiv_cellPairPt Y).symm))

/-- **A map whose realization is fixed by the position of the cell on its target reads at the points of the one-slot
algebra only at the copied point pair** (Lemma 15.17: the left leg acts on the cut wire at the matching
cut). -/
theorem cellPtRead_cut {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hz : (AlphY).realize g.hom ≫ lact (PosEY) _ = (AlphY).realize g.hom) :
    ∀ s, s ≠ cellPairPt S → ∀ x' u, (cellPtRead Y).rd g (s, x') (s, u) = 0 :=
  fun s hs x' u => pairReadAll_rSupp_of_cut Y hg hz (s, x') s u hs

/-- **The action in the middle at the cell is the product of its legs at the copied point pair** (Lemma 15.17): for a
right action `r` and a left action `l` whose realization is fixed by the position of the cell on its target, the
action in the middle of `(a, b)` at a point `t` reads as `R_(t, a) ⊗ L_b`, the right leg cut to the copied point pair
past `Wᵛ` and the left leg at the copied point pair. -/
theorem cellPtRead_midTensor_cut {Wd X₁ X₂ W : Detectors.Alpha.AWords (LObjY)} {r : Wd ⊗ X₁ ⟶ Wd}
    {l : X₂ ⊗ W ⟶ W} (hWd : cellWireWords Y Wd) (h₁ : cellWireWords Y X₁) (h₂ : cellWireWords Y X₂)
    (hW : cellWireWords Y W) (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom) (t : oneSlotPt S)
    (y' y : Fine.wordTy (YB) ((CBaseY) Wd)) (x' x : Fine.wordTy (YB) ((CBaseY) W))
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) :
    (cellPtRead Y).rd (((α_ Wd X₁ X₂).inv ▷ W) ≫ ((r ▷ X₂) ▷ W) ≫ (α_ Wd X₂ W).hom ≫ (Wd ◁ l))
        (t, (cellPtRead Y).pt Wd W y' x')
        (t, (cellPtRead Y).pt (Wd ⊗ (X₁ ⊗ X₂)) W ((cellPtRead Y).pt Wd (X₁ ⊗ X₂) y ((cellPtRead Y).pt X₁ X₂ a b))
          x) =
      (cellPtRead Y).cutRAct r (cellPairPt S) (t, a) y' y * (cellPtRead Y).cutLAct l (cellPairPt S) b x' x :=
  (cellPtRead Y).rd_midTensor_cut hWd h₁ h₂ hW hr hl (cellPairPt S) (cellPtRead_cut Y hl hz) t y' y x' x a b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
