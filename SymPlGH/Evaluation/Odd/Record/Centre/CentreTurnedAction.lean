module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPass
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned host action of the centre on the head letter at the cell (Lemma 15.17)

Lemma 15.17 (the converted action `κ = ρ c`), Lemma 15.17 (the centre point acts on the pair word
by the host product, `λ_C(p_h)`; for a left action `ℓ` the map `ℓ r⁻¹` is its right action), Lemmas 15.17 and 15.16
(the chart of the vacuum is an algebra map).

At the cell, the host acts on the head letter `Wᵛ` by the turned action: the host passes `Wᵛ`
(`hostDetector.pass`), then acts on the right through the leg of the chart of the twisted vacuum (`hostChartU`, the
chart without the middle cut, so that the unit acts at every pin by the junction projection; `hostTurn`). Cut by
the centre projection `e` of a code on the host word (`centreTurn`), its pin reading scaled by `a` is the action of
the coordinates of the opened host word on the head letter (`centreTurnAct`).
It is actual (`hostTurn_actual`, `centreTurn_actual`), fixed by `e` at the pins (`pairReadAll_centreTurn_fix`), so the
range of the code read at its opened word fixes it (`centreTurnAct_range`, the `hrange` of
`centreHostAction_placeAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ιP

/-! ### The turned action of the host on `Wᵛ` -/

/-- **The chart of the twisted vacuum as a map of words**: the letters of the two lifts included into their probes,
then the chart of the host letters on the pad included into `W Wᵛ` (`cellChartPinAW` without the middle cut). -/
def hostChartU : (HostY).obj ⟶ cellW Y ⊗ cellWv Y := (ιP) ≫ Y.jHostChartL

/-- The host chart is actual. -/
theorem hostChartU_actual : (hostChartU Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (cellHostIncl_actual_Y Y) (jHostChartL_actual Y)

/-- **The turned action of the host on `Wᵛ`** (Lemma 15.17 `κ = ρ c`, Lemma 15.17): the host passes `Wᵛ`, then acts on
the right by the leg of the chart of the twisted vacuum. -/
def hostTurn : (HostY).obj ⊗ cellWv Y ⟶ cellWv Y :=
  (BraidedY).hostDetector.pass (cellWv Y) ≫ cellLegR Y (hostChartU Y)

/-- The passage of the host through `Wᵛ` is actual (`cellHostPass_actual`). -/
theorem hostPassWv_actual : ((BraidedY).hostDetector.pass (cellWv Y)).hom ∈ (EActY).actual :=
  cellHostPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm true

/-- **The turned action of the host on `Wᵛ` is actual.** -/
theorem hostTurn_actual : (hostTurn Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (hostPassWv_actual Y) (cellLegR_actual Y (hostChartU_actual Y))

/-- **The turned action of the centre**: the centre projection on the host, then the turned action. -/
def centreTurn (e : (HostY).obj ⟶ (HostY).obj) : (HostY).obj ⊗ cellWv Y ⟶ cellWv Y := (e ▷ cellWv Y) ≫ hostTurn Y

/-- The turned action of an actual map is actual. -/
theorem centreTurn_actual {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) :
    (centreTurn Y e).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ he) (hostTurn_actual Y)

/-- **The turned action of the coordinates of the opened host word on the head letter**: the pin
reading of the turned action of the centre, scaled by `a`. -/
def centreTurnAct (a : ℂ) (e : (HostY).obj ⟶ (HostY).obj) :
    openedIdx S (keptWord Y (HostY).obj) → Matrix (Fin q) (Fin q) ℂ :=
  Codes.pinReadAct a (pairReadAll Y (centreTurn Y e)) (cellAppendEquiv Y (HostY).obj (cellWv Y))
    (cellKeptEquiv Y (HostY).obj) (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm

/-- The centre projection beside `Wᵛ` reads as the projection beside the letter. -/
theorem pairReadAll_whiskerRight_besideLetter {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) :
    pairReadAll Y (e ▷ cellWv Y) =
      Codes.besideLetter (pairReadAll Y e) (cellAppendEquiv Y (HostY).obj (cellWv Y)) := by
  ext m n
  exact pairReadAll_whiskerRight_apply Y he (show cellWireWords Y (cellWv Y) from rfl) m n

/-- **The turned action of the centre is fixed by the centre projection**, read at the pins. -/
theorem pairReadAll_centreTurn_fix {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) :
    pairReadAll Y (centreTurn Y e) =
      pairReadAll Y (centreTurn Y e) *
        Codes.besideLetter (pairReadAll Y e) (cellAppendEquiv Y (HostY).obj (cellWv Y)) := by
  have hm : (e ▷ cellWv Y) ≫ centreTurn Y e = centreTurn Y e :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hostTurn Y)
      ((MonoidalCategory.comp_whiskerRight e e (cellWv Y)).symm.trans (congrArg (· ▷ cellWv Y) hee)))
  have hw : (e ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ he
  have hc := pairReadAll_comp Y hw (centreTurn_actual Y he)
  exact (congrArg (pairReadAll Y) hm).symm.trans (hc.trans
    (congrArg (pairReadAll Y (centreTurn Y e) * ·) (pairReadAll_whiskerRight_besideLetter Y he)))

variable {Y} in
/-- **The range law of the turned action of the coordinates** (`hrange` of `centreHostAction_placeAction`): the
range of a code of the cell on the host word, read at its opened word, fixes the turned action of the centre. -/
theorem centreTurnAct_range {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u) (a : ℂ)
    (v : openedIdx S (keptWord Y (HostY).obj)) :
    ∑ w, (K.embR * K.embRᴴ) w v • centreTurnAct Y a e w = centreTurnAct Y a e v := by
  refine (congrArg (fun M : Matrix (openedIdx S (keptWord Y (HostY).obj)) (openedIdx S (keptWord Y (HostY).obj)) ℂ =>
    ∑ w, M w v • centreTurnAct Y a e w) K.embR_range).trans ?_
  exact Codes.pinReadAct_range a (cellAppendEquiv Y (HostY).obj (cellWv Y)) (cellKeptEquiv Y (HostY).obj)
    (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm
    (fun p p' o z h => pairReadAll_pinDiag Y (centreTurn_actual Y K.he) h o z)
    (fun p p' h h' hp => pairReadAll_pinDiag Y K.he hp h h')
    (pairReadAll_centreTurn_fix Y K.he K.e_idem) v

end RNatCell

end SymPlGH.Evaluation.Odd.Record
