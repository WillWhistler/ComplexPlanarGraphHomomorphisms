module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host word through the letters for the code of the centre of the cell (Lemma 15.17)

Lemma 15.17 (the passages of the word of a code of the cell through `W` and `Wᵛ`: unitary,
actual, keeping the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate
of the passage through `W`), Section 15 (the structural maps are natural for the passages through `W` and `Wᵛ`),
Lemma 15.17 (the code `Z` of the centre on the host), Lemma 15.17.

The code of the centre of the cell is on the host word (`zWordCode`), with the projection the loop projection of the
host (`zWordCode_e`). The passages of the uncut host through `W` and `Wᵛ` are passages of the host word for this code
(`centreLetterPasses`), with the whole host word as their range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.HostY Notation.CHPY

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

/-- The projection of a code of the cell on its word. -/
abbrev eOf (_K : CellWordCode Y U e mu u) : U ⟶ U := e

/-- The unscaled product of a code of the cell on its word. -/
abbrev muOf (_K : CellWordCode Y U e mu u) : U ⊗ U ⟶ U := mu

/-- The unscaled unit of a code of the cell on its word. -/
abbrev uOf (_K : CellWordCode Y U e mu u) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U := u

end CellWordCode

/-- The projection of the code of the centre of the cell is the loop projection of the host. -/
theorem zWordCode_e : (zWordCode Y).eOf = (HostY).regular.loopProj :=
  cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

open scoped Notation.ExtCY_2 Notation.EActY

/-- The passages of the host word through the letters for the code of the centre are actual. -/
theorem centrePass_actual (b : Bool) : ((CHPY) b).map ∈ (EActY).actual :=
  cellHostPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b

set_option maxHeartbeats 6800000 in
/-- The passages of the host word through the letters keep the projection of the code of the centre. -/
theorem centrePass_natE (b : Bool) : ((zWordCode Y).eOf.hom ▷ (ExtCY).letter b) ≫ ((CHPY) b).map =
    ((CHPY) b).map ≫ ((ExtCY).letter b ◁ (zWordCode Y).eOf.hom) := by
  rw [zWordCode_e]
  exact cellHostPass_centre Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b

/-- The passages of the host word through the letters pass the unscaled product of the code of the centre. -/
theorem centrePass_natMul (b : Bool) : ((zWordCode Y).muOf.hom ▷ (ExtCY).letter b) ≫ ((CHPY) b).map =
    pairPass ((CHPY) b).map ≫ ((ExtCY).letter b ◁ (zWordCode Y).muOf.hom) :=
  cellHostPass_centreMul₀ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b

/-- The passages of the host word through the letters flip the unscaled unit of the code of the centre. -/
theorem centrePass_natUnit (b : Bool) : ((zWordCode Y).uOf.hom ▷ (ExtCY).letter b) ≫ ((CHPY) b).map =
    (λ_ ((ExtCY).letter b)).hom ≫ (ρ_ ((ExtCY).letter b)).inv ≫ ((ExtCY).letter b ◁ (zWordCode Y).uOf.hom) :=
  (cellHostPass_unit₀ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b).trans (Category.assoc _ _ _)

/-- The passage of the host word through `Wᵛ` is the genuine mate of the passage through `W`. -/
theorem centrePass_mate : Chains.CupPasses (ExtCY).cup ((CHPY) false) ((CHPY) true) :=
  cellHostPass_mate Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option maxHeartbeats 13200000 in
/-- **The passages of the host word through the letters `W` and `Wᵛ` for the code of the centre of the cell**
(for Lemma 15.17): the passages of the uncut host, actual, keeping the centre projection, passing
the unscaled product of the centre and flipping its unscaled unit, the passage through `Wᵛ` the genuine mate of the
passage through `W`; their range is the whole host word. -/
def centreLetterPasses :
    LetterPasses (AlphY) (HostY).obj (zWordCode Y).eOf.hom (𝟙 _) (zWordCode Y).muOf.hom (zWordCode Y).uOf.hom where
  pass := CHPY
  pass_actual := Y.centrePass_actual
  natE := Y.centrePass_natE
  natPi b := by
    rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  natMul := Y.centrePass_natMul
  natUnit := Y.centrePass_natUnit
  mate := Y.centrePass_mate

end RNatCell

end SymPlGH.Evaluation.Odd.Record
