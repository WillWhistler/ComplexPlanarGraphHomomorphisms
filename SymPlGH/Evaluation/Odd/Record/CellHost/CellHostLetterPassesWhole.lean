module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through the letters for the twisted host product (Lemma 15.17)

Lemma 15.17, Section 15 (the structural maps of the twisted host are natural for the
passages through `W` and `Wᵛ`), Section 15.

The passages of the uncut host of the cell through `W` and `Wᵛ` are passages of the host word with the identity as
projection and the unscaled product and unit of the twisted host of the two vacua (`RNatCell.hostLetterPassesWhole`):
the host passes its product through every letter, so it passes the unscaled product, which differs by the nonzero
product of the scales of the two vacua (`cellHostPass_mul₀_words`), and it flips its unscaled unit
(`cellHostPass_unit₀`).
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

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.HostY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.CHPY

/-- The passage of the host through a wire letter passes the unscaled product of the twisted host, as a natural map
of passages. -/
theorem hostPass_mul₀ (b : Bool) : ObjNatural (((CHPY) b).tensorLeft ((CHPY) b)) ((CHPY) b) (Mul₀Y).hom :=
  Detectors.Alpha.objNatural_areadPassage (cellHostPass_mul₀_words Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b)

/-- **The passage of the host through a wire letter passes the unscaled product of the twisted host.** -/
theorem hostPass_natMul₀ (b : Bool) : ((Mul₀Y).hom ▷ (ExtCY).letter b) ≫ ((CHPY) b).map =
    pairPass ((CHPY) b).map ≫ ((ExtCY).letter b ◁ (Mul₀Y).hom) :=
  hostPass_mul₀ Y b

set_option maxHeartbeats 330000 in
/-- **The passage of the host through a wire letter flips the unscaled unit of the twisted host.** -/
theorem hostPass_natUnit₀ (b : Bool) : ((Unit₀Y).hom ▷ (ExtCY).letter b) ≫ ((CHPY) b).map =
    (λ_ ((ExtCY).letter b)).hom ≫ (ρ_ ((ExtCY).letter b)).inv ≫ ((ExtCY).letter b ◁ (Unit₀Y).hom) :=
  (cellHostPass_unit₀ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm b).trans (Category.assoc _ _ _)

/-- **The passages of the host of the cell through the letters `W` and `Wᵛ` for the twisted host product**
(Lemma 15.17): the passages of the uncut host, with the identity as projection, passing the
unscaled product of the twisted host and flipping its unscaled unit, the passage through `Wᵛ` the genuine mate of the
passage through `W`. -/
def hostLetterPassesWhole :
    LetterPasses (AlphY) (HostY).obj (InducedCategory.Hom.hom (𝟙 ((HostY).obj : Detectors.Alpha.AWords (LObjY))))
      (𝟙 _) (Mul₀Y).hom (Unit₀Y).hom where
  pass := CHPY
  pass_actual := Y.centrePass_actual
  natE _ := Detectors.id_cut_natural _
  natPi _ := Detectors.id_cut_natural _
  natMul := hostPass_natMul₀ Y
  natUnit := hostPass_natUnit₀ Y
  mate := Y.centrePass_mate

open scoped Notation.BraidedY

/-- The passage of the host through a letter is the passage of the twisted host through it, read in the category of
the letters. -/
theorem hostLetterPassesWhole_map (b : Bool) :
    ((hostLetterPassesWhole Y).pass b).map =
      ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom :=
  rfl

/-- **The passage through a letter cut by the identity projection is the passage of the host through the letter.** -/
theorem letterHostPass_hostLetterPassesWhole (b : Bool) :
    letterHostPass Y (hostLetterPassesWhole Y) b =
      (BraidedY).hostDetector.pass ((onePairRead Y).evalTree (.letter b)).obj :=
  (treeHostCab_letter Y (hostLetterPassesWhole Y) b).symm.trans
    ((treeHostCab_eq_detector Y (BraidedY).hostDetector (hostLetterPassesWhole Y) (Category.id_comp _)
      (hostLetterPassesWhole_map Y) (.letter b)).trans
      ((congrArg (· ≫ (BraidedY).hostDetector.pass ((onePairRead Y).evalTree (.letter b)).obj)
        (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
