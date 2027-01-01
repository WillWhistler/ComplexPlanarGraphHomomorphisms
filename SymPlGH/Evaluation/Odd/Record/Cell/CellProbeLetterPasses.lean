module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the word of the two probes through the letters (Lemma 15.17)

Lemma 15.17 (the passages of the word of a code of the cell through `W` and `Wᵛ`: unitary,
actual, keeping the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate
of the passage through `W`), Lemma 15.17 (the host `C = P_t ⊗_τ P_f`), Lemma 15.16 (the joint crossing is the identity
through `W` and `Wᵛ`).

At the cell of a support pair (`RNatCell`), on the word `P_t P_f` of the two probes:

* `probeLetterPasses`: **the passages of the word of the two probes through `W` and `Wᵛ`** (`LetterPasses`), the
  chains of the two probes in turn, with the projection and the range `1`, the product and the unit of the host.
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.HostCY

/-- The word `P_t P_f` of the two probes over the alphabet of the cell. -/
abbrev probeWordY : Detectors.Alpha.AWords (LObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))

/-- **The passage of the word of the two probes through a letter**: the chains of the two probes in turn. -/
def probeLetterPass (c : Bool) :
    Passage (EDagY) (Detectors.Alpha.aread (LObjY) Y.probeWordY) ((ExtCY).letter c) :=
  QPY c

/-- The passage of the word of the two probes through each letter is actual. -/
theorem probeLetterPass_actual (c : Bool) : (Y.probeLetterPass c).map ∈ (EActY).actual := by
  have h := cellProbe_letterActual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  exact ChainData.tensorLeft_actual (h true c) (h false c)

/-- The passage of the word of the two probes through each letter passes the product of the host. -/
theorem probeLetterPass_natMul (c : Bool) :
    ObjNatural ((Y.probeLetterPass c).tensorLeft (Y.probeLetterPass c)) (Y.probeLetterPass c)
      (HostCY).mul :=
  cellJHostMul_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c

/-- The passage of the word of the two probes through each letter flips the unit of the host. -/
theorem probeLetterPass_natUnit (c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtCY).letter c)) (Y.probeLetterPass c) (HostCY).unit :=
  cellJHostUnit_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c

/-- The passage of the word of the two probes through `Wᵛ` is the genuine mate of the passage through `W`. -/
theorem probeLetterPass_mate : CupPasses (ExtCY).cup (Y.probeLetterPass false) (Y.probeLetterPass true) := by
  have h := fun k => (Alpha.side_laws (ExtCY) k).mate
  exact Fine.cupPasses_tensorLeft (h true) (h false)

/-- The passage of the word of the two probes through each letter keeps the identity. -/
theorem probeLetterPass_natId (c : Bool) :
    (𝟙 (Detectors.Alpha.aread (LObjY) Y.probeWordY) ▷ (ExtCY).letter c) ≫ (Y.probeLetterPass c).map =
      (Y.probeLetterPass c).map ≫ ((ExtCY).letter c ◁ 𝟙 (Detectors.Alpha.aread (LObjY) Y.probeWordY)) :=
  (congrArg (· ≫ (Y.probeLetterPass c).map) (MonoidalCategory.id_whiskerRight _ _)).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg ((Y.probeLetterPass c).map ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)))

/-- The passage of the word of the two probes through each letter flips the unit of the host, unitors written out. -/
theorem probeLetterPass_unitFlip (c : Bool) :
    ((HostCY).unit ▷ (ExtCY).letter c) ≫ (Y.probeLetterPass c).map =
      (λ_ ((ExtCY).letter c)).hom ≫ (ρ_ ((ExtCY).letter c)).inv ≫ ((ExtCY).letter c ◁ (HostCY).unit) :=
  (Y.probeLetterPass_natUnit c).trans (Category.assoc _ _ _)

/-- **The passages of the word of the two probes through `W` and `Wᵛ`** (Lemma 15.17): the chains of
the two probes in turn, keeping the projection and the range `1`, passing the product of the host and flipping its
unit, the passage through `Wᵛ` the genuine mate of the passage through `W`. -/
def probeLetterPasses :
    LetterPasses (AlphY) Y.probeWordY (𝟙 _) (𝟙 _) (HostCY).mul (HostCY).unit where
  pass := Y.probeLetterPass
  pass_actual := Y.probeLetterPass_actual
  natE := Y.probeLetterPass_natId
  natPi := Y.probeLetterPass_natId
  natMul := Y.probeLetterPass_natMul
  natUnit := Y.probeLetterPass_unitFlip
  mate := Y.probeLetterPass_mate

end RNatCell

end SymPlGH.Evaluation.Odd.Record
