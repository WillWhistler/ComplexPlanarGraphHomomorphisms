module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned one-letter actions of the host at the cell (Lemma 15.17)

Section 15 (the passage of the host is the cable of the strands of its two
vacua), Lemma 15.17.

* `RNatCell.cellBlockLetterActs`: **the block data of the cell** for a record of vacua over the datum with the wire:
  the realized passages of the two blocks through `d` and `dᵛ` and the realized charts of the blocks into the middle
  pair; its turned actions are the realizations of `cellTurnD`, `cellTurnDv` (`heq_realNat_turnD`,
  `heq_realNat_turnDv`);
* `RNatCell.cellSideRU`: **the left action of the host on `d`**, the turned action of the second block followed by
  that of the first; it is realized as the record action `turnedSideRU` (`heq_realNat_cellSideRU`);
* `RNatCell.cellSideLU`: **the right action of the host on `dᵛ`**, the turned right action of the first block followed
  by that of the second; it is realized as the record action `turnedSideLU` (`heq_realNat_cellSideLU`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY



variable (Xv : RecordDatum.RecordVacua (RLaws))

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

/-- **The left action of the host on the letter `d`** over the alphabet of the cell: the turned action of the second
block, then that of the first. -/
abbrev cellSideRU : (blockWord Y true ⊗ blockWord Y false) ⊗ wireListWord Y [true] ⟶ wireListWord Y [true] :=
  tensorAct (cellTurnD Y true) (cellTurnD Y false)

include hcup in
/-- The right side action is actual. -/
theorem cellSideRU_actual : (cellSideRU Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).comp_mem
    ((EActY).whiskerLeft_mem _ (cellTurnD_actual Y hcup false)) (cellTurnD_actual Y hcup true))

/-- The realized identity of a block beside the letter `x` is the realized projection of the block beside `x`. -/
theorem heq_realNat_id_blockWire (b x : Bool) :
    HEq (realNat Y N R' X E hK hO (𝟙 (blockWord Y b ⊗ wireListWord Y [x])) ((EActY).id_mem _))
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b)
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [x])))) := by
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have h1 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [x])) ∈ (EActY).actual := (EActY).id_mem _
  have e := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom_id _ _).symm ((EActY).id_mem _)
    (actual_tensorHom_cell Y h0 h1)).trans (realNat_tensorHom Y N R' X E hK hO h0 h1)
  refine (heq_of_eq e).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  rw [realNat_id_wireSingle Y N R' X E hK hO x]
  rfl

/-- **A realized map out of a block beside a letter absorbs the projection of the block.** -/
theorem ocomp_realNat_blockE {b x : Bool} {W : Detectors.Alpha.AWords (LObjY)}
    {g : blockWord Y b ⊗ wireListWord Y [x] ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg)
        (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [x])))) =
      realNat Y N R' X E hK hO g hg := by
  have e := (ocomp_realNat Y N R' X E hK hO ((EActY).id_mem _) hg).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp g) _ hg)
  refine Eq.trans ?_ e
  exact congrArg (RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg))
    (eq_of_heq (heq_realNat_id_blockWire Y N R' X E hK hO b x)).symm

/-! ### The right action of the host on `dᵛ` -/

/-- **The right action of the host on the letter `dᵛ`** over the alphabet of the cell: the turned right action of the
first block, then that of the second. -/
abbrev cellSideLU : wireListWord Y [false] ⊗ (blockWord Y true ⊗ blockWord Y false) ⟶ wireListWord Y [false] :=
  (α_ (wireListWord Y [false]) (blockWord Y true) (blockWord Y false)).inv ≫
    (cellTurnDv Y true ▷ blockWord Y false) ≫ cellTurnDv Y false

include hcup in
/-- The left side action is actual. -/
theorem cellSideLU_actual : (cellSideLU Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) ((EActY).comp_mem
    ((EActY).whiskerRight_mem _ (cellTurnDv_actual Y hcup true)) (cellTurnDv_actual Y hcup false))

/-- The realized identity of a letter `x` beside a block is the realized projection of the block beside `x`. -/
theorem heq_realNat_id_wireBlock (x b : Bool) :
    HEq (realNat Y N R' X E hK hO (𝟙 (wireListWord Y [x] ⊗ blockWord Y b)) ((EActY).id_mem _))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [x])))
        (cellBlockE Y N R' X E hK hO b)) := by
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have h1 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [x])) ∈ (EActY).actual := (EActY).id_mem _
  have e := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom_id _ _).symm ((EActY).id_mem _)
    (actual_tensorHom_cell Y h1 h0)).trans (realNat_tensorHom Y N R' X E hK hO h1 h0)
  refine (heq_of_eq e).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  rw [realNat_id_wireSingle Y N R' X E hK hO x]
  rfl

/-- **A realized map out of a letter beside a block absorbs the projection of the block.** -/
theorem ocomp_realNat_wireBlockE {x b : Bool} {W : Detectors.Alpha.AWords (LObjY)}
    {g : wireListWord Y [x] ⊗ blockWord Y b ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [x])))
          (cellBlockE Y N R' X E hK hO b)) =
      realNat Y N R' X E hK hO g hg := by
  have e := (ocomp_realNat Y N R' X E hK hO ((EActY).id_mem _) hg).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp g) _ hg)
  refine Eq.trans ?_ e
  exact congrArg (RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg))
    (eq_of_heq (heq_realNat_id_wireBlock Y N R' X E hK hO x b)).symm

/-- **The realization of a map after the inverse associator** is the realization of the map, along the record words. -/
theorem heq_realNat_assocInv_comp {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : (U ⊗ V) ⊗ W ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).inv ≫ G).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO ((α_ U V W).inv ≫ G) hαG) (realNat Y N R' X E hK hO G hG) := by
  have hG' : ((α_ U V W).hom ≫ (α_ U V W).inv ≫ G).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hαG
  have e := realNat_assoc_comp Y N R' X E hK hO hαG hG'
  have e' := realNat_of_eq Y N R' X E hK hO (Iso.hom_inv_id_assoc (α_ U V W) G) hG' hG
  exact ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e.symm)).trans (heq_of_eq e')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
