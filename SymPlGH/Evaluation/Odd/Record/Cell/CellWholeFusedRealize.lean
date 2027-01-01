module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedHrec
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedTwist
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The whole turned left action of the host of the cell on the pair word `d ⊗ dᵛ` is one realization
(Lemma 15.17)

Lemma 15.17.

On the side `true`, the whole turned left action of the host on `d ⊗ dᵛ`, built from the realized turned action
`cellSideRU` and the realized projection of a host map `e` on the two blocks, is the realization of the single cell map
`cellWholeLactT e` (`RNatCell.heq_realNat_cellWholeLactT`); likewise the right action (`cellWholeRactT`). Its value at
the unit is therefore pinned with the pinned readings of that map as blocks (`unitValC_realNat_eq_sum_pairReadAll`).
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
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A reading of a map carried to a map equal up to its words**: the blocks are reindexed along the words. -/
theorem unitValC_pins_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {F : R.OMap u v}
    {G : R.OMap u' v'} (h : HEq F G) {T : Type} [Fintype T] (ρ : T → Matrix R.Reg R.Reg ℂ)
    (P : T → Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') ℂ)
    (hG : R.unitValC laws G = ∑ s, ρ s ⊗ₖ P s) :
    R.unitValC laws F = ∑ s, ρ s ⊗ₖ (P s).submatrix (Equiv.cast (congrArg (WordIdx R.letterDim) hv))
      (Equiv.cast (congrArg (WordIdx R.letterDim) hu)) := by
  subst hu hv
  cases h
  simpa using hG

end RecordDatum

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

variable (hcup : cupWire Y ∈ (EActY).actual)

/-- The realization of a right whiskering by an identity. -/
theorem heq_realNat_whiskerRight_id {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (U : Detectors.Alpha.AWords (LObjY)) (hW : (g ▷ U).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO (g ▷ U) hW) (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg)
      (realNat Y N R' X E hK hO (𝟙 U) ((EActY).id_mem _))) :=
  (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id g U).symm hW
    (actual_tensorHom_cell Y hg ((EActY).id_mem _))).trans
      (realNat_tensorHom Y N R' X E hK hO hg ((EActY).id_mem _)))).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of a left whiskering by an identity. -/
theorem heq_realNat_whiskerLeft_id (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) (hW : (U ◁ g).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO (U ◁ g) hW) (RecordDatum.otensor (RLaws)
      (realNat Y N R' X E hK hO (𝟙 U) ((EActY).id_mem _)) (realNat Y N R' X E hK hO g hg)) :=
  (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom U g).symm hW
    (actual_tensorHom_cell Y ((EActY).id_mem _) hg)).trans
      (realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) hg))).trans (RecordDatum.heq_ocast _ _ _)

open scoped Notation.HB Notation.wT Notation.wF

/-- **The whole turned left action of the host on `d ⊗ dᵛ` as a cell map**: the projection `e` of the host, then the
action `cellSideRU` on `d`, beside `dᵛ`. -/
abbrev cellWholeLactT (e : HB ⟶ HB) : HB ⊗ (wT ⊗ wF) ⟶ wT ⊗ wF :=
  (α_ HB wT wF).inv ≫ (((e ▷ wT) ≫ cellSideRU Y) ▷ wF)

include hcup in
/-- The whole turned left action of an actual map is actual. -/
theorem cellWholeLactT_actual {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) :
    (cellWholeLactT Y e).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
    ((EActY).whiskerRight_mem _ ((EActY).comp_mem ((EActY).whiskerRight_mem _ he) (cellSideRU_actual Y hcup)))

include hcup in
/-- **The realization of the whole turned left action on `d ⊗ dᵛ`** is the realized action `cellSideRU` after the
realized projection beside `d`, beside the identity of `dᵛ`. -/
theorem heq_realNat_cellWholeLactT {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO (cellWholeLactT Y e) (cellWholeLactT_actual Y hcup he))
      (RecordDatum.otensor (RLaws)
        (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E HB wT).symm rfl
            (realNat Y N R' X E hK hO (cellSideRU Y) (cellSideRU_actual Y hcup)))
          (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he)
            (RecordDatum.oid (RLaws) (cellWord Y N R' X E wT))))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E wF))) := by
  have hS := cellSideRU_actual Y hcup
  have heT : (e ▷ wT).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ he
  have hF : ((e ▷ wT) ≫ cellSideRU Y).hom ∈ (EActY).actual := (EActY).comp_mem heT hS
  have hW : (((e ▷ wT) ≫ cellSideRU Y) ▷ wF).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hF
  have a := heq_realNat_assocInv_comp Y N R' X E hK hO hW (cellWholeLactT_actual Y hcup he)
  have w := heq_realNat_whiskerRight_id Y N R' X E hK hO hF wF hW
  have c := (ocomp_realNat Y N R' X E hK hO heT hS).symm
  have w2 := heq_realNat_whiskerRight_id Y N R' X E hK hO he wT heT
  have iT := realNat_id_wireSingle Y N R' X E hK hO true
  have iF := realNat_id_wireSingle Y N R' X E hK hO false
  have g1 : HEq (realNat Y N R' X E hK hO (cellSideRU Y) hS)
      (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E HB wT).symm rfl
        (realNat Y N R' X E hK hO (cellSideRU Y) hS)) := (RecordDatum.heq_ocast _ _ _).symm
  have g2 := w2.trans (RecordDatum.heq_otensor_congr (RLaws) rfl rfl rfl rfl HEq.rfl (heq_of_eq iT))
  have g3 := RecordDatum.heq_ocomp_congr (RLaws) (cellWord_tensor Y N R' X E HB wT).symm
    (cellWord_tensor Y N R' X E HB wT).symm rfl g1 g2
  have g4 : HEq (realNat Y N R' X E hK hO ((e ▷ wT) ≫ cellSideRU Y) hF)
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E HB wT).symm rfl
          (realNat Y N R' X E hK hO (cellSideRU Y) hS))
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E wT)))) := (heq_of_eq c).trans g3
  have g5 := RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E HB wT).symm rfl rfl rfl g4
    (heq_of_eq iF)
  exact a.trans (w.trans g5)

variable (hpiv : (Rn).PivotalBends')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
