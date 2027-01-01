module

public import SymPlGH.Paper.Section15CutsTwoLetterTests
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCell
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Paper.Section15PiecesCentreUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostRel

/-!
# Section 15.12, step 15.p.9.cuts at the cell: the lifts of the two-letter parts as tests of the cuts

The finite test of step 15.p.9.cuts tests the algebra `𝒞` of the cuts on the lift of the host and on the lifts of
the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R` at every place. At the cell of a support
pair, the part of grade zero of the square `P_b P_b` of the probe of a side is the range of the total-zero pair
`P_DD` (`cellPDDE`), the projection of the total-zero lift of the probe (`cellPDDLift`).

* `twoLetterWord`, `twoLetterPartHom`: the square of the probe of a side as a word over the alphabet of the cell, and
  the total-zero pair on it, an actual self-adjoint idempotent;
* `twoLetterPartReal`: **the lift of the part of grade zero of the two-letter string at the cell**, the realization
  of the total-zero pair; idempotent and self-adjoint (`twoLetterPartReal_idem`, `twoLetterPartReal_adj`);
* `cellNatural_twoLetterPart`, `obimod_twoLetterPartReal`: for new codes with their bridges, the realization is
  natural for the passages of the extra words, so it is an opened bimodule map (by the projection rule);
* `TestNaturals`: the naturality of the tests for the passages of the extra words, at the total-zero pairs and at
  every actual map with B2; `TestNaturals.ofBridges`: from new codes with their bridges;
* `twoLetterTestsN`, `twoLetterTests`: **the tests of the cuts at the positions of a slot orbit**: the lifts of the
  two-letter parts of both sides at every position, the slot twists of the lifts at the base pair. With them
  `TestScalar` is the algebra `𝒞` of the cuts, tested on the hosts of the whole lifts and on these lifts (step
  15.p.9.cuts).
* `testScalar_wireCell_iff`: **the finite test** (step 15.p.9.cuts) for the whole lifts of a host with tests: a
  central element lies in `𝒞` exactly when its two actions agree on the projection of the host at every position and
  on every test.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option hygiene false in
local notation "LObjY" => cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "AlphY" => cellLastAlphabet Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "EDagY" => cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotR

set_option hygiene false in
local notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
  Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
  Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PEY" => cellPDDE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-! ### The total-zero pair on the square of the probe, as a map of words over the alphabet of the cell -/

/-- **The square of the probe of a side**, `P_b (P_b 𝟙)`, as a word over the alphabet of the cell. -/
abbrev twoLetterWord (b : Bool) : Detectors.Alpha.AWords (LObjY) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY)) ⊗
    ((FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY)) ⊗
      𝟙_ (Detectors.Alpha.AWords (LObjY)))

/-- **The total-zero pair on the square of the probe of a side**: the projection onto the part of grade zero of the
two-letter string of that side. -/
def twoLetterPartHom (b : Bool) : Y.twoLetterWord b ⟶ Y.twoLetterWord b :=
  InducedCategory.homMk ((PEY) b)

theorem twoLetterPartHom_actual (b : Bool) : (Y.twoLetterPartHom b).hom ∈ (EActY).actual :=
  cellPDDE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

theorem twoLetterPartHom_idem (b : Bool) : Y.twoLetterPartHom b ≫ Y.twoLetterPartHom b = Y.twoLetterPartHom b :=
  InducedCategory.hom_ext (cellPDDE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b)

theorem twoLetterPartHom_adj (b : Bool) :
    (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.twoLetterPartHom b) = Y.twoLetterPartHom b :=
  InducedCategory.hom_ext (cellPDDE_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b)

/-! ### The lift of the two-letter part at a record frame -/

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

/-- **The lift of the part of grade zero of the two-letter string of a side at the cell**: the realization of the
total-zero pair on the square of the probe. -/
def twoLetterPartReal (b : Bool) :
    (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b)) (cellWord Y N R' X E (Y.twoLetterWord b)) :=
  realNat Y N R' X E hK hO (Y.twoLetterPartHom b) (Y.twoLetterPartHom_actual b)

theorem twoLetterPartReal_idem (b : Bool) :
    RecordDatum.ocomp (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) (Y.twoLetterPartReal N R' X E hK hO b) =
      Y.twoLetterPartReal N R' X E hK hO b := by
  unfold twoLetterPartReal
  rw [realNat_eq_realNatAt, ocomp_realNatAt Y N R' X E hK hO (Y.twoLetterPartHom_actual b)
    (Y.twoLetterPartHom_actual b)]
  exact realNatAt_congr Y N R' X E hK hO (Y.twoLetterPartHom_idem b) _ (Y.twoLetterPartHom_actual b) _ _

theorem twoLetterPartReal_adj (b : Bool) :
    RecordDatum.oadj (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) = Y.twoLetterPartReal N R' X E hK hO b :=
  have ha : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.twoLetterPartHom b)).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (Y.twoLetterPartHom_adj b)).mpr (Y.twoLetterPartHom_actual b)
  (oadj_realNat Y N R' X E hK hO (Y.twoLetterPartHom_actual b) ha).trans
    (realNatAt_congr Y N R' X E hK hO (Y.twoLetterPartHom_adj b) ha (Y.twoLetterPartHom_actual b)
      (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) (cellWordEquiv Y N R' X E (Y.twoLetterWord b)))

end Frame

/-! ### The lift is a bimodule map, for new codes with their bridges -/

section Bridges

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

/-- **The realization of the total-zero pair is natural for the passages of the extra words**, by
the projection rule, for new codes with their bridges. -/
theorem cellNatural_twoLetterPart (hbr : ∀ t, RealizedBridge Y (Xr t)) (b : Bool) :
    CellNatural Y (openedNewCodes Dt L) R' X E (Y.twoLetterPartHom b) :=
  cellNatural_of_cutInter Y Dt L R' X E (Y.twoLetterPartHom_actual b) fun t =>
    cutInter_of_square (kPairRead Y) (Xr t)
      ((AlphY).rword (Y.twoLetterWord b)) ((AlphY).rword (Y.twoLetterWord b))
      (Y.realizeWire_act (Y.twoLetterPartHom_actual b))
      (Y.realizeWire_oldNatural (Y.twoLetterPartHom_actual b))
      (kPair_cutCab_square_idem Y (Xr t) (listPassive S ((AlphY).rword (Y.twoLetterWord b)))
        (Y.realizeWire_act (Y.twoLetterPartHom_actual b)) (realizeWire_idem Y (Y.twoLetterPartHom_idem b))
        (realize_wholeBank_of_act Y (Y.realizeWire_act (Y.twoLetterPartHom_actual b))) _
        (listCable_hom_wire _ _) (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _))
      _ (Y.realizeWire_read (Y.twoLetterPartHom b))

/-- **The naturality of the tests of the cuts for the passages of the extra words** (Lemmas 15.16 and
15.17): the total-zero pairs on the squares of the probes are natural, and so is every actual map whose realization
carries its slot conjugates (B2). -/
structure TestNaturals : Prop where
  part : ∀ b, CellNatural Y (openedNewCodes Dt L) R' X E (Y.twoLetterPartHom b)
  lift : ∀ {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}, g.hom ∈ (EActY).actual →
    ConjLiftForm (Y := Y) (Y.realizeWire g) → CellNatural Y (openedNewCodes Dt L) R' X E g

/-- **The naturality of the tests from new codes with their bridges.** -/
theorem TestNaturals.ofBridges (hbr : ∀ t, RealizedBridge Y (Xr t)) : Y.TestNaturals Dt L R' X E :=
  ⟨Y.cellNatural_twoLetterPart Dt L R' X E Xr hbr, fun hg hC =>
    cellNatural_of_conjLift_bridges Y Dt L R' X E Xr hg hC hbr⟩

/-- **The lift of the two-letter part is an opened bimodule map**, for tests natural for the passages of the extra
words. -/
theorem obimod_twoLetterPartRealN (hn : Y.TestNaturals Dt L R' X E) (b : Bool) :
    (X.adjoinWireDatum E false).OBimod (X.adjoinWireDatum_laws E false)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) :=
  obimod_realNat Y (openedNewCodes Dt L) R' X E hK hO (Y.twoLetterPartHom_actual b) (hn.part b)

/-- **The lift of the two-letter part is an opened bimodule map.** -/
theorem obimod_twoLetterPartReal (hbr : ∀ t, RealizedBridge Y (Xr t)) (b : Bool) :
    (X.adjoinWireDatum E false).OBimod (X.adjoinWireDatum_laws E false)
      (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) :=
  Y.obimod_twoLetterPartRealN Dt L R' X E hK hO (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) b

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

/-- **The tests of the cuts at the positions of a slot orbit** (step 15.p.9.cuts), for tests natural for the passages
of the extra words: the lifts of the parts of grade zero of the two-letter strings of both sides at every position, the
slot twists of the lifts at the base pair. -/
def twoLetterTestsN (hn : Y.TestNaturals Dt L R' X E) (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.LiftTests (Rb) (lawsb) where
  ι := O.V × Bool
  word i := cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord i.2)
  proj i := RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1
  obimod i := RecordDatum.obimod_otwist (lawsb) (O.shift i.1)
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hn i.2))
  adj i := by
    show RecordDatum.oadj (lawsb) (RecordDatum.otwist (lawsb) (O.shift i.1) _) = _
    rw [← RecordDatum.otwist_oadj]
    exact congrArg (RecordDatum.otwist (lawsb) (O.shift i.1)) (Y.twoLetterPartReal_adj _ R' X E hK hO i.2)

/-- **The tests of the cuts at the positions of a slot orbit** (step 15.p.9.cuts): the lifts of the parts of grade
zero of the two-letter strings of both sides at every position, the slot twists of the lifts at the base pair. -/
def twoLetterTests (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.LiftTests (Rb) (lawsb) :=
  Y.twoLetterTestsN Dt L R' X E hK hO (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) O

/-- **The lifts of the two-letter parts at the positions are idempotent.** -/
theorem twoLetterPartAt_idemN (hn : Y.TestNaturals Dt L R' X E) (O : RecordDatum.SlotOrbit (Rb))
    (i : O.V × Bool) :
    RecordDatum.ocomp (lawsb)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1) =
      RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1 := by
  unfold RecordDatum.SlotOrbit.mapAt
  rw [← RecordDatum.otwist_ocomp (lawsb) (O.shift i.1)
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hn i.2)).1]
  exact congrArg (RecordDatum.otwist (lawsb) (O.shift i.1)) (Y.twoLetterPartReal_idem _ R' X E hK hO i.2)

/-- **The lifts of the two-letter parts at the positions are idempotent.** -/
theorem twoLetterPartAt_idem (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool) :
    RecordDatum.ocomp (lawsb)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1) =
      RecordDatum.SlotOrbit.mapAt (lawsb) O (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) i.1 :=
  Y.twoLetterPartAt_idemN Dt L R' X E hK hO (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) O i

/-- **The tests of the cuts are idempotent.** -/
theorem twoLetterTests_idemN (hn : Y.TestNaturals Dt L R' X E) (O : RecordDatum.SlotOrbit (Rb)) :
    ∀ i, RecordDatum.ocomp (lawsb) ((Y.twoLetterTestsN Dt L R' X E hK hO hn O).proj i)
      ((Y.twoLetterTestsN Dt L R' X E hK hO hn O).proj i) = (Y.twoLetterTestsN Dt L R' X E hK hO hn O).proj i :=
  fun i => Y.twoLetterPartAt_idemN Dt L R' X E hK hO hn O i

/-- **The tests of the cuts are idempotent.** -/
theorem twoLetterTests_idem (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb)) :
    ∀ i, RecordDatum.ocomp (lawsb) ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i)
      ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i) = (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i :=
  Y.twoLetterTests_idemN Dt L R' X E hK hO (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) O

/-- **A wire letter is read on itself.** -/
theorem wireFl_cellWireLetter (b : Bool) : X.wireFl R' E (X.cellWireLetter R' E b) = [X.cellWireLetter R' E b] := by
  cases b <;> rfl

/-- **The reading of a wire letter is its identity.** -/
theorem heq_wireφ_cellWireLetter (lw : (X.adjoinWireDatum E false).Laws) (UL : Matrix (Fin q) (Fin q) X.L.K)
    (b : Bool) : HEq (X.wireφ R' E lw UL (X.cellWireLetter R' E b)) (RecordDatum.oid lw [X.cellWireLetter R' E b]) := by
  cases b <;> exact HEq.rfl

/-- **The tests of the cuts lie on words of wire letters read on themselves**, for letters of the bent datum read as
the wire letters are. -/
theorem twoLetterTests_fixedN (hn : Y.TestNaturals Dt L R' X E) (O : RecordDatum.SlotOrbit (Rb))
    {Xv : RecordDatum.RecordVacua (lawsb)} (F : Xv.FusedLetters)
    (hfl : ∀ b, F.fl (X.cellWireLetter R' E b) = [X.cellWireLetter R' E b])
    (hφ : ∀ b, HEq (F.φ (X.cellWireLetter R' E b)) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])) :
    ∀ i, ∀ c ∈ (Y.twoLetterTestsN Dt L R' X E hK hO hn O).word i,
      F.fl c = [c] ∧ HEq (F.φ c) (RecordDatum.oid (lawsb) [c]) := by
  intro i c hc
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨hfl b, hφ b⟩

/-- **The tests of the cuts lie on words of wire letters read on themselves**, for letters of the bent datum read as
the wire letters are. -/
theorem twoLetterTests_fixed (hbr : ∀ t, RealizedBridge Y (Xr t)) (O : RecordDatum.SlotOrbit (Rb))
    {Xv : RecordDatum.RecordVacua (lawsb)} (F : Xv.FusedLetters)
    (hfl : ∀ b, F.fl (X.cellWireLetter R' E b) = [X.cellWireLetter R' E b])
    (hφ : ∀ b, HEq (F.φ (X.cellWireLetter R' E b)) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])) :
    ∀ i, ∀ c ∈ (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).word i,
      F.fl c = [c] ∧ HEq (F.φ c) (RecordDatum.oid (lawsb) [c]) :=
  Y.twoLetterTests_fixedN Dt L R' X E hK hO (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) O F hfl hφ

end Bridges

end RNatCell

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The finite test of step 15.p.9.cuts** for the whole lifts of a host with tests: for a host with an incidence
whose central projection is the unit and block cuts summing to the projection of the host at every position, a
central element lies in `𝒞` exactly when its two actions agree on the projection `e_v` of the host at every position
`v` and on every test. -/
theorem testScalar_wireCell_iff {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (C : R.WireCell laws) (hC : C.Laws) [Fintype C.ι] (d : C.Inc) (hd : C.z d = R.unit)
    (hQ : ∀ v, ∑ i, C.Q v i = C.e v) (T : LiftTests R laws) (z : R.Reg → L.K) :
    TestScalar (RecordDatum.WireCell.lifts C) T z ↔
      R.IsCentral z ∧ (∀ v, ocut R z (C.e v) = rcut laws z (C.e v)) ∧
        ∀ i, ocut R z (T.proj i) = rcut laws z (T.proj i) := by
  rw [TestScalar, Section15.wireCell_scalar_iff C hC d hd hQ z, and_assoc]

end SymPlGH.Paper.Section15Steps
