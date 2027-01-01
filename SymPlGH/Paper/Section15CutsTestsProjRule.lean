module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRuleBend
public import SymPlGH.Paper.Section15CutsIdempotentTwists
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLawsWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists

/-!
# Section 15.12, step 15.p.9.cuts at the cell: the projection rule for the slot twists of realized idempotents

At the host of the cell at the bend datum with the wire (`cellWireCell`), the class of the slot twists of the
realizations of the actual idempotents over the alphabet of the cell that are opened bimodule maps
(`IdemTwist`) is closed under the slot twists, and the base cable of the host is natural for each of its members
(`baseNat_otwist_realNat_idem`, the host cable being given by the host detector, so bridged to the lifts). So:

* `RNatCell.detectorHostCab_bridge`: the host cable of passages given by the host detector forms a square with every
  map whose realization the word passages of the lifts carry;
* `RNatCell.cellWireCell_projRule_idemTwist`: **the projection rule for the slot twists of the realized
  idempotents**;
* `RNatCell.cellWireCell_projRule_realized_or_idemTwist`: **the projection rule for the maps realized at the bend
  datum together with the slot twists of the realized idempotents**.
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

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Eb" => E

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum (Eb) false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws (Eb) false

set_option hygiene false in
local notation "Cfc" => FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R'

set_option hygiene false in
local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

set_option hygiene false in
local notation "RngY" => cellRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "ExtCY" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "WAY" => wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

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
local notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "CTY" => cellTransport Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "CBaseY" => cellLastBase Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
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
local notation "EWY" => ReadWords.Words (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read)

set_option hygiene false in
local notation "cw" => X.cellWireLetter R' (Eb)

set_option hygiene false in
local notation "LiftsY" => cellVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
set_option hygiene false in
local notation "URealY" => cellUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
set_option hygiene false in
local notation "FixY" => cellLastLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d
  Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
set_option hygiene false in
local notation "HutY" => cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
set_option hygiene false in
local notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

set_option hygiene false in
local notation "VacY" => cellLastVacuum Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "BraidedY" => cellLastBraidedN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option hygiene false in
local notation "cwe" => cellWordEquiv Y N R' X (Eb)

set_option hygiene false in
local notation "cwd" => cellWord Y N R' X (Eb)

set_option hygiene false in
local notation "rw" => (AlphY).rword

set_option hygiene false in
local notation "RA" => realNatAt Y N R' X (Eb) hK hO


set_option hygiene false in
local notation "Rb" => X.bendWireDatum (Eb) false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws (Eb) false

section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
    Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
  (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)
  (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
  (hNe : CellNatural Y N R' X (Eb) e) (hNm : CellNatural Y N R' X (Eb) mu) (hNu : CellNatural Y N R' X (Eb) u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (pass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++ [c])
    ([c] ++ cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj))
  (hpass : ∀ b, pass₀ (cw b) = cellHostWirePass Y N R' X (Eb) hK hO K Pp b)
  (X₀ : (Rb).OMap (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++
      cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj)
    (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++ cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj))
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj)) (s₀ : ι → (Rb).Reg → X.L.K)
  (Inc : Type) (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hp : ∀ c, (Rb).OBimod (lawsb) (pass₀ c)) (hX : (Rb).OBimod (lawsb) X₀)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X (Eb) hK hO K) (cellHostMul Y N R' X (Eb) hK hO K)
    (cellHostUnit Y N R' X (Eb) hK hO K) X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X (Eb) hK hO K) =
    cellHostMul Y N R' X (Eb) hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')


set_option hygiene false in
local notation "WFPB" => Np.bendWireFramePlacement R' xfer roots C conj keep X E false

set_option hygiene false in
local notation "PcY" => baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer))

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)




/-- **The slot twists of the realizations of the actual idempotents** over the alphabet of the cell that are opened
bimodule maps, as maps of the bent datum on the record words of their words. -/
def IdemTwist {w : List (Fin (Rb).letters)} (J : (Rb).OMap w w) : Prop :=
  ∃ (k : (Rb).Perms) (V : Detectors.Alpha.AWords (LObjY)) (g : V ⟶ V) (hg : g.hom ∈ (EActY).actual),
    g ≫ g = g ∧ (Rn).OBimod (RLaws) (realNat Y N R' X (Eb) hK hO g hg) ∧
      ∃ _ : w = cwd V, HEq J (RecordDatum.otwist (lawsb) k (realNat Y N R' X (Eb) hK hO g hg))

/-- **The slot twists of the realized idempotents are closed under the slot twists.** -/
theorem idemTwist_otwist (g' : (Rb).Perms) {w : List (Fin (Rb).letters)} (J : (Rb).OMap w w)
    (hJ : IdemTwist Y N R' X (Eb) hK hO J) : IdemTwist Y N R' X (Eb) hK hO (RecordDatum.otwist (lawsb) g' J) := by
  obtain ⟨k, V, g, hg, hi, hφ, hw, hJ⟩ := hJ
  subst hw
  obtain rfl := eq_of_heq hJ
  exact ⟨g' * k, V, g, hg, hi, hφ, rfl, heq_of_eq (RecordDatum.otwist_mul (lawsb) g' k _).symm⟩

include K hP in
/-- **The host cable of passages given by the host detector is bridged to the lifts**: it forms a square with every
map of the words of two trees of letters whose realization the word passages of the lifts carry. -/
theorem detectorHostCab_bridge (x x' : WireTree) (ψ : (onePairRead Y).evalTree x ⟶ (onePairRead Y).evalTree x')
    (h : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ((BraidedY).hostDetector.obj ◁ ψ.hom) ≫ treeHostCab Y Pp x' =
      treeHostCab Y Pp x ≫ (ψ.hom ▷ (BraidedY).hostDetector.obj) :=
  treeHostCab_square_of_detector Y (BraidedY).hostDetector Pp (CellWordCode.e_idem K) hP x x' ψ.hom
    (Decision.Spaces.Pair.DetectorPassage.cablePass_natural (StrandY true) (StrandY false) ψ.hom
      (strand_natural_of_wordNatural Y true ψ.hom (h (.inl true)))
      (strand_natural_of_wordNatural Y false ψ.hom (h (.inl false))))

set_option maxHeartbeats 1600000 in
include hP hpass hNe in
/-- **The projection rule for the slot twists of the realized idempotents** (step 15.p.9.cuts): the cables of the
vacua of the host of the cell are natural for every slot twist of the realization of an actual idempotent over the
alphabet of the cell that is an opened bimodule map. -/
theorem cellWireCell_projRule_idemTwist (Aw : Fin (Rn).letters → Prop) :
    (cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup hp hX hcd hQs
      z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).vacua.ProjRuleOn Aw
      (fun {_} J => IdemTwist Y N R' X (Eb) hK hO J) := by
  refine RecordDatum.WireCell.projRuleOn_of_twists _
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO K hNe)).1 pass₀ O.shift (fun _ => rfl)
    (fun _ _ => rfl) (fun g' {_} J hJ => idemTwist_otwist Y N R' X (Eb) hK hO g' J hJ) ?_
  intro w _ J hJ hb c _ _
  obtain ⟨k, V, g, hg, hi, hφ, rfl, hJ⟩ := hJ
  cases hJ
  have hbn : (Rn).OBimod (RLaws) (RecordDatum.otwist (lawsb) k (realNat Y N R' X (Eb) hK hO g hg)) :=
    X.unbend_obimod (Eb) false hb
  have hn := baseNat_otwist_realNat_idem Y N R' X (Eb) hK hO K
    (detectorHostCab_bridge Y K Pp hP) pass₀ hpass
    (obimod_cellHostE Y N R' X (Eb) hK hO K hNe) (fun d => X.unbend_obimod (Eb) false (hp d)) hg hi hφ k
  rw [← X.bend_otwist (Eb) false k] at hn
  have e := (RecordDatum.cabNat_iff_omap (obimod_cellHostE Y N R' X (Eb) hK hO K hNe)
    (fun d => X.unbend_obimod (Eb) false (hp d)) hbn).1 hn
  simp only [ocomp_bendDatum_eq, otensor_bendDatum_eq, oid_bendDatum_eq, letterCable_bendDatum_eq]
  exact e

set_option maxHeartbeats 1600000 in
include Np in
include hP hpass in
/-- **The projection rule for the maps realized at the bend datum and the slot twists of the realized idempotents**
(step 15.p.9.cuts): the cables of the vacua of the host of the cell through the
words of the letters of the wire are natural for the bimodule maps realized at the member frame placement of the
bend datum and for the slot twists of the realizations of the actual idempotents that are opened bimodule maps, with
an idempotent nonzero multiple. -/
theorem cellWireCell_projRule_realized_or_idemTwist {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X (Eb) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X (Eb) hK hO true l))
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hC2 : ∀ x, CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hrule : ∀ x l, CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l) :
    (cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup hp hX hcd hQs
      z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).vacua.ProjRuleOn Aw
      (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J ∨ IdemTwist Y N R' X (Eb) hK hO J) := by
  intro v w hw J hJ
  rcases hJ with hJ | hJ
  · exact cellWireCell_projRule Y N R' Np xfer roots conj keep X E hK hO K Pp hP hNe hNm hNu O A pass₀ hpass X₀ c₀ s₀
      Inc z dB root slotInc slotGroup hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs
      slot_z inc_surj Sw eI emb hAw hPA hLA hm hemb hC2 hrule v w hw J hJ
  · exact cellWireCell_projRule_idemTwist Y N R' X (Eb) hK hO K Pp hP hNe hNm hNu O A pass₀ hpass X₀ c₀ s₀ Inc z dB
      root slotInc slotGroup hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z
      inc_surj Aw v w hw J hJ

end Rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
