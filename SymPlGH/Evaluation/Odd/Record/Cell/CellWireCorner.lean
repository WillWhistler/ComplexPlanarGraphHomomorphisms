module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitCentre
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellCover
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellIncidence
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitRange
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The centre, the cut of the projections and the cover of the host of the cell

Lemmas 15.16 and 15.17.

At the host of the cell at the bent datum (`cellWireCell`):

* the projection onto the centre is self-adjoint and its column is `d_B⁻¹ e` at every position when they are at the
  base pair (`cellWireCell_centre_adjoint`, `cellWireCell_centre_column`);
* a central element passing the wire letters passes every vacuum on its projection, the host word being a word of
  wire letters (`cellHostWord_wire`, `cellWireCell_ocut_e`);
* when the supports of the copies of the centre sum to the unit at the base and an incidence is the unit, the
  incidences of finitely many whole types sum to the unit (`cellWireCell_cover`);
* the range laws of every vacuum, from the laws of the realized host and the copy cuts (`cellWireCell_rangeSupp`);
* with the one incidence of the host of the cell, the unit (`RecordDatum.unitIncZ`), the host of the cell satisfies its
  laws given the centre at the base (`cellWireCellUnit_laws`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
open scoped Notation.hW_2

without_info_trees
open scoped Notation.Cc_2

without_info_trees
open scoped Notation.CV

without_info_trees
open scoped Notation.wL

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cu" => cellWireCell Y N R' X E hK hO K hNe hNm hNu O A (cellWirePass₀ Y N R' X E hK hO K Pp UL)
  (cellWireCross₀ Y N R' X E hK hO K Pp UL) c₀ s₀ Unit (Rb).unitIncZ dB root (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
  (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CUV" => (Cu).vacua

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "hca₀T" => (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
  (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
  (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
  (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) =
    sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "hcc₀T" => (RecordDatum.wordDagger (lawsb)).adjoint
    (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K)) ≫
  ((⟨hW⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
    (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
    (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
    (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) ≫
  RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K) =
    (((dB : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO K)

without_info_trees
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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)
  (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K) =
    cellHostMul Y N R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')


/-- **The host word of the cell is a word of wire letters.** -/
theorem cellHostWord_wire : ∀ c ∈ cellHostWord Y N R' X E U, CellWireLetters N R' X E c := by
  intro c hc
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The projection onto the centre is self-adjoint at every position when it is at the base pair**
(Section 15). -/
theorem cellWireCell_centre_adjoint
    (hca₀ : (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) =
        sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
          (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
          (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) :
    ∀ v, (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb)) ((CV).rM v)
      ((CV).rU v) ((CV).rX v v)) = sepMorW (RecordDatum.wordDagger (lawsb)) ((CV).rM v) ((CV).rU v) ((CV).rX v v) :=
  fun v => RecordDatum.ofOrbit_centre_adjoint (lawsb) O A
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
    (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
    (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
    root_spec hstabm hstabc hstabs slot_z inc_surj hca₀ v

/-- **The column of the centre is `d_B⁻¹ e` at every position when it is at the base pair** (Section 15). -/
theorem cellWireCell_centre_column
    (hcc₀ : (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K)) ≫
      ((⟨hW⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) ≫
      RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K) =
        (((dB : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO K)) :
    ∀ v, (RecordDatum.wordDagger (lawsb)).adjoint ((CV).rM v) ≫ ((CV).rH v ◁ sepMorW
      (RecordDatum.wordDagger (lawsb)) ((CV).rM v) ((CV).rU v) ((CV).rX v v)) ≫ (CV).rM v =
        (((dB : ℝ) : ℂ))⁻¹ • (CV).rE v :=
  fun v => RecordDatum.ofOrbit_centre_column (lawsb) O A
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
    (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
    (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
    root_spec hstabm hstabc hstabs slot_z inc_surj hcc₀ v

include hNe hNm hNu in
/-- **The range laws of the vacua of the host of the cell** (Lemmas 15.16 and 15.17): from the laws of the realized
host and the copy cuts of the centre. -/
theorem cellWireCell_rangeSupp (v : (CV).V) : (CV).RangeSupp v :=
  RecordDatum.ofOrbit_rangeSupp (lawsb) O A
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
    (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
    (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
    root_spec hstabm hstabc hstabs slot_z inc_surj (cellHost_openedHostLaws_bend Y N R' X E hK hO K hNe hNm hNu) v

include hU in
/-- **The laws of the host of the cell with its one incidence, the unit** (Lemmas 15.16 and 15.17): the laws of
`cellWireCell_laws` at the incidence `unitIncZ` with the slot moves of all slot permutations, the projection onto the
centre and its column given at the base pair. -/
theorem cellWireCellUnit_laws (hne : cellHostWord Y N R' X E U ≠ []) (hb : 0 < dB) (hcross : (CUV).CrossLaws)
    (hca₀ : hca₀T) (hcc₀ : hcc₀T)
    (hcpass : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL c) (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i))
    (hbraid : ∀ c, CellWireLetters N R' X E c → ∀ v w, ((CUV).rX v w ▷ (wL)) ≫
      ((α_ ((CUV).rH w) ((CUV).rH v) (wL)).hom ≫ ((CUV).rH w ◁ (CUV).rP v c) ≫
        (α_ ((CUV).rH w) (wL) ((CUV).rH v)).inv ≫ ((CUV).rP w c ▷ (CUV).rH v) ≫
          (α_ (wL) ((CUV).rH w) ((CUV).rH v)).hom) =
      ((α_ ((CUV).rH v) ((CUV).rH w) (wL)).hom ≫ ((CUV).rH v ◁ (CUV).rP w c) ≫
        (α_ ((CUV).rH v) (wL) ((CUV).rH w)).inv ≫ ((CUV).rP v c ▷ (CUV).rH w) ≫
          (α_ (wL) ((CUV).rH v) ((CUV).rH w)).hom) ≫ ((wL) ◁ (CUV).rX v w))
    (hcup : ∀ c, RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) [c, (Rb).dual c])
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E U))
          (RecordDatum.ocup (lawsb) c)) =
      RecordDatum.ocast (Rb) (List.append_nil _).symm rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) c) (cellHostE Y N R' X E hK hO K)))
    (hcap : ∀ c, RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.ocap (lawsb) c)
      (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E U))) (RecordDatum.letterCable (lawsb)
        (cellHostE Y N R' X E hK hO K) (cellWirePass₀ Y N R' X E hK hO K Pp UL) [(Rb).dual c, c]) =
      RecordDatum.ocast (Rb) rfl (List.append_nil _)
        (RecordDatum.otensor (lawsb) (cellHostE Y N R' X E hK hO K) (RecordDatum.ocap (lawsb) c))) :
    (Cu).Laws :=
  cellWireCell_laws Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe hNm hNu O A c₀ s₀ Unit (Rb).unitIncZ dB root
    (Rb).unitSlotInc ⊤ hcd hQs (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb))
    (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb)) root_spec hstabm hstabc hstabs
    (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) hne hb hcross
    (cellWireCell_centre_adjoint Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Unit
      (Rb).unitIncZ dB root (Rb).unitSlotInc ⊤ hcd hQs (RecordDatum.unitIncZ_central (lawsb))
      (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb))
      root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
      (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) hca₀)
    (cellWireCell_centre_column Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Unit
      (Rb).unitIncZ dB root (Rb).unitSlotInc ⊤ hcd hQs (RecordDatum.unitIncZ_central (lawsb))
      (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb))
      root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
      (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) hcc₀) hcpass hbraid hcup hcap

end RNatCell

end SymPlGH.Evaluation.Odd.Record
