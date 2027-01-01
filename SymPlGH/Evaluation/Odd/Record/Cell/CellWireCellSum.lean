module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCellCopies
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyAtSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block cuts of the host of the cell after its unit sum to its projected unit (Section 15)

Lemma 15.17 (the block units are the copies of the centre), Lemma 13.27.

When the copies of the centre at the base pair sum to the realized unit of the host, the unit of the host of the cell
followed by the block cuts sums, at every position, to the unit followed by the projection (`cellWireCell_sum_rU_rQ`):
the unit followed by a block cut is the copy at the position, the copies at a position sum to the unit there, and the
projection fixes the unit.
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (pass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
  (X₀ : (Rb).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
    (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U))
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hp : ∀ c, (Rb).OBimod (lawsb) (pass₀ c)) (hX : (Rb).OBimod (lawsb) X₀)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) X₀ dB (c₀ i) (s₀ i))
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


open scoped Notation.CwY

include hNe hNm hNu in
/-- **The unit of the host of the cell followed by the block cuts sums to the unit followed by the projection**
(Section 15), when the copies of the centre at the base pair sum to the realized unit of the host. -/
theorem cellWireCell_sum_rU_rQ [Fintype ι] (hc : ∑ i, c₀ i = cellHostUnit Y N R' X E hK hO K) (v : O.V) :
    ∑ k : ι, (CwY).vacua.rU v ≫ (CwY).vacua.rQ v k = (CwY).vacua.rU v ≫ (CwY).vacua.rE v := by
  have hL := cellHost_openedHostLaws_bend Y N R' X E hK hO K hNe hNm hNu
  have hcopy : ∀ k, (Rb).OBimod (lawsb) (RecordDatum.SlotOrbit.copyAt (lawsb) O A c₀ v k) := fun k =>
    RecordDatum.obimod_otwist (lawsb) _ (hcd _).obimod_c
  have hLv := cellWireCell_openedHostLaws Y N R' X E hK hO K hNe hNm hNu O v
  have hlast : RecordDatum.wordRd (lawsb) (RecordDatum.SlotOrbit.mapAt (lawsb) O (cellHostUnit Y N R' X E hK hO K) v) =
      (CwY).vacua.rU v ≫ (CwY).vacua.rE v := by
    have e := (RecordDatum.wordRd_ocomp (lawsb) hLv.obimod_unit hLv.obimod_e).symm
    rw [hLv.e_unit] at e
    exact e.symm
  exact (Finset.sum_congr rfl fun k _ => cellWireCell_rU_rQ Y N R' X E hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z
    dB root slotInc slotGroup hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z
    inc_surj v k).trans ((RecordDatum.wordRd_finset_sum _ _ hcopy).symm.trans
      ((congrArg (RecordDatum.wordRd (lawsb)) (RecordDatum.SlotOrbit.sum_copyAt (lawsb) O A hc v)).trans hlast))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
