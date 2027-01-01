module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyCutsOf
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdemCell
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copy cut data of the copies of the centre at the uncut host, from the laws of the copies (Lemma 15.17)

See Lemma 15.17.

`RNatCell.centreCopy_copyCutData_cell`: `centreCopy_copyCutData` with the normalization of the unit
(`obimod_cellHostUnit`), the range of the copies (`centreCopy_e_of` at the projection `1` of the uncut host), their
idempotence (`centreCopy_idem_cell`) and their orthogonality (`centreCopy_orth` with `centreCopy_hbundle`), for the
product of the code of the centre lifted to the field of the record from its entries (`centreEntries_m`).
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
open SymPlGH.Evaluation.Symmetric (sepMorW)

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
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH Notation.sbH

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.CentresOneY Notation.ZW_cZ Notation.sZ

set_option maxHeartbeats 240000 in
/-- **The copy cut data of the copies of the centre at the uncut host from the laws of the copies**
(Lemma 15.17): the bimodule copies, central for the product of the host and passing its crossing,
with letter-cut supports
and the trace of their copy cuts. -/
theorem centreCopy_copyCutData_cell (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hcen : ∀ i, RecordDatum.ocomp (lawsb) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.ocast (Rb) (List.append_nil _) rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH))) ((cZ) i))) =
      RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO (WH)) ((cZ) i))
    (hcross : ∀ i, RecordDatum.ocomp (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)
      (RecordDatum.otensor (lawsb) ((cZ) i) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH)))) =
      RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) (List.append_nil _) rfl
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellHostWord Y N R' X E (UH))) ((cZ) i)))
        (cellHostE Y N R' X E hK hO (WH)))
    (hletter : ∀ i a, RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) [a]) =
      RecordDatum.rcut (lawsb) ((sZ) i) (RecordDatum.oid (lawsb) [a]))
    (htr : ∀ i, RecordDatum.bendTrace (lawsb) (cellHostWord Y N R' X E (UH))
      (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO (WH)) ((cZ) i)) =
        (hostDB Y : X.L.K) • RecordDatum.ocut (Rb) ((sZ) i) (RecordDatum.oid (lawsb) []))
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO (WH)) (cellHostMul Y N R' X E hK hO (WH))
      (cellHostUnit Y N R' X E hK hO (WH)) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL) (hostDB Y) ((cZ) i)
      ((sZ) i) := by
  have hm := centreEntries_m hE
  let mL : (ZW).codeR.H → (ZW).codeR.H → (ZW).codeR.H → X.L.K := fun j h h₂ => (hm j (h, h₂)).choose
  have hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = (ZW).codeR.m j (h, h₂) := fun j h h₂ =>
    (hm j (h, h₂)).choose_spec
  have hroot := cellBlockRoot_spec Y X
  have hr : cellBlockRoot Y X ≠ 0 := fun h0 => by
    have hp : (0 : ℝ) < (hostDB Y : ℝ) := Nat.cast_pos.mpr (CentresOneY).dB_pos
    rw [h0, map_zero] at hroot
    exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') hroot.symm
  have hU : (Rn).OBimod (RLaws) (X.ι (ZW).b_field.choose • realNat Y N R' X E hK hO _ (ZW).hu) :=
    obimod_cellHostUnit Y N R' X E hK hO (ZW) hNu
  have hce : ∀ j, RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO (WH)) ((cZ) j) = (cZ) j := fun j => by
    have a := centreCopy_e_of Y N R' (ZW) zs hZ X E hK hO hF (cellBlockRoot Y X) j (CellWordCode.he (WH))
      ((congrArg (_ ≫ ·) (wholeHostCode_e Y)).trans (Category.comp_id _))
    exact a
  have hidem : ∀ j, RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (RLaws) ((cZ) j) ((cZ) j)) = (cZ) j := fun j => by
    have a := centreCopy_idem_cell (hF := hF) (root := cellBlockRoot Y X) (hroot := hroot) (i := j) (hc := hc j)
      (mL := mL) (hmL := hmL)
    exact a
  have hbundle := centreCopy_hbundle (E := E) (hK := hK) (hO := hO) (hF := hF) (root := cellBlockRoot Y X)
    (hroot := hroot) (mL := mL) (hmL := hmL)
  have horth : ∀ j j', j ≠ j' → RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (RLaws) ((cZ) j') ((cZ) j)) = 0 := fun j j' hjj => by
    have a := centreCopy_orth (hF := hF) (i := j') (root := cellBlockRoot Y X) (hroot := hr) (hc := hc j')
      (hij := Ne.symm hjj) (mul := cellHostMul Y N R' X E hK hO (WH)) (mL := mL) (hmL := hmL) (hbundle := hbundle)
    exact a
  exact centreCopy_copyCutData Y N R' X E hK hO Pp UL hF hSself hNe hNm hNu hXb hU hc hce hidem horth hcen hcross
    hletter htr i

end RNatCell

end SymPlGH.Evaluation.Odd.Record
