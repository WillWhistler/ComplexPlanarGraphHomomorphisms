module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostCentreSum
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentreCopies
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNorm
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyFix
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentral
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copy cut data of the copies of the centre at the uncut host (Section 15)

See Lemma 15.17.

`RNatCell.centreCopy_copyCutData`: at the realized uncut host of the cell at the base pair, the copies of the centre
`c_i` (root `√d_B`) with the supports `s_i = conj(ι b_H / ι b_Z) · centreSupp_i` have copy cut data with the block
dimension `d_B`, given that they are bimodule maps in the range of the host, idempotent, mutually orthogonal, central,
passing the crossing and with letter-cut supports: the norm against the unit of the host (`centreCopy_c_norm_host`),
the resolution of the separability projection (`wholeHost_osepW_eq_sum`), its action on the copies
(`centreCopy_osepW`), the trace of the copy cuts and the generic laws (`RecordDatum.copyCutData_of_copies`).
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

/-- **The realized uncut host is a host of opened maps at the bent datum.** -/
theorem wholeHost_openedHostLaws_bend (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y)) :
    RecordDatum.OpenedHostLaws (lawsb) (cellHostE Y N R' X E hK hO (WH)) (cellHostMul Y N R' X E hK hO (WH))
      (cellHostUnit Y N R' X E hK hO (WH)) :=
  cellHost_openedHostLaws_bend Y N R' X E hK hO (WH) hNe hNm hNu

/-- **The separability projection of the realized uncut host fixes the copies of the centre** at the bent datum. -/
theorem centreCopy_osepW_bend {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))
    (j : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (lawsb) (RecordDatum.osepW (lawsb) (cellHostMul Y N R' X E hK hO (WH))
      (cellHostUnit Y N R' X E hK hO (WH)) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) ((cZ) j) = (cZ) j := by
  have hv := wholeHost_osepW Y N R' X E hK hO Pp UL hSself hNe hNm hNu hXb
  have a := centreCopy_e_of Y N R' (ZW) zs hZ X E hK hO hF (cellBlockRoot Y X) j (ZW).he (CellWordCode.e_idem (ZW))
  have a' : RecordDatum.ocomp (lawsb) (cellHostE Y N R' X E hK hO (ZW)) ((cZ) j) = (cZ) j := a
  exact (congrArg (fun T => RecordDatum.ocomp (lawsb) T ((cZ) j)) hv).trans a'

set_option maxHeartbeats 1090000 in
/-- **The copy cut data of the copies of the centre at the uncut host** (Section 15). -/
theorem centreCopy_copyCutData {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR}
    (hF : CentreCopyField Y N R' (ZW) zs hZ X) (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))
    (hU : (Rn).OBimod (RLaws) (X.ι (ZW).b_field.choose • realNat Y N R' X E hK hO _ (ZW).hu))
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i))
    (hce : ∀ i, RecordDatum.ocomp (RLaws) (cellHostE Y N R' X E hK hO (WH)) ((cZ) i) = (cZ) i)
    (hidem : ∀ i, RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (RLaws) ((cZ) i) ((cZ) i)) = (cZ) i)
    (horth : ∀ i j, i ≠ j → RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (RLaws) ((cZ) j) ((cZ) i)) = 0)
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
  have hL := wholeHost_openedHostLaws_bend Y N R' X E hK hO hNe hNm hNu
  have hb : (hostDB Y : X.L.K) ≠ 0 := fun h0 => (Nat.cast_ne_zero (R := ℂ)).mpr (CentresOneY).dB_pos.ne'
    ((map_natCast X.L.complexEmbedding _).symm.trans ((congrArg _ h0).trans (map_zero _)))
  have hs0 : ∀ j, (Rn).IsCentral (centreSupp E hK hO hF (cellBlockRoot Y X) j (hostDB Y)) := fun j =>
    centreSupp_central (E := E) (hK := hK) (hO := hO) (hF := hF) (root := cellBlockRoot Y X) (i := j)
      (b := hostDB Y) (hc := hc j) (hU := hU)
  have hs : ∀ j, (Rn).IsCentral ((sZ) j) := fun j => (Rn).isCentral_smul _ (hs0 j)
  have hnorm : ∀ j, RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
      ((cZ) j) = (hostDB Y : X.L.K) • RecordDatum.ocut (Rb) ((sZ) j) (RecordDatum.oid (lawsb) []) := fun j => by
    have a := centreCopy_c_norm_host (E := E) (hK := hK) (hO := hO) (K' := WH) (hF := hF)
      (root := cellBlockRoot Y X) (i := j) (hb := hb) (hs := hs0 j)
    exact a
  have hZ := wholeHost_osepW_eq_sum Y N R' X E hK hO Pp UL hF (cellBlockRoot Y X) (cellBlockRoot_spec Y X)
    hSself hNe hNm hNu hXb
  have hZc := centreCopy_osepW_bend Y N R' X E hK hO Pp UL hF hSself hNe hNm hNu hXb
  have hcb : ∀ j, (Rb).OBimod (lawsb) ((cZ) j) := hc
  have hceb : ∀ j, RecordDatum.ocomp (lawsb) (cellHostE Y N R' X E hK hO (WH)) ((cZ) j) = (cZ) j := hce
  have hidemb : ∀ j, RecordDatum.ocomp (lawsb) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (lawsb) ((cZ) j) ((cZ) j)) = (cZ) j := hidem
  have horthb : ∀ i j, i ≠ j → RecordDatum.ocomp (lawsb) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (lawsb) ((cZ) j) ((cZ) i)) = 0 := horth
  have hsb : ∀ j, (Rb).IsCentral ((sZ) j) := hs
  exact RecordDatum.copyCutData_of_copies hL hb hcb hceb hidemb horthb hcen hcross hsb hletter hnorm hZ hZc htr i

end RNatCell

end SymPlGH.Evaluation.Odd.Record
