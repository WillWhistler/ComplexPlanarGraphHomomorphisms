module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostCentre
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelfPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The centre of the host of the cell at the bent datum from its passages (Lemmas 15.16 and 15.17)

Lemma 15.17 (the twist-corrected centre projection of the vacuum, its column `d_B⁻¹`),
Lemma 15.16.

For the uncut host code of the cell (`wholeHostCode`) with passages through the letters whose cut passages are the
passages of the twisted host (`hlet`), the induced self-crossing of the host is its self-passage
(`RNatCell.hostSelfCab_host`); so the projection onto the centre of the realized host is self-adjoint at the base
pair (`RNatCell.cellBent_hca₀`) and its column is `d_B⁻¹ e` (`RNatCell.cellBent_hcc₀`). At the passages of the host
for the twisted host product (`RNatCell.hostLetterPassesWhole`) the hypothesis `hlet` holds
(`RNatCell.letterHostPass_hostLetterPassesWhole`): `RNatCell.cellBent_hca₀_whole`, `RNatCell.cellBent_hcc₀_whole`.
-/

@[expose] public section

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
  Notation.WH_UH_etc Notation.saH Notation.sbH Notation.BraidedNY

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom) (UL : Matrix (Fin q) (Fin q) X.L.K)
  (hlet : ∀ b, letterHostPass Y Pp b = (BraidedNY).hostDetector.pass ((onePairRead Y).evalTree (.letter b)).obj)
  (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
  (hNu : CellNatural Y N R' X E (Unit₀Y))

include hlet in
/-- **The induced self-crossing of the uncut host is its self-passage** for passages of the host through the letters
whose cut passages are the passages of the twisted host (Lemma 15.16). -/
theorem cellBent_hostSelf : hostSelfCab Y Pp = (HRY).self :=
  hostSelfCab_host Y Pp rfl hlet

include hlet hN hper h₁ h₂ hUL hNe hNm hNu in
/-- **The projection onto the centre of the realized uncut host is self-adjoint at the base pair** at the bent datum
(`hca₀`, Lemma 15.17). -/
theorem cellBent_hca₀ :
    (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))) =
        sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) :=
  wholeHost_centre_adjoint_base Y N R' X E hK hO Pp UL (cellBent_hostSelf Y Pp hlet) hNe hNm hNu
    (obimod_cellWireCross₀ Y N R' X E hK hO (WH) Pp UL hN hper h₁ h₂ hUL hNe)

include hlet hN hper h₁ h₂ hUL hNe hNm hNu in
/-- **The column of the centre of the realized uncut host is `d_B⁻¹ e` at the base pair** at the bent datum
(`hcc₀`, Lemma 15.17). -/
theorem cellBent_hcc₀ :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH))) ≫
      ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))) ≫
      RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)) =
        ((((hostDB Y : ℕ) : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO (WH)) :=
  wholeHost_centre_column_base Y N R' X E hK hO Pp UL (cellBent_hostSelf Y Pp hlet) hNe hNm hNu
    (obimod_cellWireCross₀ Y N R' X E hK hO (WH) Pp UL hN hper h₁ h₂ hUL hNe)

/-! ### At the passages of the host for the twisted host product -/

variable (hNw : ∀ b, CellNatural Y N R' X E (cellPassMap Y (hostLetterPassesWhole Y) b))

include hNw hper h₁ h₂ hUL hNe hNm hNu in
/-- **The centre of the realized uncut host is self-adjoint at the base pair** at the passages of the host for the
twisted host product (`hca₀`, Lemmas 15.16 and 15.17). -/
theorem cellBent_hca₀_whole :
    (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) (hostLetterPassesWhole Y) UL))) =
        sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) (hostLetterPassesWhole Y) UL)) :=
  cellBent_hca₀ Y N R' X E hK hO (hostLetterPassesWhole Y) UL (letterHostPass_hostLetterPassesWhole Y) hNw hper h₁ h₂
    hUL hNe hNm hNu

include hNw hper h₁ h₂ hUL hNe hNm hNu in
/-- **The column of the centre of the realized uncut host is `d_B⁻¹ e` at the base pair** at the passages of the host
for the twisted host product (`hcc₀`, Lemmas 15.16 and 15.17). -/
theorem cellBent_hcc₀_whole :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH))) ≫
      ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) (hostLetterPassesWhole Y) UL))) ≫
      RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)) =
        ((((hostDB Y : ℕ) : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO (WH)) :=
  cellBent_hcc₀ Y N R' X E hK hO (hostLetterPassesWhole Y) UL (letterHostPass_hostLetterPassesWhole Y) hNw hper h₁ h₂
    hUL hNe hNm hNu

end RNatCell

end SymPlGH.Evaluation.Odd.Record
