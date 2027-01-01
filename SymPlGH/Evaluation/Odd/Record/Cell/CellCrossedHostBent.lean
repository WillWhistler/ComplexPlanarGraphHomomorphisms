module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossedHostBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.CouponsHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossed-product law of the host of the cell at the bent datum (Lemmas 15.16 and 15.17, Lemma 15.17)

Lemmas 15.16 and 15.17, Lemma 15.17.

The base data of the crossed product of the host of the cell at the bent datum with the wire of the shore `false`:
the realized native twist of the two vacua (`RNatCell.cellBentTwist₀`) and `c` times the realized self-passages of the
vacua followed by their unscaled products (`RNatCell.cellBentBlockMul₀`), both on the block word `[d, dᵛ, d, dᵛ]`.
When these maps are actual and natural and the identities of the vacua are natural (`RNatCell.CellHostCrossInputs`),
**the braided-opposite product of the realized uncut host through its passages through the letters is `ξ` times the
crossed product of the base data whenever `ξ c² = a`** (`RNatCell.cellHost_crossedLaw_bent`), and the base data are
bimodule maps (`RNatCell.obimod_cellBentTwist₀`, `RNatCell.obimod_cellBentBlockMul₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (hd : ∀ a, R.dual (R.dual a) = a)
  {W : R.WireLetters}
  (la : (R.adjoinWire W).Laws) (lb : ((R.bendDatum hd).adjoinWire (W.toBend hd)).Laws)

end RecordDatum

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.EDagY Notation.RngY Notation.WAY Notation.HostY Notation.VacY Notation.ExtY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.Mul₀Y_3 Notation.Unit₀Y_3
  Notation.HtY_HfY_etc Notation.BraidedY Notation.PassY Notation.HRY Notation.WH_UH_etc Notation.Ut_Uf Notation.κY
  Notation.mulY Notation.Rb_3 Notation.lawsb_3 Notation.dWb

set_option hygiene false in
local notation "BLKb" => [dWb, (Rb).dual dWb, dWb, (Rb).dual dWb]

open scoped Notation.PW

/-- **The record word of a vacuum of the host is the block `[d, dᵛ, d, dᵛ]`** at the bent datum, `d` the dual of the
wire letter. -/
theorem cellWord_vac_bent (b : Bool) :
    cellWord Y N R' X E ((VacY) b).alg.obj = [dWb, (Rb).dual dWb, dWb, (Rb).dual dWb] := rfl

/-- **The record word of the uncut host is two blocks `[d, dᵛ, d, dᵛ]`** at the bent datum. -/
theorem cellHostWord_bent :
    cellHostWord Y N R' X E (UH) = [dWb, (Rb).dual dWb, dWb, (Rb).dual dWb, dWb, (Rb).dual dWb, dWb, (Rb).dual dWb] :=
  rfl

/-- **The inputs of the crossed product of the host of the cell**: the native twist of the two vacua and the
self-passages of the vacua followed by their unscaled products are actual and natural, and the identities of the
vacua are natural (Lemmas 15.16 and 15.17). -/
structure CellHostCrossInputs : Prop where
  actual_twist : (cellHostNativeTwist Y).hom ∈ (EActY).actual
  actual_mul : ∀ b, (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual
  natural_twist : CellNatural Y N R' X E (cellHostNativeTwist Y)
  natural_mul : ∀ b, CellNatural Y N R' X E (cellHostBlockSelfMul Y b)
  natural_id : ∀ b, CellNatural Y N R' X E (𝟙 ((VacY) b).alg.obj)

variable {Y N R' X E}

/-- **The realized native twist of the two vacua at the bent datum**, on two blocks `[d, dᵛ, d, dᵛ]`. -/
def cellBentTwist₀ (hA : CellHostCrossInputs Y N R' X E) : (Rb).OMap (BLKb ++ BLKb) (BLKb ++ BLKb) :=
  RecordDatum.ocast (Rn)
    ((cellWord_tensor Y N R' X E (Uf) (Ut)).symm.trans
      (congrArg₂ (· ++ ·) (cellWord_vac_bent Y N R' X E false) (cellWord_vac_bent Y N R' X E true)))
    ((cellWord_tensor Y N R' X E (Ut) (Uf)).symm.trans
      (congrArg₂ (· ++ ·) (cellWord_vac_bent Y N R' X E true) (cellWord_vac_bent Y N R' X E false)))
    (realNat Y N R' X E hK hO (cellHostNativeTwist Y) hA.actual_twist)

/-- **`c` times the realized self-passage of the vacuum `b` followed by its unscaled product** at the bent datum. -/
def cellBentBlockMul₀ (hA : CellHostCrossInputs Y N R' X E) (c : X.L.K) (b : Bool) :
    (Rb).OMap (BLKb ++ BLKb) BLKb :=
  c • RecordDatum.ocast (Rn)
    ((cellWord_tensor Y N R' X E ((VacY) b).alg.obj ((VacY) b).alg.obj).symm.trans
      (congrArg₂ (· ++ ·) (cellWord_vac_bent Y N R' X E b) (cellWord_vac_bent Y N R' X E b)))
    (cellWord_vac_bent Y N R' X E b)
    (realNat Y N R' X E hK hO (cellHostBlockSelfMul Y b) (hA.actual_mul b))

/-- **The realized native twist is an opened bimodule map of the bent datum.** -/
theorem obimod_cellBentTwist₀ (hA : CellHostCrossInputs Y N R' X E) :
    (Rb).OBimod (lawsb) (cellBentTwist₀ hK hO hA) := by
  unfold cellBentTwist₀
  exact obimod_bendDatum N R' X E (RecordDatum.obimod_ocast _ _
    (obimod_realNat Y N R' X E hK hO (g := cellHostNativeTwist Y) hA.actual_twist hA.natural_twist))

/-- **The scaled realized self-passages followed by the products are opened bimodule maps of the bent datum.** -/
theorem obimod_cellBentBlockMul₀ (hA : CellHostCrossInputs Y N R' X E) (c : X.L.K) (b : Bool) :
    (Rb).OBimod (lawsb) (cellBentBlockMul₀ hK hO hA c b) := by
  unfold cellBentBlockMul₀
  exact obimod_bendDatum N R' X E (obimod_smul c (RecordDatum.obimod_ocast _ _
    (obimod_realNat Y N R' X E hK hO (g := cellHostBlockSelfMul Y b) (hA.actual_mul b) (hA.natural_mul b))))

/-- **The crossed-product law of the host of the cell at the bent datum** (Lemmas 15.16 and 15.17,
Lemma 15.17): through the passages of the realized uncut host through the letters, its braided-opposite
product is `ξ` times the crossed product of `c` times the realized self-passages of the vacua followed by their
products through the realized native twist, whenever `ξ c² = a`. -/
theorem cellHost_crossedLaw_bent (hA : CellHostCrossInputs Y N R' X E) (UL : Matrix (Fin q) (Fin q) X.L.K)
    (ξ c : X.L.K) (hξ : ξ * (c * c) = X.ι (WH).a_field.choose) :
    RecordDatum.OCrossedHostLaw (lawsb) (a := BLKb) (b := BLKb) (cellHostWord_bent Y N R' X E) ξ
      (cellHostE Y N R' X E hK hO (WH)) (cellHostMul Y N R' X E hK hO (WH))
      (cellWirePass₀ Y N R' X E hK hO (WH) (PW) UL) (cellBentTwist₀ hK hO hA)
      (cellBentBlockMul₀ hK hO hA c true) (cellBentBlockMul₀ hK hO hA c false) := by
  have hSself := cellBent_hostSelf Y (PW) (letterHostPass_hostLetterPassesWhole Y)
  have h := cellHost_crossedLaw_base Y N R' X E hK hO (PW) hSself (cellWirePass₀ Y N R' X E hK hO (WH) (PW) UL)
    (cellWirePass₀_cellWireLetter Y N R' X E hK hO (WH) (PW) UL) (cellWord_vac_bent Y N R' X E true)
    (cellWord_vac_bent Y N R' X E false) (cellHostWord_bent Y N R' X E) hA.actual_twist (hA.actual_mul true)
    (hA.actual_mul false) hA.natural_twist (hA.natural_mul true) (hA.natural_mul false) hA.natural_id ξ c c hξ
  unfold cellBentTwist₀ cellBentBlockMul₀
  exact (X.bendWire_oCrossedHostLaw_iff E false _ _ _ _ _ _ _ _).2 h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
