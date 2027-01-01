module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePointColumn
public import SymPlGH.Evaluation.Odd.Record.TwistedRightMulComm
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosHostBimod
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized position twisted by a slot action is the twisted reference pin (Lemma 15.17)

See Lemma 15.17.

The right multiplication by the central element realizing the position is the reference pin read in `ℂ`
(`RNatCell.position_rightMul_eq_refPin`), and twisted by a slot action it is the twisted pin
(`RNatCell.position_twisted_eq_refPin`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RecordDatum

/-- A realization reading the right multiplication by `x` as the indicator at `o` identifies its
complex image with the reference pin `F o`. -/
theorem refPin_of_realization {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    {T : Type} [Fintype T] [DecidableEq T]
    (F : T → Matrix R.Reg R.Reg ℂ) (o : T) (x : R.Reg → L.K)
    (f : R.OMap [] []) (hxc : R.IsCentral x) (hpx : f = ocut R x (oid laws []))
    (U : T → Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ)
    (he : R.unitValC laws f = ∑ t, F t ⊗ₖ U t)
    (hp : ∀ t, U t () () = if t = o ∧ t = o then 1 else 0) :
    (R.rightMul x).map L.complexEmbedding = F o := by
  rw [hpx, ← rmulO_eq_ocut hxc] at he
  ext i j
  have hh := congrFun (congrFun he (i, ())) (j, ())
  change L.complexEmbedding (atUnit (R.regAlgebra laws) (rmulO laws x) (i, ()) (j, ())) = _ at hh
  rw [atUnit_rmulO, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.sum_apply] at hh
  simpa only [Matrix.kroneckerMap_apply, hp, and_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.map_apply] using hh

/-- The reference pin twisted by a slot action is conjugated by the complex slot actions. -/
theorem refPin_twist {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    (F : Matrix R.Reg R.Reg ℂ) (g : R.Perms) (x : R.Reg → L.K)
    (h : (R.rightMul x).map L.complexEmbedding = F) :
    (R.rightMul (R.slotAction g *ᵥ x)).map L.complexEmbedding =
      (R.slotAction g).map L.complexEmbedding * F * (R.slotAction g⁻¹).map L.complexEmbedding := by
  rw [← h, ← Matrix.map_mul, ← Matrix.map_mul, slotAction_rightMul_conj laws g x]

end RecordDatum

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.Rn_2
variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Fn" s:max => frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s))

set_option hygiene false in
local notation "lawN" => X.adjoinWireDatum_laws E false

set_option maxHeartbeats 1800000 in
/-- The complex right multiplication by a central realised position is the reference pin at the cell
pair point. -/
theorem position_rightMul_eq_refPin {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : realNat Y N R' X E hK hO (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (lawN) (cellWord Y N R' X E (𝟙_ _)))) :
    ((Rn).rightMul x).map X.L.complexEmbedding = Fn (cellPairPt S) := by
  kernel_exact RecordDatum.refPin_of_realization (lawN) (fun s => Fn s) (cellPairPt S) x _
    hxc hpx _ (unitValC_realNat_eq_sum_pairReadAll Y N R' X E hK hO (cellPosAW_actual Y))
      (fun t => pairReadAll_cellPosAW Y t t () ())

set_option maxHeartbeats 1500000 in
/-- The twisted complex right multiplication by a central realised position is the twisted reference
pin. -/
theorem position_twisted_eq_refPin {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : realNat Y N R' X E hK hO (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (lawN) (cellWord Y N R' X E (𝟙_ _))))
    (g : (Rb).Perms) :
    ((Rb).rightMul ((Rb).slotAction g *ᵥ x)).map X.L.complexEmbedding =
      ((Rb).slotAction g).map X.L.complexEmbedding * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fn (cellPairPt S)) *
        ((Rb).slotAction g⁻¹).map X.L.complexEmbedding := by
  kernel_exact RecordDatum.refPin_twist (lawsb) (Fn (cellPairPt S)) g x
    (position_rightMul_eq_refPin Y R' X E hK hO hxc hpx)

end RNatCell
end Bent
end SymPlGH.Evaluation.Odd.Record
