module

public import SymPlGH.Paper.Section15PiecesCentreSelector
public import SymPlGH.Paper.Section15BundlesLabelsActPlace
public import SymPlGH.Paper.Section15PiecesClose
public import SymPlGH.Evaluation.Odd.Record.Bent.BentClassCornerPartsTy
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMatesCommOfMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsTyMem
public import SymPlGH.Paper.Section15BundlesCellClassLaws

/-!
# Lemma 15.17(b) and Theorem 15.20 at the bundles: the centre selectors and the laws of the turned pair actions

The centre selectors of the turned pair actions read the projection `P_x` of a label `x` of the centre on the range of
the projection `Θ_j` of a label `j` of `J` as a multiplication by the one-leg selector `g = g_(x,j)`. For a family of
codes on their whole spaces, a map `f` from the coordinates of `J` to those of the centre intertwining the passages of
every code through the lines of the two codes, an action `ρ` of `J` and the centre acting through `ρ` read through `f`:

* on the left, `P_x Θ_j = (L(g) ⊗ 1) Θ_j` with `L(g) = R(g)`, and `L(g) ⊗ 1` commutes with `Θ_j`
  (`centreSelectorLeft_of`);
* on the right, `Θ_j P_x = Θ_j (L(g) ⊗ 1)` (`centreSelectorRight_of`);
* `L(g)` passes every carrier whose passages are natural for `f` (`centreSelector_pass_of`).

The intertwining of the lines is carried along a unitary change of coordinates of the centre
(`lineBlocks_conj`). At the family of (5c), with `υ_J` the action of the bundle of `J` on the doubled wire
(Lemma 15.68) and the centre acting through its left insertion into `J` (CA5), the selectors hold at every numbering,
and `P_x` commutes with `Θ_j` (`bundleCentreSelectorLeft`, `bundleCentreSelectorRight`, `bundleCentreSelector_pass`).

At inputs of the host of the cell over any new codes, the genuine dual pieces commute with the whole turned actions
from the mirror of the passages of the blocks and the commutation of the slot pieces on the other side
(`bundleMatesCommLeftMem`, `bundleMatesCommRightMem`), and the laws of the turned pair actions at the members at
any type follow from the module laws of the whole turned actions and the commutation of the slot pieces
(`bundleBentTurnedLaws`, Lemma 15.17 and Theorem 15.20).

Paper: Lemma 15.17; Lemma 15.17(b); Theorem 15.20; Lemma 15.68; (CA5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural actionReader actionReader_left)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The centre selectors of a family -/

section Generic

/-- **The intertwining of the lines along a unitary change of coordinates**: if `P_J f = f P_Z` and
`P'_Z = V^* P_Z V` for `V V^* = 1`, then `P_J (f V) = (f V) P'_Z`. -/
theorem lineBlocks_conj {A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] [DecidableEq B]
    (PJ : Matrix A A ℂ) (PZ : Matrix B B ℂ) (PZ' : Matrix B' B' ℂ) (f : Matrix A B ℂ) (V : Matrix B B' ℂ)
    (hV : V * Vᴴ = 1) (h : PJ * f = f * PZ) (h' : PZ' = Vᴴ * PZ * V) :
    PJ * (f * V) = (f * V) * PZ' := by
  rw [h', ← Matrix.mul_assoc, h, Matrix.mul_assoc f V, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hV,
    Matrix.one_mul, Matrix.mul_assoc]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ}
  (R : Cs.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The left multiplications commute with the projections of the labels** (Lemma 13.19): for a dagger action `ρ`
of the code of the sort `s`, `(L(v) ⊗ 1) Θ_x = Θ_x (L(v) ⊗ 1)`. -/
theorem openedProj_leftMulM_comm {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ)
    (x : Cs.X s) (v : Fin k → ℂ) :
    (leftMulM R.toSlotFrame.mul v ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (leftMulM R.toSlotFrame.mul v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [R.openedProj_eq_placeReader hρ x]
  exact SymPlGH.Evaluation.Odd.Record.leftComm_of_left _ _
    (fun p a b y => actionReader_left _ R.toSlotFrame.mul_assoc _ _ p a b y) v

/-- **The left centre selector** (Lemma 15.17(b)): for codes on their whole spaces, a map `f` intertwining
the passages of every code through the lines of `J` and `Z`, a dagger action `ρ` of `J` and `Z` acting through `ρ`
read through `f`, the one-leg selector `g = g_(x,j)` has `L(g) = R(g)`, the projection of the label `x` of `Z` reads
on the range of the projection of the label `j` of `J` as `P_x Θ_j = (L(g) ⊗ 1) Θ_j`, and `L(g) ⊗ 1` commutes with
`Θ_j`. -/
theorem centreSelectorLeft_of (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ} (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    (h : ∀ t (a c : (F.code t).H), passageBlock (F.T t sJ) a c * f = f * passageBlock (F.T t sZ) a c)
    {ρ : Matrix Y ((F.code sJ).H × Y) ℂ} (hρ : (F.code sJ).PlaceAction ρ)
    (hZ : (F.code sZ).PlaceAction (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ))
    (x : Cs.X sZ) (j : Cs.X sJ) :
    leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) =
        rightMulM R.toSlotFrame.mul (centreJointSelector R f x j) ∧
      R.openedProj sZ (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ) x * R.openedProj sJ ρ j =
        (leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj sJ ρ j ∧
      (leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj sJ ρ j =
        R.openedProj sJ ρ j * (leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hc := centreJointSelector_central_of R hP f h x j
  refine ⟨hc, ?_, openedProj_leftMulM_comm R hρ j _⟩
  rw [hc]
  exact centreLabel_selector_eq_of R f hρ hZ x j

/-- **The right centre selector** (Lemma 15.17(b)): under the hypotheses of the left selector,
`Θ_j P_x = Θ_j (L(g) ⊗ 1)` for the one-leg selector `g = g_(x,j)`. -/
theorem centreSelectorRight_of (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ} (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    (h : ∀ t (a c : (F.code t).H), passageBlock (F.T t sJ) a c * f = f * passageBlock (F.T t sZ) a c)
    {ρ : Matrix Y ((F.code sJ).H × Y) ℂ} (hρ : (F.code sJ).PlaceAction ρ)
    (hZ : (F.code sZ).PlaceAction (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ))
    (x : Cs.X sZ) (j : Cs.X sJ) :
    R.openedProj sJ ρ j * R.openedProj sZ (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ) x =
      R.openedProj sJ ρ j * (leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  obtain ⟨_, hs, hcomm⟩ := centreSelectorLeft_of R hP f h hρ hZ x j
  exact CentreSelector.reverse _ _ _ (R.openedProj_conjTranspose hZ x) (R.openedProj_conjTranspose hρ j)
    (R.openedProj_mul_self hρ j) hs hcomm.symm

/-- **The centre selector passes the carriers** (Lemmas 13.19 and 15.17): under the hypotheses of the left selector,
`L(g)` for the one-leg selector `g = g_(x,j)` passes every carrier `U` whose passages are natural for `f`. -/
theorem centreSelector_pass_of (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ} (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    (h : ∀ t (a c : (F.code t).H), passageBlock (F.T t sJ) a c * f = f * passageBlock (F.T t sZ) a c)
    (x : Cs.X sZ) (j : Cs.X sJ) (U : F.Carrier Y) (hu : MatrixPassNatural (U.pass sJ) (U.pass sZ) fᴴ) :
    MatrixPassNatural (R.carrierPass U) (R.carrierPass U) (leftMulM R.toSlotFrame.mul (centreJointSelector R f x j)) := by
  rw [centreJointSelector_central_of R hP f h x j]
  exact CentreSelector.slot_pass R _ _ hP f (passNatural_adjoint_of_lineBlocks hP f h) U hu

end Generic

/-! ### At the family of (5c): the centre acting through `υ_J` -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "υJ" => bundlePairAct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρυ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreJLift M xfer roots conj keep positive d hpc) (υJ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "gυ" => centreJointSelector R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) x j

/-- **The left centre selector at the bundles** (Lemmas 15.17(b) and 15.68): at every numbering of the
family of (5c), with `υ_J` the action of the bundle of `J` on the doubled wire and the centre acting through `υ_J`
read through the lift of its left insertion, the one-leg selector `g = g_(x,j)` has `L(g) = R(g)`,
`P_x Θ_j = (L(g) ⊗ 1) Θ_j`, `L(g) ⊗ 1` commutes with `Θ_j`, and `P_x` commutes with `Θ_j`. -/
theorem bundleCentreSelectorLeft (lxfer : LocalToFine D period M.X hl hr) (Cs : (Fp).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    leftMulM R.toSlotFrame.mul (gυ) = rightMulM R.toSlotFrame.mul (gυ) ∧
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρυ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j =
        (leftMulM R.toSlotFrame.mul (gυ) ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j ∧
      (leftMulM R.toSlotFrame.mul (gυ) ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j =
        R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j *
          (leftMulM R.toSlotFrame.mul (gυ) ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ∧
      R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρυ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j =
        R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρυ) x := by
  have hJ := bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true
  have hZ := bundleCode_placeAction_through hJ (centreJLift_isLift M xfer roots conj keep positive d hpc)
    centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob
  obtain ⟨h1, h2, h3⟩ := centreSelectorLeft_of R (partC_code_P M xfer roots conj keep positive d hpc lxfer)
    (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    (joint_lift_line_natural M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
      (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc)) (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
      (centreJLift_isLift M xfer roots conj keep positive d hpc)) hJ hZ x j
  exact ⟨h1, h2, h3, (partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R x j).symm⟩

/-- **The right centre selector at the bundles** (Lemmas 15.17(b) and 15.68): at every numbering of the
family of (5c), `Θ_j P_x = Θ_j (L(g) ⊗ 1) = (L(g) ⊗ 1) Θ_j` for the one-leg selector `g = g_(x,j)`. -/
theorem bundleCentreSelectorRight (lxfer : LocalToFine D period M.X hl hr) (Cs : (Fp).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρυ) x =
        R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j *
          (leftMulM R.toSlotFrame.mul (gυ) ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ∧
      R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρυ) x =
        (leftMulM R.toSlotFrame.mul (gυ) ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) (υJ) j := by
  obtain ⟨_, h2, h3, h4⟩ := bundleCentreSelectorLeft M xfer roots conj keep positive d hpc lxfer Cs R x j
  exact ⟨by rw [← h3, ← h2, h4], by rw [← h4, h2]⟩

/-- **The centre selector at the bundles passes the carriers** (Lemmas 13.19 and 15.17(b)): at every
numbering of the family of (5c), `L(g)` for the one-leg selector `g = g_(x,j)` passes every carrier whose passages
are natural for the lift of the left insertion of the centre into `J`. -/
theorem bundleCentreSelector_pass (lxfer : LocalToFine D period M.X hl hr) (Cs : (Fp).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) {Y : Type} [Fintype Y] [DecidableEq Y] (U : (Fp).Carrier Y)
    (hu : MatrixPassNatural (U.pass (Sum.inr (Sum.inr (Sum.inr true)))) (U.pass (Sum.inr (Sum.inr (Sum.inl ()))))
      (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)ᴴ) :
    MatrixPassNatural (R.carrierPass U) (R.carrierPass U) (leftMulM R.toSlotFrame.mul (gυ)) :=
  centreSelector_pass_of R (partC_code_P M xfer roots conj keep positive d hpc lxfer)
    (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    (joint_lift_line_natural M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
      (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc)) (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
      (centreJLift_isLift M xfer roots conj keep positive d hpc)) x j U hu


/-! ### The commutation at the genuine dual pieces, at any new codes -/

section Mates

open CategoryTheory MonoidalCategory
open SymPlGH.Even.Record (pointReaders)
open RecordDatum RNatCell
open scoped SymPlGH.Evaluation.Odd.Record.Notation.PremC

set_option hygiene false in
local notation "ObC" => RNatCell.bentCellOrbit cell N R' X E

set_option hygiene false in
local notation "ID" => B.data

set_option hygiene false in
local notation "cwC" => X.cellWireLetter R' E

set_option hygiene false in
local notation "RbC" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsC" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPC" => Np.bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
local notation "H8C" => [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true), cwC true,
  (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)]

set_option hygiene false in
local notation "IbJ" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "WbJ" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "RbJ" => (IbJ).datum.adjoinWire (WbJ)

set_option hygiene false in
local notation "hWbJ" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "lawsbJ" => adjoinWire_laws (IbJ).laws (hWbJ)

set_option hygiene false in
local notation "dWJ" => ((RbJ).dual (RecordDatum.wire (R := X.fusedDatum E)) : Fin (RbJ).letters)

set_option hygiene false in
local notation "snWJ" => RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWbJ)

set_option hygiene false in
local notation "P₁J" => RecordDatum.letterSnakePairing (lawsbJ) (snWJ) (dWJ)

set_option hygiene false in
local notation "P₂J" => (RecordDatum.OPairing.dualLetter (lawsbJ) (snWJ) (dWJ) rfl).P

set_option hygiene false in
local notation "KWC" => RNatCell.wholeHostCode cell

set_option maxHeartbeats 1600000 in
/-- **The commutation with the whole turned left actions at the genuine dual pieces, at any new codes** (Lemmas 15.16,
15.17 and 15.23): at inputs of the host of the cell over any new codes with the naturality of the twist, of the
passages and charts of the blocks and of their identities, the vacua their own mates with their forms the nested
caps, and the swap identity of the turned side actions, for every lawful family of members and choice of vacua with
the vacuum of a genuine dual piece that of its slot piece at the transported member: the commutation of the live slot
pieces with the whole turned right actions gives that of the live genuine dual pieces with the whole turned left
actions. -/
theorem bundleMatesCommLeftMem (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))) (E : X.ExtendedReaders)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (B : RNatCell.CellBentInputs cell Np R' X E hK hO)
    (hc : FusedSlotCountsAt B.data.dB X E)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (hNκ : CellNatural cell N R' X E (cellTwistMap cell))
    (hNBo : ∀ b x, CellNatural cell N R' X E (blockPassMap cell b x))
    (hNCo : ∀ b, CellNatural cell N R' X E (cellChart cell b))
    (hNi : ∀ b, CellNatural cell N R' X E (𝟙 (blockWord cell b)))
    (hNe : CellNatural cell N R' X E (CellWordCode.eOf (KWC)))
    (hEt : ∀ b, CellVacSelfMate cell N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hcX : ∀ b, CellVacFormCap cell N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hpD : ∀ v b, (ID).bp.passD v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassD₀ cell N R' X E (ID).hK (ID).hO b))
    (hpDv : ∀ v b, (ID).bp.passDv v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassDv₀ cell N R' X E (ID).hK (ID).hO b))
    (hpC : ∀ v b, (ID).bp.chart v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellChartRec cell N R' X E (ID).hK (ID).hO b))
    (he : ∀ v : (ID).cw.vacua.V, HEq ((ID).cw.vacua.e v)
      ((ObC).mapAt (lawsC) (RNatCell.cellHostE cell N R' X E (ID).hK (ID).hO (KWC)) v))
    (hsw : ∀ (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (h₁ : RNatCell.cellWord cell N R' X E (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (h₂ : RNatCell.cellWord cell N R' X E (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v),
      (RecordDatum.ocast (RbC) (by rw [hH]; rfl) rfl
        (RecordDatum.ocomp (lawsC) ((ID).bp.turnD v false)
          (RecordDatum.otensor (lawsC) (RecordDatum.oid (lawsC) [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual
            (cwC true)]) ((ID).bp.turnD v true)) :
          (RbC).OMap ([cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)] ++ ([cwC true, (RbC).dual
            (cwC true), cwC true, (RbC).dual (cwC true)] ++ [cwC true])) [cwC true]) :
        (RbC).OMap ((ID).cw.vacua.host v ++ [cwC true]) [cwC true]) =
      RecordDatum.ocomp (lawsC) ((ID).cw.vacua.turnedSideRU (ID).bp v hH)
        (RecordDatum.otensor (lawsC) (RecordDatum.ocast (RbC) h₁ h₂
          (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v)) (RecordDatum.oid (lawsC) [cwC true])))
    (Mb : ((RbJ).Reg → (IbJ).L.K) → ((RbJ).Reg → (IbJ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X E Mb)
    (vsel : ((RbJ).Reg → (IbJ).L.K) → Fin (IbJ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (hpiece : (PremC).PieceTypesMem Mb vsel) (hV : (PremC).MateVacuaMem Mb vsel)
    (hFR : (PremC).SlotsCommRightOwnMem Mb vsel hpiece) :
    (PremC).MatesCommLeftMem Mb vsel hpiece := by
  have hGi : ∀ b, _ := fun b =>
    RNatCell.cellPassMirrorEval_of cell N R' X E (ID).hK (ID).hO (X.adjoinWireDatum_snake R' E) b
      (hNBo b true) (hNBo b false) (hNi b) (hcX b)
  have hHd : ∀ v : (ID).cw.vacua.V, (ID).cw.vacua.host v = H8C := fun v => by kernel_exact (ID).hH
  have hu : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell N R' X E
      (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell N R' X E _ _).symm.trans (hHd v).symm
  have hv : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell N R' X E
      (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell N R' X E _ _).symm.trans (hHd v).symm
  let Θd : ∀ v : (ID).cw.vacua.V, (RbC).OMap ((ID).cw.vacua.host v) ((ID).cw.vacua.host v) := fun v =>
    RecordDatum.ocast (RbC) (hu v) (hv v) (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v)
  have hΘd : ∀ v, HEq (Θd v) (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v) := fun v =>
    RecordDatum.heq_ocast _ _ _
  have hξd : Star.star (X.L.complexEmbedding (ID).ξ) = X.L.complexEmbedding (ID).ξ := by
    kernel_exact RNatCell.cellTurnedScale_star cell X
  have hT : ∀ v, (ID).cw.vacua.TurnBlockMirrorSame (ID).bp
      (RecordDatum.OPairing.ofLetter (lawsC) (RNatCell.snake_bend N R' X E
        (X.adjoinWireDatum_snake R' E)) (cwC true)).P
      (RecordDatum.OPairing.dualLetter (lawsC) (RNatCell.snake_bend N R' X E
        (X.adjoinWireDatum_snake R' E)) (cwC true) rfl).P v := fun v =>
    (ID).turnBlockMirrorSame_of_parts hNBo hNCo hNi hEt hcX (fun b => by kernel_exact hGi b) (ID).bp (ID).hbp id
      hpD hpDv hpC v
  have hθd := fun v : (ID).cw.vacua.V => crossApp% (RecordDatum.RecordVacua.wordRd_swap_of_ocomp (ID).cw.vacua
      (d := cwC true)) (ID).bp (ID).hbp v (hHd v) (Θd v)
      (RNatCell.obimod_cellTwistTheta cell R' X E (ID).hK (ID).hO hNκ v (hu v) (hv v))
      (hsw v (hHd v) (hu v) (hv v))
  have hmir := fun v : (ID).cw.vacua.V => crossApp% ((ID).wholeLetterMirrorT_of_parts) hNi hNκ hEt (ID).bp (ID).hbp
    (@id (ID).cw.vacua.V) hξd v (hHd v) (he v) (Θd v) (hΘd v) (hT v) (hθd v)
  have hθE := fun v => (ID).twist_adj_comp_rE hNκ hNe id v (hHd v) (he v) (Θd v) (hΘd v)
  have hside : ∀ a, (PremC).Fl.side (dWJ)
      (base := (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)) a = true :=
    fun a => by kernel_exact RNatCell.CellBentData.side_eq_true B.data a
  have hm := (PremC).mateSlotsMem_of_wire (X.fusedBend_snakeSys E.srt E.rs E.readerL)
    (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) (snWJ) (ID).hU.2 (ID).hUL
    (X.obimod_fusedSourceIso R' E (X.adjoinWireDatum_laws E false) (ID).hper (ID).h₁ (ID).h₂ (ID).hUL)
    (fun c => by kernel_exact (rfl : X.wireFl R' E c = X.wireFl R' E c))
    (fun c => by kernel_exact HEq.refl (X.wireφ R' E (X.adjoinWireDatum_laws E false) (ID).UL c))
    (fun a => rfl) Mb hMb
  let θJ : ∀ v : (PremC).Cw.vacua.V, (PremC).Cw.vacua.rH v ⟶ (PremC).Cw.vacua.rH v := fun v => by
    kernel_exact RecordDatum.wordRd (lawsC) (Θd v)
  exact (PremC).matesCommLeftMem_of_twistedMirrorsAt Mb vsel hpiece hMb hV (P₁J) (P₂J) θJ
    (fun v => (RecordDatum.wordDagger (lawsbJ)).adjoint (θJ v)) (fun v => by kernel_exact hθE v) hside
    (fun v => by kernel_exact hmir v) hm hFR

set_option maxHeartbeats 1600000 in
/-- **The commutation with the whole turned right actions at the genuine dual pieces, at any new codes** (Lemmas
15.16, 15.17 and 15.23): under the hypotheses of `bundleMatesCommLeftMem`, the commutation of the live slot pieces
with the whole turned left actions gives that of the live genuine dual pieces with the whole turned right actions. -/
theorem bundleMatesCommRightMem (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))) (E : X.ExtendedReaders)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (B : RNatCell.CellBentInputs cell Np R' X E hK hO)
    (hc : FusedSlotCountsAt B.data.dB X E)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (hNκ : CellNatural cell N R' X E (cellTwistMap cell))
    (hNBo : ∀ b x, CellNatural cell N R' X E (blockPassMap cell b x))
    (hNCo : ∀ b, CellNatural cell N R' X E (cellChart cell b))
    (hNi : ∀ b, CellNatural cell N R' X E (𝟙 (blockWord cell b)))
    (hNe : CellNatural cell N R' X E (CellWordCode.eOf (KWC)))
    (hEt : ∀ b, CellVacSelfMate cell N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hcX : ∀ b, CellVacFormCap cell N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hpD : ∀ v b, (ID).bp.passD v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassD₀ cell N R' X E (ID).hK (ID).hO b))
    (hpDv : ∀ v b, (ID).bp.passDv v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassDv₀ cell N R' X E (ID).hK (ID).hO b))
    (hpC : ∀ v b, (ID).bp.chart v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellChartRec cell N R' X E (ID).hK (ID).hO b))
    (he : ∀ v : (ID).cw.vacua.V, HEq ((ID).cw.vacua.e v)
      ((ObC).mapAt (lawsC) (RNatCell.cellHostE cell N R' X E (ID).hK (ID).hO (KWC)) v))
    (hsw : ∀ (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (h₁ : RNatCell.cellWord cell N R' X E (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) =
        (ID).cw.vacua.host v)
      (h₂ : RNatCell.cellWord cell N R' X E (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) =
        (ID).cw.vacua.host v),
      (RecordDatum.ocast (RbC) (by rw [hH]; rfl) rfl
        (RecordDatum.ocomp (lawsC) ((ID).bp.turnD v false)
          (RecordDatum.otensor (lawsC) (RecordDatum.oid (lawsC) [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual
            (cwC true)]) ((ID).bp.turnD v true)) :
          (RbC).OMap ([cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)] ++ ([cwC true, (RbC).dual
            (cwC true), cwC true, (RbC).dual (cwC true)] ++ [cwC true])) [cwC true]) :
        (RbC).OMap ((ID).cw.vacua.host v ++ [cwC true]) [cwC true]) =
      RecordDatum.ocomp (lawsC) ((ID).cw.vacua.turnedSideRU (ID).bp v hH)
        (RecordDatum.otensor (lawsC) (RecordDatum.ocast (RbC) h₁ h₂
          (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v)) (RecordDatum.oid (lawsC) [cwC true])))
    (Mb : ((RbJ).Reg → (IbJ).L.K) → ((RbJ).Reg → (IbJ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X E Mb)
    (vsel : ((RbJ).Reg → (IbJ).L.K) → Fin (IbJ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (hpiece : (PremC).PieceTypesMem Mb vsel) (hV : (PremC).MateVacuaMem Mb vsel)
    (hFL : (PremC).SlotsCommLeftOwnMem Mb vsel hpiece) :
    (PremC).MatesCommRightMem Mb vsel hpiece := by
  have hGi : ∀ b, _ := fun b =>
    RNatCell.cellPassMirrorEval_of cell N R' X E (ID).hK (ID).hO (X.adjoinWireDatum_snake R' E) b
      (hNBo b true) (hNBo b false) (hNi b) (hcX b)
  have hHd : ∀ v : (ID).cw.vacua.V, (ID).cw.vacua.host v = H8C := fun v => by kernel_exact (ID).hH
  have hu : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell N R' X E
      (RNatCell.blockWord cell false ⊗ RNatCell.blockWord cell true) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell N R' X E _ _).symm.trans (hHd v).symm
  have hv : ∀ v : (ID).cw.vacua.V, RNatCell.cellWord cell N R' X E
      (RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false) = (ID).cw.vacua.host v := fun v =>
    (RNatCell.cellWord_tensor cell N R' X E _ _).symm.trans (hHd v).symm
  let Θd : ∀ v : (ID).cw.vacua.V, (RbC).OMap ((ID).cw.vacua.host v) ((ID).cw.vacua.host v) := fun v =>
    RecordDatum.ocast (RbC) (hu v) (hv v) (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v)
  have hΘd : ∀ v, HEq (Θd v) (RNatCell.cellTwistTheta cell N R' X E (ID).hK (ID).hO (ObC) v) := fun v =>
    RecordDatum.heq_ocast _ _ _
  have hξd : Star.star (X.L.complexEmbedding (ID).ξ) = X.L.complexEmbedding (ID).ξ := by
    kernel_exact RNatCell.cellTurnedScale_star cell X
  have hT : ∀ v, (ID).cw.vacua.TurnBlockMirrorSame (ID).bp
      (RecordDatum.OPairing.ofLetter (lawsC) (RNatCell.snake_bend N R' X E
        (X.adjoinWireDatum_snake R' E)) (cwC true)).P
      (RecordDatum.OPairing.dualLetter (lawsC) (RNatCell.snake_bend N R' X E
        (X.adjoinWireDatum_snake R' E)) (cwC true) rfl).P v := fun v =>
    (ID).turnBlockMirrorSame_of_parts hNBo hNCo hNi hEt hcX (fun b => by kernel_exact hGi b) (ID).bp (ID).hbp id
      hpD hpDv hpC v
  have hθd := fun v : (ID).cw.vacua.V => crossApp% (RecordDatum.RecordVacua.wordRd_swap_of_ocomp (ID).cw.vacua
      (d := cwC true)) (ID).bp (ID).hbp v (hHd v) (Θd v)
      (RNatCell.obimod_cellTwistTheta cell R' X E (ID).hK (ID).hO hNκ v (hu v) (hv v))
      (hsw v (hHd v) (hu v) (hv v))
  have hmir := fun v : (ID).cw.vacua.V => crossApp% ((ID).wholeLetterMirrorT_of_parts) hNi hNκ hEt (ID).bp (ID).hbp
    (@id (ID).cw.vacua.V) hξd v (hHd v) (he v) (Θd v) (hΘd v) (hT v) (hθd v)
  have hside : ∀ a, (PremC).Fl.side (dWJ)
      (base := (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)) a = true :=
    fun a => by kernel_exact RNatCell.CellBentData.side_eq_true B.data a
  have hm := (PremC).mateSlotsMem_of_wire (X.fusedBend_snakeSys E.srt E.rs E.readerL)
    (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) (snWJ) (ID).hU.2 (ID).hUL
    (X.obimod_fusedSourceIso R' E (X.adjoinWireDatum_laws E false) (ID).hper (ID).h₁ (ID).h₂ (ID).hUL)
    (fun c => by kernel_exact (rfl : X.wireFl R' E c = X.wireFl R' E c))
    (fun c => by kernel_exact HEq.refl (X.wireφ R' E (X.adjoinWireDatum_laws E false) (ID).UL c))
    (fun a => rfl) Mb hMb
  let θJ : ∀ v : (PremC).Cw.vacua.V, (PremC).Cw.vacua.rH v ⟶ (PremC).Cw.vacua.rH v := fun v => by
    kernel_exact RecordDatum.wordRd (lawsC) (Θd v)
  have hpJ : (RbJ).PivotalBends' := by kernel_exact X.adjoinWireDatum_pivotalBends' E false
  exact (PremC).matesCommRightMem_of_twistedMirrorsAt Mb vsel hpiece hMb hV (P₁J) (P₂J)
    (RecordDatum.OPairing.ofLetter_coevaluation_adjoint (lawsbJ) hpJ (snWJ) (dWJ) rfl)
    (RecordDatum.OPairing.dualLetter_coevaluation_adjoint (lawsbJ) hpJ (snWJ) (dWJ) rfl) θJ hside
    (fun v => by kernel_exact hmir v) hm hFL

end Mates

/-! ### The laws of the turned pair actions at the members, at any new codes -/

section Turned

open CategoryTheory MonoidalCategory
open SymPlGH.Even.Record (pointReaders)
open RecordDatum RNatCell
open scoped SymPlGH.Evaluation.Odd.Record.Notation.PremC SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mulY SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacY SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsY_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixY_2 SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutY_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealY_2

set_option hygiene false in
local notation "ObC" => RNatCell.bentCellOrbit Y N R' X E

set_option hygiene false in
local notation "ID" => B.data

set_option hygiene false in
local notation "cwC" => X.cellWireLetter R' E

set_option hygiene false in
local notation "RbC" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsC" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPC" => Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

set_option hygiene false in
local notation "H8C" => [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true), cwC true,
  (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)]

set_option hygiene false in
local notation "IbJ" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "WbJ" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "RbJ" => (IbJ).datum.adjoinWire (WbJ)

set_option hygiene false in
local notation "hWbJ" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "lawsbJ" => adjoinWire_laws (IbJ).laws (hWbJ)

set_option hygiene false in
local notation "dWJ" => ((RbJ).dual (RecordDatum.wire (R := X.fusedDatum E)) : Fin (RbJ).letters)

set_option hygiene false in
local notation "snWJ" => RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys E.srt E.rs E.readerL) (hWbJ)

set_option hygiene false in
local notation "P₁J" => RecordDatum.letterSnakePairing (lawsbJ) (snWJ) (dWJ)

set_option hygiene false in
local notation "P₂J" => (RecordDatum.OPairing.dualLetter (lawsbJ) (snWJ) (dWJ) rfl).P

set_option hygiene false in
local notation "KWC" => RNatCell.wholeHostCode Y

set_option maxHeartbeats 1600000 in
/-- **The laws of the turned pair actions at the members at any type, at any new codes** (Lemmas 15.16, 15.17, 15.23
and 15.24, at the bundles with the readers of the action `υ_J`): at inputs of the host of the cell over any new codes
with the naturality of the strands, of the passages and charts of the blocks, of the products and identities of the
vacua and of the twist, the inputs of the crossed product of the host, the vacua their own mates with their forms
the nested caps, and the realized passages, charts, vacua and swap identity of the inputs: for every lawful family of
members below the corners and choice of vacua with the types of the pieces at the members, the vacuum of a genuine
dual piece that of its slot piece at the transported member, and the live slot pieces commuting with the whole
turned left and right actions, the host pair laws hold at every type at the vacuum of a member whose cut units fix
the piece. -/
theorem bundleBentTurnedLaws (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))) (E : X.ExtendedReaders)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (B : RNatCell.CellBentInputs Y Np R' X E hK hO)
    (hc : FusedSlotCountsAt B.data.dB X E)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (hNS : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNX : ∀ x b, CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b)))
    (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E)
    (hNm : ∀ b, CellNatural Y N R' X E (mulY b))
    (hNκ : CellNatural Y N R' X E (cellTwistMap Y))
    (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KWC)))
    (hA : CellHostCrossInputs Y N R' X E)
    (hEt : ∀ b, CellVacSelfMate Y N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hcX : ∀ b, CellVacFormCap Y N R' X E hK hO (X.adjoinWireDatum_snake R' E) b)
    (hpD : ∀ v b, (ID).bp.passD v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassD₀ Y N R' X E (ID).hK (ID).hO b))
    (hpDv : ∀ v b, (ID).bp.passDv v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellPassDv₀ Y N R' X E (ID).hK (ID).hO b))
    (hpC : ∀ v b, (ID).bp.chart v b =
      RecordDatum.otwist (lawsC) ((ObC).shift v) (RNatCell.cellChartRec Y N R' X E (ID).hK (ID).hO b))
    (he : ∀ v : (ID).cw.vacua.V, HEq ((ID).cw.vacua.e v)
      ((ObC).mapAt (lawsC) (RNatCell.cellHostE Y N R' X E (ID).hK (ID).hO (KWC)) v))
    (hsw : ∀ (v : (ID).cw.vacua.V) (hH : (ID).cw.vacua.host v = H8C)
      (h₁ : RNatCell.cellWord Y N R' X E (RNatCell.blockWord Y false ⊗ RNatCell.blockWord Y true) =
        (ID).cw.vacua.host v)
      (h₂ : RNatCell.cellWord Y N R' X E (RNatCell.blockWord Y true ⊗ RNatCell.blockWord Y false) =
        (ID).cw.vacua.host v),
      (RecordDatum.ocast (RbC) (by rw [hH]; rfl) rfl
        (RecordDatum.ocomp (lawsC) ((ID).bp.turnD v false)
          (RecordDatum.otensor (lawsC) (RecordDatum.oid (lawsC) [cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual
            (cwC true)]) ((ID).bp.turnD v true)) :
          (RbC).OMap ([cwC true, (RbC).dual (cwC true), cwC true, (RbC).dual (cwC true)] ++ ([cwC true, (RbC).dual
            (cwC true), cwC true, (RbC).dual (cwC true)] ++ [cwC true])) [cwC true]) :
        (RbC).OMap ((ID).cw.vacua.host v ++ [cwC true]) [cwC true]) =
      RecordDatum.ocomp (lawsC) ((ID).cw.vacua.turnedSideRU (ID).bp v hH)
        (RecordDatum.otensor (lawsC) (RecordDatum.ocast (RbC) h₁ h₂
          (RNatCell.cellTwistTheta Y N R' X E (ID).hK (ID).hO (ObC) v)) (RecordDatum.oid (lawsC) [cwC true])))
    (Mb : ((RbJ).Reg → (IbJ).L.K) → ((RbJ).Reg → (IbJ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X E Mb)
    (vsel : ((RbJ).Reg → (IbJ).L.K) → Fin (IbJ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (hpiece : (PremC).PieceTypesMem Mb vsel) (hV : (PremC).MateVacuaMem Mb vsel)
    (hSL : (PremC).SlotsCommLeftOwnMem Mb vsel hpiece) (hSR : (PremC).SlotsCommRightOwnMem Mb vsel hpiece) :
    (PremC).TurnedLawsTy Mb vsel := by
  have hT := RNatCell.cellTurnedModLaws_of hK hO hA (RNatCell.cupWire_actual Y)
    (X.adjoinWireDatum_pivotalBends' _ false) hNS hNX hNB hNC hNm
  have hb : (PremC).TurnedBaseLaws := by
    kernel_exact kapp% (@RNatCell.CellBentInputs.turnedBaseLaws_at) q P R₀ D period inferInstance pair S C finite
      inferInstance inferInstance Y N Np Cd k' R' X E hK hO B hc rd hδ hsupp hav hw hc₀ hpD hpDv hpC hNB hNC hA hT
  have hW := (PremC).wholeTurnedLaws_of_inputs ((PremC).wholeTurnedInputs_of_baseLaws hb)
  have hL := (PremC).wholeReadersLeftMem_of_slotsMatesComm Mb vsel hpiece hSL
    (bundleMatesCommLeftMem Y Np R' X E hK hO rd hδ hav hsupp B hc hw hc₀ hNκ hNB hNC hNS hNe hEt hcX hpD hpDv hpC
      he hsw Mb hMb vsel hpiece hV hSR)
  have hR := (PremC).wholeReadersRightMem_of_slotsComm Mb vsel hpiece hSR
    (bundleMatesCommRightMem Y Np R' X E hK hO rd hδ hav hsupp B hc hw hc₀ hNκ hNB hNC hNS hNe hEt hcX hpD hpDv hpC
      he hsw Mb hMb vsel hpiece hV hSL)
  exact (PremC).turnedLawsTy_of_wholeMem Mb vsel hpiece hW hL hR

end Turned

end SymPlGH.Paper.Section15Steps
