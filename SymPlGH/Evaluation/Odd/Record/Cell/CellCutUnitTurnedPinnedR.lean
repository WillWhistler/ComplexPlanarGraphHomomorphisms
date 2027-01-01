module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitTurnedPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsOps
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy
public import SymPlGH.Evaluation.Odd.Record.RightCutOpKron
public import SymPlGH.Evaluation.Odd.Record.ReaderCutLand
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right turned action of the host of the cell on the cut unit, pinned, and its landing (Lemma 15.17)

Lemma 15.17 (the right action on `dᵛ` carried back through `d`), Lemma 15.17
(the copy at slot `i`; reading the diagonal at the common reference: the passages of the copy through `S` and
`Sᵛ`), Lemma 15.18.

`RNatCell.unitValC_cutUnit_turnedSideL_pinned`: **at the wire cell of the host of the cell, the right action of the
host on `dᵛ` after the cut of the block `k` at `v`, on the cut unit, is
`ξ Σ_(s, (q, t)) α_g (F_s B'_(q t)) α_g⁻¹ ⊗ P_s ((Q_(q t) ⊗ ζ_q) ∘ split)`**, `g` the permutation of `v`, `F_s` the
pins, `P_s` the pinned reading of the cell action `cellSideLU` of the host on `dᵛ`, `ζ_q` the pinned columns of the
centre and `Σ_t B'_(q t) ⊗ Q_(q t)` the passage through `dᵛ` of the reference part `F_s R_p` of the pinned copy
(`q = (p, s)`): the uncut right action at `v` is the slot twist of the realization of `cellSideLU`
(`turnedSideLU_eq_otwist`, `heq_realNat_cellSideLU_base`), the cut unit is the slot twist of the copy of the centre
(`cellWireCell_cutUnit_copy`), and the right action of a pinned state through a pinned map is pinned with the passed
slices (`RecordDatum.unitValC_stateActRO_kron`).

`RNatCell.cellBent_landR_of_pins`: **the landing of the right operator of the block `k` on a refined piece**: carried
through `d`, the right turned operator fixes the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` of a reader `Θ` in the range of `K₀ D'`
when the passage of `d` moves the twisted reference parts on the range of `A`, the moved operator has the pinned
column form, the twisted pins select one pin, the columns read through `B` as the slices, the commutations hold and
`D'` is idempotent (`land_of_movedRightCopy`). `RNatCell.cellBent_landR_RCo` states it for the carried right
operator of `copyMemberOps_of_land` at the turned scale (`cellBent_turnedSide_values_of_element`).
-/

@[expose] public section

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

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.HB Notation.wT Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.wF

set_option hygiene false in
local notation "PbL" s:max => ((Matrix.of fun z y => pairReadAll Y (cellSideLU Y) (s, z) (s, y)).submatrix
  (cellWordEquiv Y N R' X (Eb) (wF)) (cellWordEquiv Y N R' X (Eb) ((wF) ⊗ (HB)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu))

set_option hygiene false in
local notation "HH" => (zWordCode Y).codeR.H × (zWordCode Y).codeR.H

set_option hygiene false in
local notation "FB" q:max => HMul.hMul (α := Matrix (Rb).Reg (Rb).Reg ℂ) (β := Matrix (Rb).Reg (Rb).Reg ℂ)
  (γ := Matrix (Rb).Reg (Rb).Reg ℂ) (Fs q.2) (Bc q.1)

open scoped Notation.Y1 Notation.Y2_Y12

set_option hygiene false in
local notation "XR" i:max => HMul.hMul (α := Matrix (Rb).Reg (Rb).Reg ℂ) (β := Matrix (Rb).Reg (Rb).Reg ℂ)
  (γ := Matrix (Rb).Reg (Rb).Reg ℂ) (Fs i.1) (B' i.2.1 i.2.2)

set_option hygiene false in
local notation "WR" i:max => HMul.hMul (α := Matrix (Y2) (WordIdx (Rb).letterDim
    ([(Rb).dual dW] ++ (CuI).vacua.host v)) ℂ)
  (β := Matrix (WordIdx (Rb).letterDim ([(Rb).dual dW] ++ (CuI).vacua.host v)) (Y2) ℂ)
  (γ := Matrix (Y2) (Y2) ℂ) (PbL i.1)
  ((Qd i.2.1 i.2.2 ⊗ₖ Cc i.2.1.1 i.2.1.2).submatrix (appendEquiv (Rb).letterDim [(Rb).dual dW] ((CuI).vacua.host v))
    (appendEquiv (Rb).letterDim [(Rb).dual dW] []))

open scoped Notation.αv_βv_etc Notation.PhiV Notation.yE_RCo

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
