module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopySquare
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyRmul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnPinned
public import SymPlGH.Evaluation.Odd.Record.StateActPinned
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnTurned
public import SymPlGH.Evaluation.Odd.Record.OTensorOidChart
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedTwist
public import SymPlGH.Evaluation.Odd.Codes.FrobCodePointBasis
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Codes.PointCopairing

/-!
# The action of a copy of the centre through the realized left action of the host is pinned (Lemma 15.17)

Lemma 15.17 (the realization along the frame chain is pinned at the images of the old pins),
Lemma 15.17 (the copy `√d_B (γ_i ⊗ 1)(m^* η)` of the centre; the subscript follows the copy).

The realized left action of the host on `d` is pinned with the pinned readings as blocks,
`U(G) = Σ_s R(K p_s) ⊗ P_s` (`unitValC_realNat_eq_sum_pairReadAll`), the bundle columns of the centre are pinned,
`U(col h′) = Σ_s R(K p_s) ⊗ ζ_(s, h′)` (`unitValC_realMat_centreCol`), the pins are orthogonal idempotents
(`RNatCell.cellPinFactor_mul`) and the copy is `Σ_(h, h′) a_(h, h′) U(col h′) (R(γ_i(e_h)) ⊗ 1)`
(`unitValC_centreCopy_rmul`). When the image `γ_i(e_h)` of each coordinate lies at its own pin `π h`,
`R(K p_s) R(γ_i(e_h)) = [s = π h] R(γ_i(e_h))`, the action of the copy through the realized left action of the host
is `Σ_(h, h′) a_(h, h′) R(γ_i(e_h)) ⊗ P_(π h) (ζ_(π h, h′) ⊗ 1)` (`RNatCell.unitValC_centreCopy_stateAct_pins`).
With no condition on the images, the pins resolve the identity, so the action of the copy is
`Σ_((h, h′), s) a_(h, h′) (F_s R(γ_i(e_h))) ⊗ P_s (ζ_(s, h′) ⊗ 1)` (`RNatCell.unitValC_centreCopy_stateAct_pinParts`),
and under the pin scalars of the turned action of the centre the blocks are multiples of the pin blocks `Q_s`
(`RNatCell.unitValC_centreCopy_stateAct_pinBlocks`). The same holds in the points of the code (in the point basis of
the copairing `m^* η = Σ_t v_t ⊗ v_t`), and the twist of the action of the copy on `d ⊗ dᵛ` is a conjugated chart
(`RNatCell.centreCopy_hostStateAct_pieceConj`, `RNatCell.centreCopy_hostStateAct_pieceConj_points`).

When the centre has blocks, several pins read the same point, and the image of that point is not under each of its
pins. The realized pin `F_s` is the right multiplication by `K p_s`, so `F_s R(v) = R(v · K p_s)`
(`RNatCell.cellPinFactor_mul_rightMulM`); the copy read by one point at each pin is
`Σ_s c R(γ_i(v_(w_s)) · K p_s) ⊗ Q_s` (`RNatCell.unitValC_centreCopy_stateAct_pinCut`), and the twisted action of the
copy is the pin-cut chart `Σ_s (F′_s Σ_z U(z, w_s) Z_z) ⊗ Q′_sᴴ` with the twisted pins `F′_s = R′(α_g K p_s)`
(`RNatCell.centreCopy_hostStateAct_chart_pinCut`). In a product with a pinned factor the cut is absorbed
(`RecordDatum.pinned_mul_absorbs_cut`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A matrix beside a combination: `M ⊗ (Σ_h c_h N_h) = Σ_h c_h (M ⊗ N_h)`. -/
theorem kron_sum_smul_right {H α β γ δ : Type} [Fintype H] (c : H → ℂ) (M : Matrix γ δ ℂ) (N : H → Matrix α β ℂ) :
    M ⊗ₖ (∑ h, c h • N h) = ∑ h, c h • (M ⊗ₖ N h) := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Products of Kronecker sums: `(Σ_a A_a ⊗ B_a)(Σ_b C_b ⊗ D_b) = Σ_(a, b) A_a C_b ⊗ B_a D_b`. -/
theorem sum_kron_mul_sum_kron {I J α γ : Type} [Fintype I] [Fintype J] [Fintype α] [Fintype γ]
    (A : I → Matrix α α ℂ) (B : I → Matrix γ γ ℂ) (C : J → Matrix α α ℂ) (D : J → Matrix γ γ ℂ) :
    (∑ a, A a ⊗ₖ B a) * (∑ b, C b ⊗ₖ D b) = ∑ p : I × J, (A p.1 * C p.2) ⊗ₖ (B p.1 * D p.2) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

end RecordDatum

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.LObjY Notation.AlphY Notation.EActY
  Notation.CTY Notation.CBaseY Notation.HostY Notation.wT Notation.wF

set_option hygiene false in
local notation "FP" s:max => frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s))

variable {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u)

set_option hygiene false in
local notation "GRU" => RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (HostY).obj (wT)).symm rfl
  (realNat Y N R' X E hK hO (cellSideRU Y) (cellSideRU_actual Y hcup))

set_option hygiene false in
local notation "PRU" s:max => ((Matrix.of fun z y => pairReadAll Y (cellSideRU Y) (s, z) (s, y)).submatrix
  (cellWordEquiv Y N R' X E (wT)) (cellWordEquiv Y N R' X E ((HostY).obj ⊗ (wT)))).submatrix id
  (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (cellWord_tensor Y N R' X E (HostY).obj (wT)).symm.symm))

set_option hygiene false in
local notation "ZC" s:max h':max => (Matrix.of fun z (_ : WordIdx (Rn).letterDim []) =>
  K.rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X E ((AlphY).rword (HostY).obj) z) h')

set_option hygiene false in
local notation "RG" h:max => ((Rn).rightMul (fun t => (hF.image i h t).choose)).map X.L.complexEmbedding

open scoped Notation.HB Notation.cSY

set_option hygiene false in
local notation "dWn" => (RecordDatum.wireDual (R := X.fusedDatum E) : Fin (Rn).letters)

set_option hygiene false in
local notation "eWn" => (cellWordEquiv Y N R' X E (wT)).trans (cellWireLetterEquiv Y true)

/-! ### In the points of the code of the centre -/

set_option hygiene false in
local notation "RGP" t:max => ∑ h, B.U h t • (RG h)

set_option hygiene false in
local notation "ZCP" s:max t:max => ∑ h', B.U h' t • (ZC s h')

/-! ### The action of a copy split at the pins, with no condition on the images -/

set_option hygiene false in
local notation "FRG" s:max h:max => HMul.hMul (α := Matrix (Rn).Reg (Rn).Reg ℂ) (β := Matrix (Rn).Reg (Rn).Reg ℂ)
  (FP s) (RG h)

/-! ### Read by one point at each pin -/

/-! ### The pin cut: the centre factor at blocks -/

set_option hygiene false in
local notation "KPc" s:max b:max => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) b ()

end RNatCell

end SymPlGH.Evaluation.Odd.Record
