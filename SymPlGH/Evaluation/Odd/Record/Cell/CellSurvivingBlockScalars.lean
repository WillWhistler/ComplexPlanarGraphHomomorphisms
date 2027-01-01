module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSurvivingBlockRightMul
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyRightMulMoves
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# One surviving block per atom from scalar readings of the blocks (Lemma 15.17)

Lemma 15.17.

At an atom `c₀` of the joint algebra the block `k` of the vacuum acts on a live slot piece cut by `c₀` as a scalar
`s_k = ξ t_k` (`t_k` the scalar of the block's reading on the component of `c₀`, the checking rule).
When the `s_k` are idempotent,
pairwise orthogonal and sum to `1`, exactly one block survives
(`RNatCell.CellBentData.pieceSurvivingBlock_of_scalars`, through `RecordDatum.unique_of_scalar_partition` at the
elements `s_k • 1`); at every atom of a family and every live piece for both turned actions this is
`RNatCell.CellBentData.survivingBlocks_of_blockScalars`.
-/


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker
namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **One block of a scalar partition of `1` survives at a nonzero element** (Lemma 15.17, the
checking rule): for scalars `σ_k`,
idempotent, pairwise orthogonal and summing to `1`, the elements `σ_k • 1` leave exactly one `k₁` with
`c (σ_(k₁) • 1) = c`, and `c (σ_k • 1) = 0` at the others. -/
theorem unique_of_scalar_units (laws : R.Laws) {c : R.Reg → L.K} (hc0 : c ≠ 0) {κ : Type} [Fintype κ]
    (σ : κ → L.K) (hidem : ∀ k, σ k * σ k = σ k) (horth : ∀ k k', k ≠ k' → σ k * σ k' = 0)
    (hsum : ∑ k, σ k = 1) :
    ∃ k₁, R.prod c (σ k₁ • R.unit) = c ∧ ∀ k, k ≠ k₁ → R.prod c (σ k • R.unit) = 0 := by
  have hcp : ∀ (x : R.Reg → L.K) (s : L.K), R.prod x (s • R.unit) = s • x := fun x s => by
    rw [R.prod_smul_right, R.prod_unit_right' laws]
  have hpp : ∀ s s' : L.K, R.prod c (R.prod (s • R.unit) (s' • R.unit)) = (s * s') • c :=
    fun s s' => by rw [hcp, smul_smul, hcp, mul_comm]
  exact unique_of_scalar_partition laws hc0 (fun k => σ k • R.unit)
    (fun k => by rw [hpp, hidem, hcp]) (fun k k' hk => by rw [hpp, horth k k' hk, zero_smul])
    (by simp only [hcp]; rw [← Finset.sum_smul, hsum, one_smul]) (fun k => ⟨σ k, hcp c (σ k)⟩)

/-- **A scalar acting on a part is the right multiplication by the scalar multiple of the unit.** -/
theorem smul_one_mul_rightMul_map (laws : R.Laws) (x : R.Reg → L.K) (s : L.K) :
    (L.complexEmbedding s • (1 : Matrix R.Reg R.Reg ℂ)) * (R.rightMul x).map L.complexEmbedding =
      (R.rightMul (s • R.unit)).map L.complexEmbedding * (R.rightMul x).map L.complexEmbedding := by
  rw [Matrix.smul_mul, Matrix.one_mul, ← rightMul_smul_map, ← Matrix.map_mul, rightMul_mul_rightMul laws,
    R.prod_smul_right, R.prod_unit_right' laws]

/-- **A scalar multiple of the identity, extended by the identity, acts as the scalar.** -/
theorem smul_one_kron_one_mul {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (r : ℂ)
    (M : Matrix (A × B) (A × B) ℂ) :
    ((r • (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix B B ℂ)) * M = r • M := by
  rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul]

end RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The blocks of a vacuum act on a piece cut by `c₀` as scalars forming a partition of `1`**
(Lemma 15.17, the checking rule):
scalars `σ_k` of the field, idempotent, pairwise orthogonal and summing to `1`, with block `k` acting on the piece as
`σ_k`. -/
def CellBentData.PieceBlockScalars (I : CellBentData Y Np R' X E) (c₀ : (Rb).Reg → X.L.K)
    (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  ∃ σ : I.cw.vacua.ι v → X.L.K, (∀ k, σ k * σ k = σ k) ∧ (∀ k k', k ≠ k' → σ k * σ k' = 0) ∧ ∑ k, σ k = 1 ∧
    ∀ k, MCT T k =
      X.L.complexEmbedding (σ k) • MCP

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **One surviving block on a live slot piece from scalar readings of the blocks** (Lemma 15.17): at a
nonzero central `c₀`, blocks acting on the piece as scalars `σ_k` forming a partition of `1` leave exactly one
surviving block, with `γ_k = σ_k • 1`. -/
theorem CellBentData.pieceSurvivingBlock_of_scalars (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
    (hpos : ∀ b, 0 < (Ib).datum.readerCount b) (c₀ : (Rb).Reg → X.L.K) (hc0 : c₀ ≠ 0) (hcC : (Rb).IsCentral c₀)
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (hB : I.PieceBlockScalars c₀ ((Ib).datum.smPieceAt b (some j)) v T) :
    I.PieceSurvivingBlock c₀ ((Ib).datum.smPieceAt b (some j)) v T := by
  classical
  obtain ⟨σ, hidem, horth, hsum, hT⟩ := hB
  obtain ⟨χ, _, h, Nl, hY⟩ := I.piece_parts hI hpos c₀ hcC b j
  obtain ⟨k₁, h1, h0⟩ := RecordDatum.unique_of_scalar_units (lawsb) hc0 σ hidem horth hsum
  exact kex% k₁ χ inferInstance h Nl
    (fun k => X.L.complexEmbedding (σ k) • (1 : Matrix (Rb).Reg (Rb).Reg ℂ))
    (fun k => (show (Ib).L.K from σ k) • (Rb).unit) hY
    (fun k => (hT k).trans (RecordDatum.smul_one_kron_one_mul _ _).symm)
    (fun k l => RecordDatum.smul_one_mul_rightMul_map (lawsb) ((Rb).prod c₀ (h l)) (σ k)) h1 h0

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The blocks act as scalars forming a partition of `1` at every atom** (Lemma 15.17, the
checking rule): at every member `c₀` of
the family `At` and every live slot piece, for the left and the right turned actions. -/
def CellBentData.BlockScalars (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    I.PieceBlockScalars c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TL ∧
    I.PieceBlockScalars c₀ ((Ib).datum.smPieceAt b (some j)) (vsel c₀ ((Ib).datum.smPieceAt b (some j))) TR

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
