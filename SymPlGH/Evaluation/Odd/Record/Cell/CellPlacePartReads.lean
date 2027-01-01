module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceUnitReadsOf
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The place readings of the blocks at the cell from their readings on the parts of the pieces (Lemma 15.17)

Lemma 15.17 (the reading `∑_l R(c₀ h_l) ⊗ N_l` of a piece by its parts; the diagonal read
at the common reference: `κ(j_i ⊗ x) = x p_i`; on an opened copy the matrix on the centre
points is a scalar magic matrix, hence a permutation, the bijection of the blocks onto the points).

At a live slot piece `a` and an atom `c₀`, a block `k` of the vacuum of the slot whose action reads on the piece as
`E ⊗ 1`, with `E` acting on every reference part `R(c₀ h_l)` of the piece as `R(γ_k)` and `c₀ γ_k = [τ k = pos a] c₀`,
reads on the piece as the identity at the place of the piece and as zero elsewhere
(`RecordDatum.kron_one_mul_eq_indicator_of_parts`). `CellBentData.PartReads` collects these readings with a bijection
`τ` of the blocks onto the points on both sides, and gives `CellBentData.UnitReads`
(`CellBentData.unitReads_of_partReads`); at the cell's own codes `RNatBentPartReads` gives `RNatBentUnitReads`
(`rnatBentUnitReads_of_partReads`). On side `true` and side `false` of the left action, the reading `E ⊗ 1` is the
reading of the cut unit on the range of the piece (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTL_true_of_range`).
-/

@[expose] public section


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

set_option hygiene false in
local notation "MCPk" => (show Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCTk" T:max k:max => (show Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))

set_option maxHeartbeats 6400000 in
/-- **The readings of the blocks of a vacuum on the parts of a piece** (Lemma 15.17): a bijection `τ` of the
blocks of the vacuum `v` onto the points under which every block `k` acts on the piece `a` cut by `c₀` as `E ⊗ 1`,
the piece is `∑_l R(c₀ h_l) ⊗ N_l` by its parts, `E` acts on every part as the right multiplication by `γ` and
`c₀ γ = [τ k = pos a] c₀`. -/
def CellBentData.PieceIndicatorReads (I : CellBentData Y Np R' X E) (c₀ : (Rb).Reg → X.L.K)
    (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (κ : Type) [DecidableEq κ] (pos : Fin (Ib).datum.slotMatePieces → κ) : Prop :=
  ∃ τ : I.cw.vacua.ι v ≃ κ, ∀ k, ∃ (Em : Matrix (Rb).Reg (Rb).Reg ℂ) (γ : (Rb).Reg → X.L.K) (χ : Type)
    (_ : Fintype χ) (h : χ → (Rb).Reg → X.L.K) (Nl : χ → Matrix (YPa a) (YPa a) ℂ),
    MCT T k = (Em ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) * MCP ∧
    MCP = ∑ l, ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding ⊗ₖ Nl l ∧
    (∀ l, Em * ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding =
      ((Rb).rightMul γ).map X.L.complexEmbedding * ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding) ∧
    (Rb).prod c₀ γ = if τ k = pos a then c₀ else 0

set_option maxHeartbeats 6400000 in
/-- **The place readings of the blocks on a piece from their readings on its parts** (Lemma 15.17). -/
theorem CellBentData.pieceUnitReads_of_indicatorReads (I : CellBentData Y Np R' X E) (c₀ : (Rb).Reg → X.L.K)
    (hc : (Rb).IsCentral c₀) (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (κ : Type) [DecidableEq κ] (pos : Fin (Ib).datum.slotMatePieces → κ)
    (h : I.PieceIndicatorReads c₀ a v T κ pos) :
    ∃ τ : I.cw.vacua.ι v ≃ κ, ∀ k,
      MCT T k = (if τ k = pos a then (1 : ℂ) else 0) • MCP := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ, fun k => ?_⟩
  obtain ⟨Em, γ, χ, _, hp, Nl, hT, hY, hE, hγ⟩ := hτ k
  kernel_exact RecordDatum.kron_one_mul_eq_indicator_of_parts (lawsb) c₀ hp Nl _ _ hY Em hT γ hE (τ k) (pos a) hc hγ

end RNatCell

end HostData


open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC


end SymPlGH.Evaluation.Odd.Record
