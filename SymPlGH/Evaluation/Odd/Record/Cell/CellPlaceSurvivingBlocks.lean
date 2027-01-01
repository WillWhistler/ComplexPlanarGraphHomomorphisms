module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePartReads
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceSupportsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The place readings of the blocks at the cell from one surviving block per atom (Lemma 15.17)

Lemma 15.17 (the reading `∑_l R(c₀ h_l) ⊗ N_l` of a piece by its parts; for the lifted
cut, on an opened copy the matrix on the centre points is a scalar magic matrix, hence a permutation, and the
right trace has a unique surviving index).

At an atom `c₀` and a live slot piece `a`, if every block `k` of the vacuum acts on the piece as `E_k ⊗ 1`, `E_k`
acting on every part `R(c₀ h_l)` as the right multiplication by `γ_k`, and exactly one block `k₁` survives at the
atom (`c₀ γ_(k₁) = c₀`, `c₀ γ_k = 0` for `k ≠ k₁`), then the readings of the blocks are the readings of the place
readings with the blocks themselves as points: the transposition of `k₁` and the place of the piece is a bijection
`τ` with `c₀ γ_k = [τ k = pos a] c₀`, and any place of the pieces will do
(`RNatCell.CellBentData.pieceIndicatorReads_of_survivingBlock`). With the points taken as the labels of the
copies of the centre, the counts of the blocks and of the points agree at every vacuum, and the atoms of the scalar
letter algebra are central (`RNatCell.CellBentData.atom_central`), so the readings on the parts of the pieces follow
(`RNatCell.CellBentData.partReads_of_survivingBlocks`); at the cell's own codes `RNatBentSurvivingBlocks` gives
`RNatBentPartReads` (`rnatBentPartReads_of_survivingBlocks`).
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

/-- The blocks of a vacuum of the host of the cell form a finite type. -/
instance CellBentData.fintypeVacuaι (I : CellBentData Y Np R' X E) (v : I.cw.vacua.V) : Fintype (I.cw.vacua.ι v) := I.hι

set_option maxHeartbeats 1600000 in
/-- **One surviving block on a piece at an atom** (Lemma 15.17): the piece `a` cut by `c₀` is
`∑_l R(c₀ h_l) ⊗ N_l` by its parts, every block `k` of the vacuum `v` acts on it as `E_k ⊗ 1` with `E_k` acting on
every part as the right multiplication by `γ_k`, and `c₀ γ_(k₁) = c₀` at one block `k₁`, `c₀ γ_k = 0` at the
others. -/
def CellBentData.PieceSurvivingBlock (I : CellBentData Y Np R' X E) (c₀ : (Rb).Reg → X.L.K)
    (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  ∃ (k₁ : I.cw.vacua.ι v) (χ : Type) (_ : Fintype χ) (h : χ → (Rb).Reg → X.L.K)
    (Nl : χ → Matrix (YPa a) (YPa a) ℂ) (Em : I.cw.vacua.ι v → Matrix (Rb).Reg (Rb).Reg ℂ)
    (γ : I.cw.vacua.ι v → (Rb).Reg → X.L.K),
    MCP = ∑ l, ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding ⊗ₖ Nl l ∧
    (∀ k, MCT T k =
      (Em k ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) * MCP) ∧
    (∀ k l, Em k * ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding =
      ((Rb).rightMul (γ k)).map X.L.complexEmbedding *
        ((Rb).rightMul ((Rb).prod c₀ (h l))).map X.L.complexEmbedding) ∧
    (Rb).prod c₀ (γ k₁) = c₀ ∧ ∀ k, k ≠ k₁ → (Rb).prod c₀ (γ k) = 0

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The readings of the blocks on the parts of a piece from one surviving block** (Lemma 15.17): with the labels of
the copies of the centre as points, the transposition of the surviving block and the place of the piece reads every
block `k` as `c₀ γ_k = [τ k = pos a] c₀`. -/
theorem CellBentData.pieceIndicatorReads_of_survivingBlock (I : CellBentData Y Np R' X E) (c₀ : (Rb).Reg → X.L.K)
    (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V)
    (T : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (pos : Fin (Ib).datum.slotMatePieces → I.ι) (h : I.PieceSurvivingBlock c₀ a v T) :
    I.PieceIndicatorReads c₀ a v T I.ι pos := by
  obtain ⟨k₁, χ, hχ, hp, Nl, Em, γ, hY, hT, hE, h1, h0⟩ := h
  refine ⟨(Equiv.swap (k₁ : I.ι) (pos a) : I.ι ≃ I.ι), fun k => ⟨Em k, γ k, χ, hχ, hp, Nl, hT k, hY, hE k, ?_⟩⟩
  split_ifs with hs
  · have hk : (k : I.cw.vacua.ι v) = k₁ := (Equiv.swap_apply_eq_iff.mp hs).trans (Equiv.swap_apply_right _ _)
    rw [hk]
    exact h1
  · have hk : (k : I.cw.vacua.ι v) ≠ k₁ := fun hk => hs (by rw [hk]; exact Equiv.swap_apply_left _ _)
    exact h0 k hk

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC

end SymPlGH.Evaluation.Odd.Record
