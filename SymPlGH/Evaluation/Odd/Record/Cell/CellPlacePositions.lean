module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotSelectorsAt
public import SymPlGH.Evaluation.Odd.Record.CodeImageScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPositionSelectors
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPiecePositionsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The per-piece position law at the host of the cell in the place form (Lemma 15.17 and Theorem 15.20)

Lemma 15.17 (the positions of `Z` at the two ends of a letter, kept by the crossings and the
passages; the lifted cut: a permutation of the centre points on an opened copy; the diagonal read
at the common reference: `κ(j_i ⊗ x) = x p_i`), Theorem 15.20.

The turned actions of the blocks of a vacuum of the host of the cell on the fused pair words
(`RNatCell.CellBentData.turnedTL`, `turnedTR`). The place laws (`RNatCell.CellBentData.PlaceLaws`): position vectors
at the points `κ` of the centre, orthogonal idempotents summing to the unit and crossing every code and the
carrier of the pair as a unit, self-adjoint lifts of their images at the slot of each piece, bijections of the blocks
onto the points, and the block actions reading on the live slot pieces as the right multiplications by the lifts at
the places of the blocks. They give the selector laws (`CellBentData.slotSelectorLawsAt_of_placeLaws`); with the mates
the per-piece position law (`CellBentData.piecePosLaws_of_placeInputs`), and at the cell's own codes
`RNatBentPiecePosLaws` (`rnatBentPiecePosLaws_of_placeInputs`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option maxHeartbeats 780000 in
/-- **The left turned action of a block of a vacuum of the host of the cell on a fused pair word** (Lemma 15.17): the
cut unit of the block, then the left turned fused action after the cut of the block. -/
def CellBentData.turnedTL (I : CellBentData Y Np R' X E) :
    ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)) :=
  fun v b k => (λ_ _).inv ≫ ((I.cw.vacua.rU v ≫ I.cw.vacua.rQ v k) ▷ _) ≫
    RecordDatum.wordRd (lawsb) (I.cw.vacua.turnedFusedLact I.bp I.ξ v k I.hH b)

set_option maxHeartbeats 1040000 in
/-- **The right turned action of a block of a vacuum of the host of the cell on a fused pair word.** -/
def CellBentData.turnedTR (I : CellBentData Y Np R' X E) :
    ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)) :=
  fun v b k => (ρ_ _).inv ≫ (_ ◁ (I.cw.vacua.rU v ≫ I.cw.vacua.rQ v k)) ≫
    RecordDatum.wordRd (lawsb) (I.cw.vacua.turnedFusedRact I.bp I.ξ v k I.hH b)

set_option maxHeartbeats 1770000 in
open Classical in
/-- **The laws of the place selectors at the host of the cell** (decision of the place form; Lemma 15.17): at every
piece a sort `sJ a` and a slot `i a`, position vectors `PL a c`, `PR a c` of the code of the sort indexed by the points
`κ` of the centre, orthogonal idempotents summing to its unit, crossing every code and the carrier of the pair of the
left shore as a unit, self-adjoint lifts `aL a c`, `aR a c` of their images at the slot, bijections `σL`, `σR` of the
blocks of the chosen vacuum onto the points, and the block actions `TL`, `TR` acting on the live slot pieces as the
right multiplications by the lifts at the places of the blocks. -/
def CellBentData.PlaceLaws (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ) : Prop :=
  (∀ s, (N.family.code s).P = 1) ∧
  (∀ a c c', (N.family.code (sJ a)).m *ᵥ (fun p => PL a c p.1 * PL a c' p.2) = if c = c' then PL a c else 0) ∧
  (∀ a, ∑ c, PL a c = fun h => (N.family.code (sJ a)).η h ()) ∧
  (∀ a c t, X.L.complexEmbedding (aL a c t) = codeImage R' (sJ a) (i a) (PL a c) t) ∧
  (∀ a c, (Rb).star (aL a c) = aL a c) ∧
  (∀ a c, FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC N.family) (N.family.lineCarrier (sJ a))
    (vecCol (PL a c))) ∧
  (∀ a c, MatrixPassNatural (unitCarrierPassage (H := _)) ((frobPairCarrier period N.V' N.W' 0).pass (sJ a))
    (vecCol (PL a c))) ∧
  (∀ a c c', (N.family.code (sJ a)).m *ᵥ (fun p => PR a c p.1 * PR a c' p.2) = if c = c' then PR a c else 0) ∧
  (∀ a, ∑ c, PR a c = fun h => (N.family.code (sJ a)).η h ()) ∧
  (∀ a c t, X.L.complexEmbedding (aR a c t) = codeImage R' (sJ a) (i a) (PR a c) t) ∧
  (∀ a c, (Rb).star (aR a c) = aR a c) ∧
  (∀ a c, FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC N.family) (N.family.lineCarrier (sJ a))
    (vecCol (PR a c))) ∧
  (∀ a c, MatrixPassNatural (unitCarrierPassage (H := _)) ((frobPairCarrier period N.V' N.W' 0).pass (sJ a))
    (vecCol (PR a c))) ∧
  (∀ c₀ a, Function.Bijective (σL c₀ a)) ∧ (∀ c₀ a, Function.Bijective (σR c₀ a)) ∧
  (∀ c₀, AtI c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      RecordDatum.wordMatChart (lawsb) (PckU ≫ TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (((Rb).rightMul (aL a (σL c₀ a k))).map X.L.complexEmbedding ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) *
          RecordDatum.wordMatChart (lawsb) PckU) ∧
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      RecordDatum.wordMatChart (lawsb) (PckU ≫ TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (((Rb).rightMul (aR a (σR c₀ a k))).map X.L.complexEmbedding ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) *
          RecordDatum.wordMatChart (lawsb) PckU))

set_option maxHeartbeats 2510000 in
include Np in
/-- **The selector laws at the slot pieces of the host of the cell from the place laws** (Lemma 15.17):
the selectors of the blocks are the lifted position images at their places. -/
theorem CellBentData.slotSelectorLawsAt_of_placeLaws (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
    (hpos : ∀ b, 0 < (Ib).datum.readerCount b)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ)
    (h : I.PlaceLaws vsel TL TR sJ i PL PR aL aR σL σR) : I.SlotSelectorLawsAt vsel TL TR := by
  classical
  let _ : ∀ v, Fintype (I.cw.vacua.ι v) := fun _ => I.hι
  let _ : Fintype I.ι := I.hι
  obtain ⟨hP, hoL, hηL, haL, hsL, hEL, hVL, hoR, hηR, haR, hsR, hER, hVR, hσL, hσR, hQ1⟩ := h
  intro c₀ hc b j ha a
  have hQ1' := kapp% hQ1 c₀ hc b j ha
  have lawsL := X.bendWire_placeSelector_laws E (i a) (PL a) (hoL a) (hηL a) (aL a) (haL a) (hsL a) (σL c₀ a)
    (hσL c₀ a) c₀
  have lawsR := X.bendWire_placeSelector_laws E (i a) (PR a) (hoR a) (hηR a) (aR a) (haR a) (hsR a) (σR c₀ a)
    (hσR c₀ a) c₀
  have hrd := (I.exists_pieceRho hI hpos a).choose_spec _ ((Ib).datum.slotMateEquiv_symm_pieceAt b j)
  have hPr := RecordDatum.wordMatChart_piece_reindex (lawsb) (I.fl.obimod_pieceφ (d := dW) (base := baseW) hflW a)
    (((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).letterCentral hc.isAtom.1).1
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a) (I.unitValC_pieceφ a) _ _ hrd
    (Equiv.refl _) _ (fun l => I.pieceU a * I.pieceRho hI hpos a l * (I.pieceU a)ᴴ) (fun _ => rfl) fun _ => rfl
  have hmL := fun (k : I.cw.vacua.ι (vsel c₀ a)) => I.mem_of_codeImage hP (i a) (PL a (σL c₀ a k))
    (hEL a (σL c₀ a k)) (hVL a (σL c₀ a k)) (haL a (σL c₀ a k))
  have hmR := fun (k : I.cw.vacua.ι (vsel c₀ a)) => I.mem_of_codeImage hP (i a) (PR a (σR c₀ a k))
    (hER a (σR c₀ a k)) (hVR a (σR c₀ a k)) (haR a (σR c₀ a k))
  refine ⟨(Eb).legΛ ((Ib).datum.slotPieceOf a).1, inferInstance, ?z, ?N, fun k => aL a (σL c₀ a k),
    fun k => aR a (σR c₀ a k), ?p₁, ?p₂, ?p₃, ?p₄, ?p₅, ?p₆, ?p₇, ?p₈, ?p₉, ?p₁₀, ?p₁₁⟩
  case z =>
    kernel_exact imgLift X E hI ((Ib).datum.slotPieceOf a).1
      ⟨((Ib).datum.slotPieceOf a).2.val, RecordDatum.slotPiece_lt _ (hpos _)⟩
  case N => kernel_exact fun l => I.pieceU a * I.pieceRho hI hpos a l * (I.pieceU a)ᴴ
  case p₁ => kernel_exact hPr
  case p₂ => kernel_exact hQ1'.1
  case p₃ => kernel_exact hQ1'.2
  case p₄ => kernel_exact hmL
  case p₅ => kernel_exact lawsL.1
  case p₆ => kernel_exact lawsL.2.1
  case p₇ => kernel_exact lawsL.2.2
  case p₈ => kernel_exact hmR
  case p₉ => kernel_exact lawsR.1
  case p₁₀ => kernel_exact lawsR.2.1
  case p₁₁ => kernel_exact lawsR.2.2

/-- **The inputs of the per-piece position law at the host of the cell in the place form**: the images in the field,
readers at every letter, self-adjoint readers, the place laws for the turned actions of the blocks and the mates of
the pieces of the reader slots for the turned actions. -/
def CellBentData.PlaceInputs (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V) : Prop :=
  ImgInField X E ∧ (∀ b, 0 < (Ib).datum.readerCount b) ∧
  (∀ a, RecordDatum.oadj (X.bendWireDatum_laws (Eb) false)
    (RecordDatum.wireSmReader (Wb) (Ib).laws a) = RecordDatum.wireSmReader (Wb) (Ib).laws a) ∧
  (∃ (κ : Type) (_ : Fintype κ) (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ)
    (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))) (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ),
    I.PlaceLaws vsel I.turnedTL I.turnedTR sJ i PL PR aL aR σL σR) ∧
  I.PieceMateFactsAt vsel I.turnedTL I.turnedTR

/-- **The per-piece position law at the host of the cell from the place inputs** (Lemma 15.17 and Theorem 15.20):
for the turned actions of the blocks. -/
theorem CellBentData.piecePosLaws_of_placeInputs (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (h : I.PlaceInputs vsel) : I.PiecePosLaws vsel := by
  obtain ⟨κ, _, sJ, i, PL, PR, aL, aR, σL, σR, hL⟩ := h.2.2.2.1
  kernel_exact I.piecePosLawsAt_of_slotSelectors vsel I.turnedTL I.turnedTR h.2.1 h.2.2.1
    (I.slotSelectorLawsAt_of_placeLaws h.1 h.2.1 vsel I.turnedTL I.turnedTR sJ i PL PR aL aR σL σR hL) h.2.2.2.2

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC


open Lean Elab Tactic Meta in
/-- `kernel_place h`: close a goal `I.PiecePosLaws v` by `RNatCell.CellBentData.piecePosLaws_of_placeInputs I v h`,
with `I` and `v` read off from the goal; the agreement of the type of `h` with the place inputs of `I` at `v` is
checked by the kernel. -/
local elab "kernel_place " h:term:max : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let args := tgt.getAppArgs
    let I := args[args.size - 2]!
    let v := args[args.size - 1]!
    let f ← mkAppM ``RNatCell.CellBentData.piecePosLaws_of_placeInputs #[I, v]
    let a ← instantiateMVars (← Term.elabTermAndSynthesize h none)
    if a.hasExprMVar then throwError "kernel_place: the term has unassigned metavariables"
    g.assign (mkApp f a)
    replaceMainGoal []

end SymPlGH.Evaluation.Odd.Record
