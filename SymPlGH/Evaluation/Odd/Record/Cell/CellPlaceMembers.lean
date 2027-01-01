module

public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceUnitReadsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceMates
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelectorBelow
public import SymPlGH.Evaluation.Odd.Record.Member.MemberMates
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The place chain at the members of a family of cuts (Lemma 15.17 and Theorem 15.20)

Lemma 15.17 (each selected piece has its own block, and the transported index is used at the far end; the blocks are
looked up per member at the root corner; the
transport `h Y = Y k`), Theorem 15.20 (the genuine dual piece of a slot is the mate of its piece).

The place readings of the blocks, the place laws, the selectors and the per-piece position law are stated at the
members of a family `At` of cuts in place of the reading atoms. A member is central and self-adjoint, lies below an
atom of the scalars passing the embedded letters, and need not pass the letters itself:
* `CellBentData.UnitReadsAt` → `PlaceReadsAt` (`placeReadsAt_of_unitReadsAt`) → `PlacePositionLawsAt`
  (`placePositionLawsAt_of_readsAt`) → `PlaceLawsAt` (`placeLawsAt_of_positionLawsAt`) → the selector laws at the
  members (`CellBentData.MemberSelectorLaws`, `memberSelectorLaws_of_placeLawsAt`): the selectors sum to the unit under
  an atom below the member, so one block survives at the member (`RecordDatum.comp_eq_ite_of_selectors_below`);
* the genuine dual piece at a member `e` is read through the mate of its slot piece at the member `e'` carried to `e`
  through the reader of the slot piece (`CellBentData.PieceMateFactsMem`, `pieceMateFactsMem_turned`), and obeys the
  position law there (`RecordDatum.RecordVacua.FusedLetters.posLawWith_mate_of_transport`);
* the per-piece position law at the members (`CellBentData.PiecePosLawsMem`) from the place inputs at the members
  (`CellBentData.PlaceInputsAt`, `piecePosLawsMem_of_placeInputsAt`).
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

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.baseW Notation.rdW Notation.PckU

set_option hygiene false in
local notation "SA" => ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb))

open scoped Notation.YP Notation.PWa Notation.PWb

set_option maxHeartbeats 6400000 in
include Np in
/-- **The selector laws at the pieces of the reader slots at the members of a family of cuts** (Lemma 15.17): at every
member `c₀` of `At` and live piece of a reader slot, a reading of the piece by parts cut by `c₀`, selectors through
which the block actions act on the piece, scalars of the algebra, self-adjoint, idempotent and summing to the unit under
an atom `c` of the algebra below the member (`c₀ c = c₀`). -/
def MemberSelectorLaws (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (c₀ : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces), Cw.vacua.ι (vsel c₀ a) →
      ((PWa a) ⟶ (PWa a))) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    ∃ (Λ : Type) (_ : Fintype Λ) (z : Λ → (Rb).Reg → (Ib).L.K) (N : Λ → Matrix (YP) (YP) ℂ)
      (gL gR : Cw.vacua.ι (vsel c₀ a) → (Rb).Reg → (Ib).L.K) (c : (Rb).Reg → (Ib).L.K),
    (SA).IsAtom c ∧ (Rb).prod c₀ c = c₀ ∧
    (wordMatChart (lawsb) PckU =
      ∑ l, ((Rb).rightMul ((Rb).prod c₀ (z l))).map (Ib).L.complexEmbedding ⊗ₖ N l) ∧
    (∀ k, wordMatChart (lawsb) (PckU ≫ TL c₀ a k) =
      (((Rb).rightMul (gL k)).map (Ib).L.complexEmbedding ⊗ₖ (1 : Matrix (YP) (YP) ℂ)) *
        wordMatChart (lawsb) PckU) ∧
    (∀ k, wordMatChart (lawsb) (PckU ≫ TR c₀ a k) =
      (((Rb).rightMul (gR k)).map (Ib).L.complexEmbedding ⊗ₖ (1 : Matrix (YP) (YP) ℂ)) *
        wordMatChart (lawsb) PckU) ∧
    (∀ k, (SA).mem (gL k)) ∧ (∀ k, (Rb).star (gL k) = gL k) ∧ (∀ k, (Rb).prod (gL k) (gL k) = gL k) ∧
    (Rb).prod c (∑ k, gL k) = c ∧
    (∀ k, (SA).mem (gR k)) ∧ (∀ k, (Rb).star (gR k) = gR k) ∧ (∀ k, (Rb).prod (gR k) (gR k) = gR k) ∧
    (Rb).prod c (∑ k, gR k) = c

set_option maxHeartbeats 1000000 in
open Classical in
include Np in
/-- **One block fixes each live slot piece at a member and the others kill it, on each side, from the selector
laws at the members** (Lemma 15.17). -/
theorem slotPosLaws_of_memberSelectors (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (c₀ : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces), Cw.vacua.ι (vsel c₀ a) →
      ((PWa a) ⟶ (PWa a)))
    (hS : MemberSelectorLaws R' X E Cw hC Fl hfl At vsel TL TR) :
    ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
      ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
      let a := (Ib).datum.smPieceAt b (some j)
      (∃ pvL, ∀ k, PckU ≫ TL c₀ a k = if k = pvL then PckU else 0) ∧
        ∃ pvR, ∀ k, PckU ≫ TR c₀ a k = if k = pvR then PckU else 0 := by
  intro c₀ hc b j ha a
  obtain ⟨Λ, _, z, N, gL, gR, c, hcA, hce, hP, hBL, hBR, hmL, hsL, hiL, h1L, hmR, hsR, hiR, h1R⟩ := hS c₀ hc b j ha
  exact ⟨RecordDatum.comp_eq_ite_of_selectors_below (lawsb) hcA hce (wordMatChart (lawsb))
      (wordMatChart_injective (lawsb)) (wordMatChart_zero (lawsb)) z N hP (TL c₀ a) gL hBL hmL hsL hiL h1L,
    RecordDatum.comp_eq_ite_of_selectors_below (lawsb) hcA hce (wordMatChart (lawsb))
      (wordMatChart_injective (lawsb)) (wordMatChart_zero (lawsb)) z N hP (TR c₀ a) gR hBR hmR hsR hiR h1R⟩

set_option maxHeartbeats 6400000 in
include Np in
/-- **The per-piece position law at the members of a family of cuts for given block actions** (Lemma 15.17): at every
member and live piece, one block of the chosen vacuum fixes the selected piece through the left action `TL` and the
others kill it, and likewise through the right action `TR`. -/
def PiecePosLawsMem (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b))) : Prop :=
  ∀ c₀, At c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
    RecordDatum.RecordVacua.FusedLetters.PosLawWith (laws := (Ib).laws) (hW := hWb) Fl dW hfl c₀ (vsel c₀ a)
      (TL (vsel c₀ a)) (TR (vsel c₀ a)) a

set_option maxHeartbeats 6400000 in
include Np in
/-- **The mates of the pieces of the reader slots at the members of a family of cuts for given block actions**
(Lemma 15.17 and Theorem 15.20): at every member `c₀` and live genuine dual piece, a member `c₁` of the family carried
to `c₀` by the mate of the reader of the slot piece, whose chosen vacuum for the slot piece is that of the genuine dual
piece at `c₀`, the pair words of the two pieces paired exactly by the carried cup and cap, and the adjoint mates of the
actions of every block on the slot piece the actions of the same block on the genuine dual piece, the two sides
exchanged. -/
def PieceMateFactsMem (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b))) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
    ∃ c₁, At c₁ ∧
    ocut (Rb) c₀ (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) =
      rcut (lawsb) c₁ (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) ∧
    vsel c₀ ((Ib).datum.smMateAt b j) = vsel c₁ ((Ib).datum.smPieceAt b (some j)) ∧
    ∃ Pr : ExactPairing (PWa ((Ib).datum.smPieceAt b (some j))) (PWa ((Ib).datum.smMateAt b j)),
      (Pr.coevaluation' = wordRd (lawsb) (ocast (Rb) rfl
            (congrArg (fun x => [baseW ((Ib).datum.smPieceAt b (some j)), x]) (adjoinWire_dual_smBase_pieceAt b j))
            (ocup (lawsb) (baseW ((Ib).datum.smPieceAt b (some j))))) ≫
          (wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))) ⊗ₘ
            wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j)))) ∧
      (Pr.evaluation' = (wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j))) ⊗ₘ
            wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))))) ≫
          wordRd (lawsb) (ocast (Rb)
            (congrArg (fun x => [x, baseW ((Ib).datum.smPieceAt b (some j))]) (adjoinWire_dual_smBase_pieceAt b j)) rfl
            (ocap (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))))) ∧
      (∀ i : Cw.vacua.ι (vsel c₁ ((Ib).datum.smPieceAt b (some j))),
          TL _ (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
          letI : HasRightDual (PWa ((Ib).datum.smPieceAt b (some j))) := ⟨PWa ((Ib).datum.smMateAt b j)⟩
          (wordDagger (lawsb)).adjoint
            ((TR _ (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ)) ∧
      (∀ i : Cw.vacua.ι (vsel c₁ ((Ib).datum.smPieceAt b (some j))),
          TR _ (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
          letI : HasRightDual (PWa ((Ib).datum.smPieceAt b (some j))) := ⟨PWa ((Ib).datum.smMateAt b j)⟩
          (wordDagger (lawsb)).adjoint
            ((TL _ (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ))

set_option maxHeartbeats 6400000 in
include Np in
/-- **The per-piece position law at the members for given block actions from the selector laws at the slot pieces
and the mates** (Lemma 15.17 and Theorem 15.20): with central self-adjoint members, readers at every
letter and self-adjoint readers. -/
theorem piecePosLawsMem_of_slotSelectors (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b)))
    (hAt : ∀ c, At c → (Rb).IsCentral c ∧ (Rb).star c = c)
    (hpos : ∀ c, 0 < (Ib).datum.readerCount c)
    (hsa : ∀ a, oadj (lawsb) (rdW a) = rdW a)
    (hS : MemberSelectorLaws R' X E Cw hC Fl hfl At vsel
      (fun c₀ a k => TL (vsel c₀ a) (Fl.side dW (base := baseW) a) k)
      (fun c₀ a k => TR (vsel c₀ a) (Fl.side dW (base := baseW) a) k))
    (hM : PieceMateFactsMem R' X E Cw hC Fl hfl At vsel TL TR) :
    PiecePosLawsMem R' X E Cw hC Fl hfl At vsel TL TR := by
  intro c₀ hc a ha
  rcases (Ib).datum.smPiece_cases hpos a with ⟨b, j, rfl⟩ | ⟨b, j, rfl⟩
  · exact slotPosLaws_of_memberSelectors Np R' X E Cw hC Fl hfl At vsel _ _ hS c₀ hc b j ha
  · obtain ⟨c₁, hc₁, htr, hv, Pr, hη, hε, hmL, hmR⟩ := hM c₀ hc b j ha
    have hsl : ocut (Rb) c₁ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 := fun h0 =>
      ha (RecordDatum.ocut_wireSmReader_mateAt_eq_zero_of_transport (Ib).laws (hWb) (hAt c₀ hc).1 (hAt c₁ hc₁).1
        b j htr h0)
    have h := slotPosLaws_of_memberSelectors Np R' X E Cw hC Fl hfl At vsel _ _ hS c₁ hc₁ b j hsl
    rw [hv]
    exact Fl.posLawWith_mate_of_transport (laws := (Ib).laws) (hW := hWb) dW hfl (hAt c₀ hc).1 (hAt c₀ hc).2
      (hAt c₁ hc₁).1 hsa (vsel c₁ ((Ib).datum.smPieceAt b (some j))) (TL (vsel c₁ ((Ib).datum.smPieceAt b (some j))))
      (TR (vsel c₁ ((Ib).datum.smPieceAt b (some j)))) b j htr Pr hη hε hmL hmR h

set_option maxHeartbeats 6400000 in
include Np in
/-- **The mates of the pieces of the reader slots at the members from the mirror laws of the block actions**
(Lemma 15.17 and Theorem 15.20): given, at every member and live genuine dual piece, a member carried to it by the mate
of the reader of the slot piece with the same chosen vacuum; the snake identities of the letters. -/
theorem pieceMateFactsMem_of_mirrors {Cw : WireCell (lawsb)} (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (At : ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) (snakeW : (Rb).Snake)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b)))
    (hT : ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
      ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
      ∃ c₁, At c₁ ∧
      ocut (Rb) c₀ (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) =
        rcut (lawsb) c₁ (mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) ∧
      vsel c₀ ((Ib).datum.smMateAt b j) = vsel c₁ ((Ib).datum.smPieceAt b (some j)))
    (hm : ActionMirrors Np R' X E Fl hfl TL TR) :
    PieceMateFactsMem R' X E Cw hC Fl hfl At vsel TL TR := by
  intro c₀ hc b j ha
  obtain ⟨c₁, hc₁, htr, hv⟩ := hT c₀ hc b j ha
  obtain ⟨Pr, hη, hε⟩ := exists_mate_pairing Np R' X E Cw Fl snakeW hfl b j
  obtain ⟨hL, hR⟩ := hm b j Pr ⟨hη, hε⟩
  exact ⟨c₁, hc₁, htr, hv, Pr, hη, hε, hL _, hR _⟩

end RNatCell

end Pieces

/-! ### The host of the cell -/

section HostData

open RecordDatum (wordMatChart)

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

open scoped Notation.Eb Notation.Ib_2 Notation.Wb_2 Notation.hWb_2 Notation.Rb_wW_etc Notation.lawsb_6
  Notation.baseW_PckU Notation.rdW_2 Notation.hflW_2

set_option hygiene false in
local notation "SAI" => ((RecordDatum.WireCell.lifts I.cw).scalarLetterAlgebra
  (RecordDatum.WireCell.lifts_laws I.laws) (Set.range RecordDatum.wemb))

open scoped Notation.YPa Notation.PWc_2

set_option hygiene false in
local notation "MCPk" => (typed% (Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ)
  (RecordDatum.wordMatChart (lawsb) PckU))

set_option hygiene false in
local notation "MCTk" T:max => (typed% (Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ)
  (RecordDatum.wordMatChart (lawsb) (PckU ≫ T)))

set_option hygiene false in
local notation "MCPr" => (typed% (Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ)
  (RecordDatum.wordMatChart (lawsb) PckU))

set_option hygiene false in
local notation "MCTr" T:max => (typed% (Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ)
  (RecordDatum.wordMatChart (lawsb) (PckU ≫ T)))

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The place readings of the blocks on the live slot pieces at the members of a family of cuts** (Lemma 15.17): as
`CellBentData.UnitReads`, at the members of `At`. -/
def CellBentData.UnitReadsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (κ : Type) [Fintype κ] (pos : Fin (Ib).datum.slotMatePieces → κ) : Prop :=
  (∀ c₀ a, @Fintype.card (I.cw.vacua.ι (vsel c₀ a)) I.hι = Fintype.card κ) ∧
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    (∃ τ : I.cw.vacua.ι (vsel c₀ a) ≃ κ, ∀ k,
      MCTk (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (if τ k = pos a then (1 : ℂ) else 0) • MCPk) ∧
    (∃ τ : I.cw.vacua.ι (vsel c₀ a) ≃ κ, ∀ k,
      MCTk (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (if τ k = pos a then (1 : ℂ) else 0) • MCPk)

set_option maxHeartbeats 6400000 in
/-- **The readings of the turned actions of the blocks on the live slot pieces at the members of a family of cuts**
(Lemma 15.17): as `CellBentData.PlaceReads`, at the members of `At`. -/
def CellBentData.PlaceReadsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    (κ : Type) [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ) : Prop :=
  (∀ c₀ a, @Fintype.card (I.cw.vacua.ι (vsel c₀ a)) I.hι = Fintype.card κ) ∧
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    (∃ τ : I.cw.vacua.ι (vsel c₀ a) ≃ κ, ∀ k,
      MCTk (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PL a (τ k))) ⊗ₖ
          (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk) ∧
    (∃ τ : I.cw.vacua.ι (vsel c₀ a) ≃ κ, ∀ k,
      MCTk (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PR a (τ k))) ⊗ₖ
          (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk)

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The readings of the blocks through the place indicators of the unit at the members from the place readings**
(Lemma 15.17). -/
theorem CellBentData.placeReadsAt_of_unitReadsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    (κ : Type) [Fintype κ] (pos : Fin (Ib).datum.slotMatePieces → κ) (h : I.UnitReadsAt At vsel TL TR κ pos) :
    I.PlaceReadsAt At vsel TL TR sJ i κ (placeUnitVec N.family sJ pos) (placeUnitVec N.family sJ pos) := by
  refine ⟨h.1, ?_⟩
  intro c₀ hc b j ha a
  kernel_exact placeUnitVec_readPair (F := N.family) (C := Cd) (Z := YPa a)
    (ι := I.cw.vacua.ι (vsel c₀ a)) R' sJ pos i a MCPk
    (fun k => MCTk (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k))
    (fun k => MCTk (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k))
    (h.2 c₀ hc b j ha)

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The place laws in complex form at the members of a family of cuts** (Lemma 15.17): as
`CellBentData.PlacePositionLaws`, with the block actions read at the members of `At`. -/
def CellBentData.PlacePositionLawsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ) : Prop :=
  I.PositionVectorLaws sJ i PL PR ∧
  (∀ c₀ a, Function.Bijective (σL c₀ a)) ∧ (∀ c₀ a, Function.Bijective (σR c₀ a)) ∧
  (∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      MCTk (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PL a (σL c₀ a k))) ⊗ₖ
          (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk) ∧
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      MCTk (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PR a (σR c₀ a k))) ⊗ₖ
          (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk))

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The place laws in complex form at the members from the laws of the position vectors and the readings of the
blocks** (Lemma 15.17): the bijections of the blocks onto the points are those of the readings at the live
slot pieces of the members, and any bijection elsewhere. -/
theorem CellBentData.placePositionLawsAt_of_readsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (hV : I.PositionVectorLaws sJ i PL PR) (hR : I.PlaceReadsAt At vsel TL TR sJ i κ PL PR) :
    ∃ σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ,
      I.PlacePositionLawsAt At vsel TL TR sJ i PL PR σL σR := by
  letI : ∀ v, Fintype (I.cw.vacua.ι v) := fun _ => I.hι
  obtain ⟨hcard, hread⟩ := hR
  let GLs : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), (I.cw.vacua.ι (vsel c₀ a) ≃ κ) → Prop :=
    fun c₀ a τ => ∀ k, MCTk (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
      (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PL a (τ k))) ⊗ₖ
        (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk
  let GRs : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), (I.cw.vacua.ι (vsel c₀ a) ≃ κ) → Prop :=
    fun c₀ a τ => ∀ k, MCTk (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
      (rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PR a (τ k))) ⊗ₖ
        (1 : Matrix (YPa a) (YPa a) ℂ)) * MCPk
  let τL : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) ≃ κ :=
    fun c₀ a => if h : ∃ τ, GLs c₀ a τ then h.choose else Fintype.equivOfCardEq (hcard c₀ a)
  let τR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) ≃ κ :=
    fun c₀ a => if h : ∃ τ, GRs c₀ a τ then h.choose else Fintype.equivOfCardEq (hcard c₀ a)
  refine ⟨fun c₀ a => τL c₀ a, fun c₀ a => τR c₀ a, hV, fun c₀ a => (τL c₀ a).bijective,
    fun c₀ a => (τR c₀ a).bijective, ?_⟩
  intro c₀ hc b j ha
  obtain ⟨eL, eR⟩ := hread c₀ hc b j ha
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hτ : τL c₀ ((Ib).datum.smPieceAt b (some j)) = eL.choose := dite_eq_left eL
    beta_reduce
    rw [hτ]
    exact eL.choose_spec k
  · have hτ : τR c₀ ((Ib).datum.smPieceAt b (some j)) = eR.choose := dite_eq_left eR
    beta_reduce
    rw [hτ]
    exact eR.choose_spec k

set_option maxHeartbeats 6400000 in
open Classical in
/-- **The place laws at the members of a family of cuts** (Lemma 15.17): as
`CellBentData.PlaceLaws`, with the block actions read at the members of `At`. -/
def CellBentData.PlaceLawsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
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
  (∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      MCTr (TL (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (((Rb).rightMul (aL a (σL c₀ a k))).map X.L.complexEmbedding ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) *
          MCPr) ∧
    (∀ k : I.cw.vacua.ι (vsel c₀ a),
      MCTr (TR (vsel c₀ a) (I.fl.side dW (base := baseW) a) k) =
        (((Rb).rightMul (aR a (σR c₀ a k))).map X.L.complexEmbedding ⊗ₖ (1 : Matrix (YPa a) (YPa a) ℂ)) *
          MCPr))

set_option maxHeartbeats 6400000 in
/-- **The place laws at the members from the place laws in complex form** (Lemma 15.17): the lifts of
the images to the field are chosen; they are self-adjoint and their right multiplications read in `ℂ` are those of the
images. -/
theorem CellBentData.placeLawsAt_of_positionLawsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ)
    (h : I.PlacePositionLawsAt At vsel TL TR sJ i PL PR σL σR) :
    ∃ aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K,
      I.PlaceLawsAt At vsel TL TR sJ i PL PR aL aR σL σR := by
  obtain ⟨⟨hP, hoL, hηL, hsL, hmL, hEL, hVL, hoR, hηR, hsR, hmR, hER, hVR⟩, hσL, hσR, hQ1⟩ := h
  let aL : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K := fun a c t =>
    (RingHom.mem_range.mp (hmL a c t)).choose
  let aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K := fun a c t =>
    (RingHom.mem_range.mp (hmR a c t)).choose
  have haL : ∀ a c t, X.L.complexEmbedding (aL a c t) = codeImage R' (sJ a) (i a) (PL a c) t :=
    fun a c t => (RingHom.mem_range.mp (hmL a c t)).choose_spec
  have haR : ∀ a c t, X.L.complexEmbedding (aR a c t) = codeImage R' (sJ a) (i a) (PR a c) t :=
    fun a c t => (RingHom.mem_range.mp (hmR a c t)).choose_spec
  refine ⟨aL, aR, hP, hoL, hηL, haL,
    fun a c => X.bendWire_star_codeImage (Eb) hP (i a) (PL a c) (hEL a c) (hsL a c) (haL a c),
    hEL, hVL, hoR, hηR, haR,
    fun a c => X.bendWire_star_codeImage (Eb) hP (i a) (PR a c) (hER a c) (hsR a c) (haR a c),
    hER, hVR, hσL, hσR, ?_⟩
  have hmapL : ∀ a c, ((Rb).rightMul (aL a c)).map X.L.complexEmbedding =
      rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PL a c)) :=
    fun a c => X.bendWire_map_rightMul_codeImage (Eb) (i a) (PL a c) (haL a c)
  have hmapR : ∀ a c, ((Rb).rightMul (aR a c)).map X.L.complexEmbedding =
      rightMulM R'.toSlotFrame.mul (codeImage R' (sJ a) (i a) (PR a c)) :=
    fun a c => X.bendWire_map_rightMul_codeImage (Eb) (i a) (PR a c) (haR a c)
  intro c₀ hc b j ha
  obtain ⟨hL, hR⟩ := hQ1 c₀ hc b j ha
  intro a
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [hmapL]
    kernel_exact hL k
  · rw [hmapR]
    kernel_exact hR k

set_option maxHeartbeats 6400000 in
/-- **The selector laws at the pieces of the reader slots of the host of the cell at the members of a family of
cuts for given block actions** (`MemberSelectorLaws`). -/
def CellBentData.MemberSelectorLaws (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (@RNatCell.MemberSelectorLaws _ _ _ _ _ _ _ _ _ _ _ R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a))) At vsel (fun _ : I.cw.vacua.V => I.hι)
    (fun c₀ a k => TL (vsel c₀ a) (I.fl.side dW (base := RecordDatum.wemb ∘ (Ib).datum.smBase) a) k)
    (fun c₀ a k => TR (vsel c₀ a) (I.fl.side dW (base := RecordDatum.wemb ∘ (Ib).datum.smBase) a) k)

set_option maxHeartbeats 6400000 in
/-- **The per-piece position law at the host of the cell at the members of a family of cuts for given block
actions** (`PiecePosLawsMem`). -/
def CellBentData.PiecePosLawsMem (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (RNatCell.PiecePosLawsMem R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    At vsel TL TR

set_option maxHeartbeats 6400000 in
/-- **The mates of the pieces of the reader slots of the host of the cell at the members of a family of cuts for
given block actions** (`PieceMateFactsMem`). -/
def CellBentData.PieceMateFactsMem (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (RNatCell.PieceMateFactsMem R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    At vsel TL TR

set_option maxHeartbeats 6400000 in
/-- **The per-piece position law at the host of the cell at the members for given block actions from the selector
laws at the slot pieces and the mates**, with central self-adjoint members, readers at every letter and
self-adjoint readers. -/
theorem CellBentData.piecePosLawsMem_of_slotSelectors (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (hAt : ∀ c, At c → (Rb).IsCentral c ∧ (Rb).star c = c)
    (hpos : ∀ c, 0 < (Ib).datum.readerCount c)
    (hsa : ∀ a, RecordDatum.oadj (X.bendWireDatum_laws (Eb) false)
      (RecordDatum.wireSmReader (Wb) (Ib).laws a) = RecordDatum.wireSmReader (Wb) (Ib).laws a)
    (hS : I.MemberSelectorLaws At vsel TL TR) (hM : I.PieceMateFactsMem At vsel TL TR) :
    I.PiecePosLawsMem At vsel TL TR := by
  kernel_exact kapp% (@RNatCell.piecePosLawsMem_of_slotSelectors _ _ _ _ _ _ _ _ _ _ _ Np _ _ R' X E) I.cw I.laws
    I.fl (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    At vsel (fun _ : I.cw.vacua.V => I.hι) TL TR hAt hpos hsa hS hM

set_option maxHeartbeats 6400000 in
/-- **The selector laws at the members from the place laws at the members** (Lemma 15.17):
the selectors of the blocks are the lifted position images at their places; they sum to the unit under an atom below
each member. -/
theorem CellBentData.memberSelectorLaws_of_placeLawsAt (I : CellBentData Y Np R' X E) (hI : ImgInField X E)
    (hpos : ∀ b, 0 < (Ib).datum.readerCount b)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (hAt : ∀ c, At c → (Rb).IsCentral c)
    (hbelow : ∀ c₀, At c₀ → ∃ c, (SAI).IsAtom c ∧ (Rb).prod c₀ c = c₀)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ) (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    {κ : Type} [Fintype κ] (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ)
    (h : I.PlaceLawsAt At vsel TL TR sJ i PL PR aL aR σL σR) : I.MemberSelectorLaws At vsel TL TR := by
  classical
  let _ : ∀ v, Fintype (I.cw.vacua.ι v) := fun _ => I.hι
  let _ : Fintype I.ι := I.hι
  have hP := h.1
  have hh1 := h.2
  have hoL := hh1.1
  have hh2 := hh1.2
  have hηL := hh2.1
  have hh3 := hh2.2
  have haL := hh3.1
  have hh4 := hh3.2
  have hsL := hh4.1
  have hh5 := hh4.2
  have hEL := hh5.1
  have hh6 := hh5.2
  have hVL := hh6.1
  have hh7 := hh6.2
  have hoR := hh7.1
  have hh8 := hh7.2
  have hηR := hh8.1
  have hh9 := hh8.2
  have haR := hh9.1
  have hh10 := hh9.2
  have hsR := hh10.1
  have hh11 := hh10.2
  have hER := hh11.1
  have hh12 := hh11.2
  have hVR := hh12.1
  have hh13 := hh12.2
  have hσL := hh13.1
  have hh14 := hh13.2
  have hσR := hh14.1
  have hQ1 := hh14.2
  intro c₀ hc b j ha a
  let c := (hbelow c₀ hc).choose
  have hcA := (hbelow c₀ hc).choose_spec.1
  have hce := (hbelow c₀ hc).choose_spec.2
  have hBL := (hQ1 c₀ hc b j ha).1
  have hBR := (hQ1 c₀ hc b j ha).2
  have lawsL := X.bendWire_placeSelector_laws E (i a) (PL a) (hoL a) (hηL a) (aL a) (haL a) (hsL a) (σL c₀ a)
    (hσL c₀ a) c
  have lawsR := X.bendWire_placeSelector_laws E (i a) (PR a) (hoR a) (hηR a) (aR a) (haR a) (hsR a) (σR c₀ a)
    (hσR c₀ a) c
  have hrd := (I.exists_pieceRho hI hpos a).choose_spec _ ((Ib).datum.slotMateEquiv_symm_pieceAt b j)
  let sp := (Ib).datum.slotPieceOf a
  let liftR := imgLift X E hI sp.1 ⟨sp.2.val, RecordDatum.slotPiece_lt sp (hpos _)⟩
  let rhoR := (I.exists_pieceRho hI hpos a).choose
  have p1 := RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := I.fl) (base := baseW) (d := dW) hflW a
  have p2 := RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a
  have p3 := I.unitValC_pieceφ a
  have hPr := RecordDatum.wordMatChart_piece_parts (lawsb) p1 (hAt c₀ hc) p2 p3 liftR rhoR hrd
  have ml := fun k : I.cw.vacua.ι (vsel c₀ a) =>
    I.mem_of_codeImage hP (i a) (PL a (σL c₀ a k)) (hEL a (σL c₀ a k)) (hVL a (σL c₀ a k)) (haL a (σL c₀ a k))
  have mr := fun k : I.cw.vacua.ι (vsel c₀ a) =>
    I.mem_of_codeImage hP (i a) (PR a (σR c₀ a k)) (hER a (σR c₀ a k)) (hVR a (σR c₀ a k)) (haR a (σR c₀ a k))
  exact kex% ((Eb).legΛ sp.1) (inferInstanceAs (Fintype ((Eb).legΛ sp.1))) liftR
    (fun l => I.pieceU a * rhoR l * (I.pieceU a)ᴴ)
    (fun k => aL a (σL c₀ a k)) (fun k => aR a (σR c₀ a k)) c hcA hce hPr hBL hBR
    ml lawsL.1 lawsL.2.1 lawsL.2.2 mr lawsR.1 lawsR.2.1 lawsR.2.2

set_option maxHeartbeats 6400000 in
/-- **The transport of the members to the slot pieces of the live genuine dual pieces** (Theorem 15.1 and Lemma 15.17):
at every member `c₀` and live genuine dual piece, a member `c₁` with `c₁ Θ = Θ c₀` for the reader `Θ` of the slot piece,
read through the mate, whose chosen vacuum for the slot piece is that of the genuine dual piece at `c₀`. -/
def CellBentData.MemberMateTransport (_I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → _I.cw.vacua.V) : Prop :=
  ∀ c₀, At c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    RecordDatum.ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
    ∃ c₁, At c₁ ∧
    RecordDatum.ocut (Rb) c₀ (RecordDatum.mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) =
      RecordDatum.rcut (lawsb) c₁ (RecordDatum.mateLetter (lawsb) _ (rdW ((Ib).datum.smPieceAt b (some j)))) ∧
    vsel c₀ ((Ib).datum.smMateAt b j) = vsel c₁ ((Ib).datum.smPieceAt b (some j))

set_option maxHeartbeats 6400000 in
/-- **The inputs of the per-piece position law at the host of the cell at the members of a family of cuts**: the
images in the field, readers at every letter, self-adjoint readers, the place laws at the members for the turned
actions of the blocks and the mates at the members for the turned actions. -/
def CellBentData.PlaceInputsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V) : Prop :=
  ImgInField X E ∧ (∀ b, 0 < (Ib).datum.readerCount b) ∧
  (∀ a, RecordDatum.oadj (X.bendWireDatum_laws (Eb) false)
    (RecordDatum.wireSmReader (Wb) (Ib).laws a) = RecordDatum.wireSmReader (Wb) (Ib).laws a) ∧
  (∃ (κ : Type) (_ : Fintype κ) (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ)
    (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))) (PL PR : ∀ a, κ → (N.family.code (sJ a)).H → ℂ)
    (aL aR : Fin (Ib).datum.slotMatePieces → κ → (Rb).Reg → X.L.K)
    (σL σR : ∀ (c₀ : (Rb).Reg → X.L.K) (a : Fin (Ib).datum.slotMatePieces), I.cw.vacua.ι (vsel c₀ a) → κ),
    I.PlaceLawsAt At vsel I.turnedTL I.turnedTR sJ i PL PR aL aR σL σR) ∧
  I.PieceMateFactsMem At vsel I.turnedTL I.turnedTR

set_option maxHeartbeats 6400000 in
/-- **The per-piece position law at the host of the cell at the members from the place inputs at the members**
(Lemma 15.17 and Theorem 15.20): for central self-adjoint members, each below an atom of the scalars
passing the embedded letters. -/
theorem CellBentData.piecePosLawsMem_of_placeInputsAt (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (hAt : ∀ c, At c → (Rb).IsCentral c ∧ (Rb).star c = c)
    (hbelow : ∀ c₀, At c₀ → ∃ c, (SAI).IsAtom c ∧ (Rb).prod c₀ c = c₀)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (h : I.PlaceInputsAt At vsel) : I.PiecePosLawsMem At vsel I.turnedTL I.turnedTR := by
  obtain ⟨hI, hpos, hsa, ⟨κ, _, sJ, i, PL, PR, aL, aR, σL, σR, hL⟩, hM⟩ := h
  exact I.piecePosLawsMem_of_slotSelectors At vsel I.turnedTL I.turnedTR hAt hpos hsa
    (I.memberSelectorLaws_of_placeLawsAt hI hpos At (fun c hc => (hAt c hc).1) hbelow vsel _ _ sJ i PL PR aL aR
      σL σR hL) hM

set_option maxHeartbeats 6400000 in
/-- **The mates of the pieces of the reader slots at the members for the turned actions at the host of the cell**
(Lemma 15.17 and Theorem 15.20): from the mirror laws of the turned actions, given at every member and live genuine dual
piece a member carried to it by the mate of the reader of the slot piece with the same chosen vacuum. -/
theorem CellBentData.pieceMateFactsMem_turned (I : CellBentData Y Np R' X E)
    (At : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Prop)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (hT : I.MemberMateTransport At vsel) (h : I.TurnedMirrors) :
    I.PieceMateFactsMem At vsel I.turnedTL I.turnedTR := by
  kernel_exact kapp% (@pieceMateFactsMem_of_mirrors _ _ _ _ _ _ _ _ _ _ _ Np _ _ R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces =>
      X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a))) At vsel
    (RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)) I.turnedTL I.turnedTR
    hT h

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
