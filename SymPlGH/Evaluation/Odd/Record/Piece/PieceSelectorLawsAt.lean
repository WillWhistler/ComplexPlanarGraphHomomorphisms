module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelectorAtom
public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePositionsAt
public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateCases
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The selector laws at the slot pieces for any block actions (Lemma 15.17)

Lemma 15.17 (each selected piece has its own block; the diagonal at the common
reference: `κ(j_i ⊗ x) = x p_i`).

The selector laws at the pieces of the reader slots are stated for any family of block actions `TL`, `TR` on the pair
words of the pieces (`RNatCell.SlotSelectorLawsAt`): a reading of the piece by parts, the block actions acting on it
through selectors, the selectors scalars of the algebra of the atom, self-adjoint, idempotent and summing to the unit
under the atom. They give, at every atom and live piece of a reader slot, one block fixing the piece and the others
killing it on each side (`RNatCell.slotPosLaws_of_selectorsAt`, through `RecordDatum.comp_eq_ite_of_selectors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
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
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC_2 Notation.YP Notation.PWa

include Np in
/-- **The selector laws at the pieces of the reader slots for given block actions** (Lemma 15.17): at every atom and
live piece of a reader slot, a reading of the piece by parts, selectors of the reference through which the block
actions `TL`, `TR` of the chosen vacuum act on the piece, scalars of the algebra of the atom, self-adjoint, idempotent
and summing to the unit under the atom. -/
def SlotSelectorLawsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (c₀ : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces), Cw.vacua.ι (vsel c₀ a) →
      ((PWa a) ⟶ (PWa a))) : Prop :=
  ∀ c₀, AtC c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
    let a := (Ib).datum.smPieceAt b (some j)
    ∃ (Λ : Type) (_ : Fintype Λ) (z : Λ → (Rb).Reg → (Ib).L.K) (N : Λ → Matrix (YP) (YP) ℂ)
      (gL gR : Cw.vacua.ι (vsel c₀ a) → (Rb).Reg → (Ib).L.K),
    (wordMatChart (lawsb) PckU =
      ∑ l, ((Rb).rightMul ((Rb).prod c₀ (z l))).map (Ib).L.complexEmbedding ⊗ₖ N l) ∧
    (∀ k, wordMatChart (lawsb) (PckU ≫ TL c₀ a k) =
      (((Rb).rightMul (gL k)).map (Ib).L.complexEmbedding ⊗ₖ (1 : Matrix (YP) (YP) ℂ)) *
        wordMatChart (lawsb) PckU) ∧
    (∀ k, wordMatChart (lawsb) (PckU ≫ TR c₀ a k) =
      (((Rb).rightMul (gR k)).map (Ib).L.complexEmbedding ⊗ₖ (1 : Matrix (YP) (YP) ℂ)) *
        wordMatChart (lawsb) PckU) ∧
    (∀ k, ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).mem (gL k)) ∧
    (∀ k, (Rb).star (gL k) = gL k) ∧ (∀ k, (Rb).prod (gL k) (gL k) = gL k) ∧
    (Rb).prod c₀ (∑ k, gL k) = c₀ ∧
    (∀ k, ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).mem (gR k)) ∧
    (∀ k, (Rb).star (gR k) = gR k) ∧ (∀ k, (Rb).prod (gR k) (gR k) = gR k) ∧
    (Rb).prod c₀ (∑ k, gR k) = c₀

set_option maxHeartbeats 1000000

open Classical in
include Np in
/-- **One block fixes each live slot piece and the others kill it, on each side, from the selector
laws** (Lemma 15.17): for any block actions. -/
theorem slotPosLaws_of_selectorsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (c₀ : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces), Cw.vacua.ι (vsel c₀ a) →
      ((PWa a) ⟶ (PWa a)))
    (hS : SlotSelectorLawsAt R' X E Cw hC Fl hfl vsel TL TR) :
    ∀ c₀, AtC c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
      ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
      let a := (Ib).datum.smPieceAt b (some j)
      (∃ pvL, ∀ k, PckU ≫ TL c₀ a k = if k = pvL then PckU else 0) ∧
        ∃ pvR, ∀ k, PckU ≫ TR c₀ a k = if k = pvR then PckU else 0 := by
  intro c₀ hc b j ha a
  obtain ⟨Λ, _, z, N, gL, gR, hP, hBL, hBR, hmL, hsL, hiL, h1L, hmR, hsR, hiR, h1R⟩ := hS c₀ hc b j ha
  exact ⟨RecordDatum.comp_eq_ite_of_selectors (lawsb) hc.isAtom (wordMatChart (lawsb)) (wordMatChart_injective (lawsb))
      (wordMatChart_zero (lawsb)) z N hP (TL c₀ a) gL hBL hmL hsL hiL h1L,
    RecordDatum.comp_eq_ite_of_selectors (lawsb) hc.isAtom (wordMatChart (lawsb)) (wordMatChart_injective (lawsb))
      (wordMatChart_zero (lawsb)) z N hP (TR c₀ a) gR hBR hmR hsR hiR h1R⟩

set_option maxHeartbeats 200000

open scoped Notation.PWb

include Np in
/-- **The per-piece position law for given block actions** (Lemma 15.17): at every atom and live piece, one
block of the chosen vacuum fixes the selected piece through the left action `TL` and the others kill it, and likewise
through the right action `TR`. -/
def PiecePosLawsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b))) : Prop :=
  ∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
    RecordDatum.RecordVacua.FusedLetters.PosLawWith (laws := (Ib).laws) (hW := hWb) Fl dW hfl c₀ (vsel c₀ a)
      (TL (vsel c₀ a)) (TR (vsel c₀ a)) a

include Np in
/-- **The mates of the pieces of the reader slots for given block actions** (Section 15): at every atom and live
genuine dual piece, its chosen vacuum is that of the piece of its slot, the pair words of the two pieces are paired
exactly by the carried cup and cap, and the adjoint mates of the actions of every block on the piece of the slot are
the actions of the same block on the genuine dual piece, the two sides exchanged. -/
def PieceMateFactsAt (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b))) : Prop :=
  ∀ c₀, AtC c₀ → ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
    ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
    vsel c₀ ((Ib).datum.smMateAt b j) = vsel c₀ ((Ib).datum.smPieceAt b (some j)) ∧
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
      (∀ i : Cw.vacua.ι (vsel c₀ ((Ib).datum.smPieceAt b (some j))),
          TL _ (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
          letI : HasRightDual (PWa ((Ib).datum.smPieceAt b (some j))) := ⟨PWa ((Ib).datum.smMateAt b j)⟩
          (wordDagger (lawsb)).adjoint
            ((TR _ (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ)) ∧
      (∀ i : Cw.vacua.ι (vsel c₀ ((Ib).datum.smPieceAt b (some j))),
          TR _ (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
          letI : HasRightDual (PWa ((Ib).datum.smPieceAt b (some j))) := ⟨PWa ((Ib).datum.smMateAt b j)⟩
          (wordDagger (lawsb)).adjoint
            ((TL _ (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ))

include Np in
/-- **The position law of all pieces for given block actions from that of the slot pieces and of the mates**
(Section 15): when every letter has readers, every piece is the piece of a reader slot or the genuine dual
piece of one. -/
theorem piecePosLawsAt_of_slots (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b)))
    (hpos : ∀ c, 0 < (Ib).datum.readerCount c)
    (hslot : ∀ c₀, AtC c₀ → ∀ b j, ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
      RecordDatum.RecordVacua.FusedLetters.PosLawWith (laws := (Ib).laws) (hW := hWb) Fl dW hfl c₀
        (vsel c₀ ((Ib).datum.smPieceAt b (some j))) (TL (vsel c₀ ((Ib).datum.smPieceAt b (some j))))
        (TR (vsel c₀ ((Ib).datum.smPieceAt b (some j)))) ((Ib).datum.smPieceAt b (some j)))
    (hmate : ∀ c₀, AtC c₀ → ∀ b j, ocut (Rb) c₀ (rdW ((Ib).datum.smMateAt b j)) ≠ 0 →
      RecordDatum.RecordVacua.FusedLetters.PosLawWith (laws := (Ib).laws) (hW := hWb) Fl dW hfl c₀
        (vsel c₀ ((Ib).datum.smMateAt b j)) (TL (vsel c₀ ((Ib).datum.smMateAt b j)))
        (TR (vsel c₀ ((Ib).datum.smMateAt b j))) ((Ib).datum.smMateAt b j)) :
    PiecePosLawsAt R' X E Cw hC Fl hfl vsel TL TR := by
  intro c₀ hc a ha
  rcases (Ib).datum.smPiece_cases hpos a with ⟨b, j, rfl⟩ | ⟨b, j, rfl⟩
  · exact hslot c₀ hc b j ha
  · exact hmate c₀ hc b j ha

include Np in
/-- **The per-piece position law for given block actions from the selector laws at the slot pieces and the mates**
(Section 15): with readers at every letter and self-adjoint readers. -/
theorem piecePosLawsAt_of_slotSelectors (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) [∀ v, Fintype (Cw.vacua.ι v)]
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b)))
    (hpos : ∀ c, 0 < (Ib).datum.readerCount c)
    (hsa : ∀ a, oadj (lawsb) (rdW a) = rdW a)
    (hS : SlotSelectorLawsAt R' X E Cw hC Fl hfl vsel
      (fun c₀ a k => TL (vsel c₀ a) (Fl.side dW (base := baseW) a) k)
      (fun c₀ a k => TR (vsel c₀ a) (Fl.side dW (base := baseW) a) k))
    (hM : PieceMateFactsAt R' X E Cw hC Fl hfl vsel TL TR) :
    PiecePosLawsAt R' X E Cw hC Fl hfl vsel TL TR := by
  refine piecePosLawsAt_of_slots Np R' X E Cw hC Fl hfl vsel TL TR hpos
    (fun c₀ hc b j ha => slotPosLaws_of_selectorsAt Np R' X E Cw hC Fl hfl vsel _ _ hS c₀ hc b j ha)
    fun c₀ hc b j ha => ?_
  obtain ⟨hv, Pr, hη, hε, hmL, hmR⟩ := hM c₀ hc b j ha
  have hsl : ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 := fun h0 =>
    ha (RecordDatum.ocut_wireSmReader_mateAt_eq_zero (Ib).laws (hWb) hc.isAtom.1.1 b j h0)
  have h := slotPosLaws_of_selectorsAt Np R' X E Cw hC Fl hfl vsel _ _ hS c₀ hc b j hsl
  rw [hv]
  exact Fl.posLawWith_mateAt (laws := (Ib).laws) (hW := hWb) dW hfl hc.isAtom.1.1 hc.isAtom.2.1 hsa
    (vsel c₀ ((Ib).datum.smPieceAt b (some j))) (TL (vsel c₀ ((Ib).datum.smPieceAt b (some j))))
    (TR (vsel c₀ ((Ib).datum.smPieceAt b (some j)))) b j Pr hη hε hmL hmR h

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The host of the cell -/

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

open scoped Notation.Eb Notation.Ib_2 Notation.Wb_2 Notation.hWb_2 Notation.Rb_wW_etc Notation.lawsb_6 Notation.PWc_2

/-- **The selector laws at the pieces of the reader slots of the host of the cell for given block actions**
(`SlotSelectorLawsAt`). -/
def CellBentData.SlotSelectorLawsAt (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (@RNatCell.SlotSelectorLawsAt _ _ _ _ _ _ _ _ _ _ _ R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a))) vsel (fun _ : I.cw.vacua.V => I.hι)
    (fun c₀ a k => TL (vsel c₀ a) (I.fl.side dW (base := RecordDatum.wemb ∘ (Ib).datum.smBase) a) k)
    (fun c₀ a k => TR (vsel c₀ a) (I.fl.side dW (base := RecordDatum.wemb ∘ (Ib).datum.smBase) a) k)

/-- **The per-piece position law at the host of the cell for given block actions** (`PiecePosLawsAt`). -/
def CellBentData.PiecePosLawsAt (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (RNatCell.PiecePosLawsAt R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    vsel TL TR

/-- **The mates of the pieces of the reader slots of the host of the cell for given block actions**
(`PieceMateFactsAt`). -/
def CellBentData.PieceMateFactsAt (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b))) : Prop :=
  kapp% (RNatCell.PieceMateFactsAt R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    vsel TL TR

/-- **The per-piece position law at the host of the cell for given block actions from the selector laws at the slot
pieces and the mates**, with readers at every letter and self-adjoint readers. -/
theorem CellBentData.piecePosLawsAt_of_slotSelectors (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (TL TR : ∀ (v : I.cw.vacua.V) (b : Bool), I.cw.vacua.ι v → ((PWc b) ⟶ (PWc b)))
    (hpos : ∀ c, 0 < (Ib).datum.readerCount c)
    (hsa : ∀ a, RecordDatum.oadj (X.bendWireDatum_laws (Eb) false)
      (RecordDatum.wireSmReader (Wb) (Ib).laws a) = RecordDatum.wireSmReader (Wb) (Ib).laws a)
    (hS : I.SlotSelectorLawsAt vsel TL TR) (hM : I.PieceMateFactsAt vsel TL TR) : I.PiecePosLawsAt vsel TL TR := by
  kernel_exact kapp% (@RNatCell.piecePosLawsAt_of_slotSelectors _ _ _ _ _ _ _ _ _ _ _ Np _ _ R' X E) I.cw I.laws I.fl
    (fun a : Fin (Ib).datum.slotMatePieces => X.wireFl_of_not_wire R' (Eb) _
      (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    vsel (fun _ : I.cw.vacua.V => I.hι) TL TR hpos hsa hS hM

end RNatCell

end HostData


end SymPlGH.Evaluation.Odd.Record
