module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The positions of the points at the selected pieces from their parts (Lemma 15.17)

See Lemma 15.17.

`PiecePositions` (the inputs of `pieceType_of_positions`) asks for a whole type `jPos c₀ a` at every atom `c₀` and live
piece `a`, with the incidence and the two positions above `c₀` and the cut units of the blocks acting diagonally on the
selected piece. For a choice `vsel c₀ a` of a vacuum of each piece at each atom it splits into two parts:

* `PiecePosLaws vsel`: at every atom and live piece, the cut units of the blocks of the chosen vacuum act on the
  selected piece through the left (right) turned pair action as the identity at one position and as zero at the others
  (the per-piece position law of the comparison code). A vacuum whose position cut lies off the atom kills the piece,
  so the law is asked only at the chosen vacuum;
* `PieceSupports vsel`: a whole type exists, each live piece has an incidence of its chosen vacuum above the atom, and
  every position at which the cut units act diagonally has its support above the atom.

`piecePositions_of_parts` chooses the positions of the law and assembles `PiecePositionsAt vsel`;
`piecePosLaws_of_dichotomy` gives the law from the dichotomy of the actions of the cut units on the piece and their
sum (Lemma 15.17), by counting (`exists_comp_eq_ite_of_dichotomy`). The same at the host of the cell
(`RNatCell.CellBentData.piecePositions_of_parts`, `RNatCell.CellBentData.piecePosLaws_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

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
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC_2

set_option hygiene false in
local notation "AtP" c:max =>
  ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c

open Classical in
include Np in
/-- **The per-piece position law** (Lemma 15.17): at every atom and live piece, the cut units of the blocks of
the chosen vacuum act on the selected piece through the left turned pair action as the identity at one position and as
zero at the others, and likewise through the right one. -/
def PiecePosLaws (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) : Prop :=
  let _ : N.Placement := Np
  ∀ c₀, AtC c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
    (∃ pvL : Cw.vacua.ι (vsel c₀ a), ∀ k : Cw.vacua.ι (vsel c₀ a),
      PckU ≫ (λ_ _).inv ≫ ((Cw.vacua.rU (vsel c₀ a) ≫ Cw.vacua.rQ (vsel c₀ a) k) ▷ _) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ (vsel c₀ a) k hH
          (Fl.side dW (base := baseW) a)) =
      if k = pvL then PckU else 0) ∧
    (∃ pvR : Cw.vacua.ι (vsel c₀ a), ∀ k : Cw.vacua.ι (vsel c₀ a),
      PckU ≫ (ρ_ _).inv ≫ (_ ◁ (Cw.vacua.rU (vsel c₀ a) ≫ Cw.vacua.rQ (vsel c₀ a) k)) ≫
        RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ (vsel c₀ a) k hH
          (Fl.side dW (base := baseW) a)) =
      if k = pvR then PckU else 0)

open Classical in
include Np in
/-- **The supports of the pieces** (Lemma 15.17): a whole type exists; each live piece at an atom has an
incidence of its chosen vacuum above the atom, and every position at which the cut units of the blocks of that vacuum
act diagonally on the selected piece, through the left or the right turned pair action, has its support above the
atom. -/
def PieceSupports (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) : Prop :=
  let _ : N.Placement := Np
  Nonempty Cw.vacua.WT ∧
  ∃ inc : ∀ c₀ a, Cw.vacua.Inc (vsel c₀ a),
    (∀ c₀, AtP c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → (Rb).prod c₀ (Cw.vacua.z (vsel c₀ a) (inc c₀ a)) = c₀) ∧
    (∀ c₀, AtP c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ pv : Cw.vacua.ι (vsel c₀ a),
      (∀ k : Cw.vacua.ι (vsel c₀ a),
        PckU ≫ (λ_ _).inv ≫ ((Cw.vacua.rU (vsel c₀ a) ≫ Cw.vacua.rQ (vsel c₀ a) k) ▷ _) ≫
          RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ (vsel c₀ a) k hH
            (Fl.side dW (base := baseW) a)) =
        if k = pv then PckU else 0) →
      (Rb).prod c₀ (Cw.vacua.s (vsel c₀ a) pv) = c₀) ∧
    (∀ c₀, AtP c₀ → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∀ pv : Cw.vacua.ι (vsel c₀ a),
      (∀ k : Cw.vacua.ι (vsel c₀ a),
        PckU ≫ (ρ_ _).inv ≫ (_ ◁ (Cw.vacua.rU (vsel c₀ a) ≫ Cw.vacua.rQ (vsel c₀ a) k)) ≫
          RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ (vsel c₀ a) k hH
            (Fl.side dW (base := baseW) a)) =
        if k = pv then PckU else 0) →
      (Rb).prod c₀ (Cw.vacua.s (vsel c₀ a) pv) = c₀)

include Np in
set_option maxHeartbeats 820000 in
/-- **The positions of the points from the supports and the per-piece position law** (Lemma 15.17):
at each atom and live piece, the whole type of its chosen vacuum, the two positions of the law and its incidence; at
every piece the type lies at the chosen vacuum (`PiecePositionsAt`). -/
theorem piecePositions_of_parts (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V)
    (hS : PieceSupports Np R' X E Cw hC Fl hH bp ξ hfl vsel) (hP : PiecePosLaws Np R' X E Cw hC Fl hH bp ξ hfl vsel) :
    PiecePositionsAt Np R' X E Cw hC Fl hH bp ξ hfl vsel := by
  classical
  obtain ⟨hWT, inc, hz, hsL, hsR⟩ := hS
  let w : Cw.vacua.WT := Classical.choice hWT
  let jPos : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.WT := fun c₀ a =>
    if h : AtC c₀ ∧ ocut (Rb) c₀ (rdW a) ≠ 0 then
      ⟨vsel c₀ a, Classical.choose (hP c₀ h.1 a h.2).1,
        Classical.choose (hP c₀ h.1 a h.2).2, inc c₀ a⟩
    else ⟨vsel c₀ a, w.2.1, w.2.2.1, w.2.2.2⟩
  have hj : ∀ c₀ (hc : AtC c₀) a (ha : ocut (Rb) c₀ (rdW a) ≠ 0), jPos c₀ a =
      ⟨vsel c₀ a, Classical.choose (hP c₀ hc a ha).1,
        Classical.choose (hP c₀ hc a ha).2, inc c₀ a⟩ :=
    fun c₀ hc a ha => dite_eq_left ⟨hc, ha⟩
  have hv : ∀ c₀ a, (jPos c₀ a).1 = vsel c₀ a := by
    intro c₀ a
    show (if h : AtC c₀ ∧ ocut (Rb) c₀ (rdW a) ≠ 0 then _ else _ : Cw.vacua.WT).1 = vsel c₀ a
    split <;> rfl
  refine ⟨jPos, hv, fun c₀ hc a ha => ?_, fun c₀ hc a ha => ?_, fun c₀ hc a ha => ?_, fun c₀ hc a ha => ?_,
    fun c₀ hc a ha => ?_⟩
  · rw [hj c₀ hc a ha]
    exact hz c₀ hc.isAtom a ha
  · rw [hj c₀ hc a ha]
    exact hsL c₀ hc.isAtom a ha _ (Classical.choose_spec (hP c₀ hc a ha).1)
  · rw [hj c₀ hc a ha]
    exact hsR c₀ hc.isAtom a ha _ (Classical.choose_spec (hP c₀ hc a ha).2)
  · rw [hj c₀ hc a ha]
    exact Classical.choose_spec (hP c₀ hc a ha).1
  · rw [hj c₀ hc a ha]
    exact Classical.choose_spec (hP c₀ hc a ha).2

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The data of the host of the cell -/

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib_2

variable {Y Np R' X E}

open scoped Notation.hflI

include Np in
/-- **The supports of the pieces of the host of the cell at chosen vacua** (`PieceSupports`). -/
def CellBentData.PieceSupports (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V) : Prop :=
  kapp% (@RNatCell.PieceSupports) q P R₀ D period (inferInstance : NeZero period) pair S N Np Cd k' R' X E I.cw
    I.laws I.fl I.hH I.bp I.ξ (hflI) vsel

include Np in
/-- **The per-piece position law at the host of the cell at chosen vacua** (`PiecePosLaws`). -/
def CellBentData.PiecePosLaws (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V) : Prop :=
  kapp% (@RNatCell.PiecePosLaws) q P R₀ D period (inferInstance : NeZero period) pair S N Np Cd k' R' X E I.cw I.laws
    I.fl I.hH I.bp I.ξ (hflI) vsel

/-- **The positions of the points at the host of the cell from the supports and the per-piece position law** at the
vacua of the pieces (`CellBentData.vsel`). -/
theorem CellBentData.piecePositions_of_parts (I : CellBentData Y Np R' X E)
    (hS : I.PieceSupports I.vsel) (hP : I.PiecePosLaws I.vsel) : I.PiecePositions := by
  kernel_exact (kapp% (@RNatCell.piecePositions_of_parts) q P R₀ D period (inferInstance : NeZero period) pair S
    (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) N Np
    Cd k' R' X E I.cw I.laws I.fl I.hH I.bp I.ξ (hflI) I.vsel hS hP)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
