module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPiecePositionsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDiagSupport
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The supports of the selected pieces at the cell (Lemma 15.17)

Lemma 15.17 (every atom below an incidence).

At a lawful wire cell with a whole type and every atom of the scalars below an incidence, the supports of the pieces
hold at every choice of the vacua (`RNatCell.pieceSupports_of_below`): at each atom take an incidence above it; every
position at
which the cut units of the blocks act diagonally on a live selected piece fixes the piece through the unit of its
block, so its support lies above the atom (`RecordDatum.RecordVacua.prod_s_of_diag_left`,
`RecordDatum.RecordVacua.prod_s_of_diag_right`). At the host of the cell the supports of the copies of the centre sum to
a nonzero multiple of the unit, so the copies are not empty and every atom lies below the incidence of a diagonal type
(`RNatCell.CellBentData.pieceSupports`); hence the supports of the pieces at the cell's own codes
(`rnatBentPieceSupports`).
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
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC


set_option maxHeartbeats 400000 in
/-- **The supports of the pieces from a whole type and the incidences above the atoms** (Lemma 15.17):
at a lawful wire cell with a whole type, when every atom of the scalars passing the embedded letters lies below an
incidence, the supports of the pieces hold. -/
theorem pieceSupports_of_below (Cw : WireCell (lawsb)) (hC : Cw.Laws) (Fl : Cw.vacua.FusedLetters)
    (hH : Cw.host = HW) (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (hWT : Nonempty Cw.vacua.WT) (hbelow : ∀ c₀, AtC c₀ → ∃ d : Cw.Inc, (Rb).prod c₀ (Cw.z d) = c₀)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V) :
    PieceSupports Np R' X E Cw hC Fl hH bp ξ hfl vsel := by
  classical
  obtain ⟨t₀⟩ := hWT
  let sel : ((Rb).Reg → (Ib).L.K) → Cw.Inc := fun c₀ =>
    if h : AtC c₀ then Classical.choose (hbelow c₀ h) else t₀.2.2.2
  have hsel : ∀ c₀ (hc : AtC c₀), (Rb).prod c₀ (Cw.z (sel c₀)) = c₀ := fun c₀ hc => by
    have e : sel c₀ = Classical.choose (hbelow c₀ hc) := dite_eq_left hc
    rw [e]
    exact Classical.choose_spec (hbelow c₀ hc)
  have hφ := fun a => RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := Fl) (d := dW) hfl a
  have hφi := fun a => RecordDatum.RecordVacua.FusedLetters.pieceφ_iso (F := Fl) (d := dW) hfl a
  have hrd := fun a => RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a
  have hP := fun v k => RecordDatum.RecordVacua.mem_scalarLetterAlgebra_s (X := Cw.vacua)
    (WireCell.lifts_laws hC) (Set.range wemb) v k
  refine ⟨⟨t₀⟩, fun c₀ _ => sel c₀, fun c₀ hc a _ => hsel c₀ hc,
    fun c₀ hc a ha pv hd => ?_, fun c₀ hc a ha pv hd => ?_⟩
  · have hdiag := hd pv
    rw [ite_eq_left rfl] at hdiag
    have h := RecordDatum.RecordVacua.prod_s_of_diag_left (X := Cw.vacua) hc (vsel c₀ a) pv (hP _ pv) (hφ a)
      (hφi a) (hrd a) ha _ hdiag
    exact h
  · have hdiag := hd pv
    rw [ite_eq_left rfl] at hdiag
    have h := RecordDatum.RecordVacua.prod_s_of_diag_right (X := Cw.vacua) hc (vsel c₀ a) pv (hP _ pv) (hφ a)
      (hφi a) (hrd a) ha _ hdiag
    exact h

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

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib_2 Notation.Wb_2 Notation.hWb_2 Notation.lawsb_6

variable {Y Np R' X E}

/-- **The copies of the centre of the data of the host of the cell are not empty**: their supports sum to a nonzero
multiple of the unit, which is nonzero. -/
theorem CellBentData.nonempty_ι (I : CellBentData Y Np R' X E) : Nonempty I.ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨lam, hlam, hsum⟩ := I.hs
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact RecordDatum.unit_ne_zero_of_laws (lawsb) ((smul_eq_zero.mp hsum.symm).resolve_left hlam)

set_option maxHeartbeats 1800000 in
/-- **The supports of the pieces of the host of the cell** (Section 15), at every choice of
the vacua: the diagonal type of the base pair at a copy of the centre is a whole type, and every atom lies below the
unit incidence. -/
theorem CellBentData.pieceSupports (I : CellBentData Y Np R' X E)
    (vsel : ((X.bendWireDatum (Eb) false).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V) :
    I.PieceSupports vsel := by
  obtain ⟨i⟩ := I.nonempty_ι
  refine pieceSupports_of_below Np R' X E I.cw I.laws I.fl I.hH I.bp I.ξ _ ⟨⟨I.O.base, i, i, ()⟩⟩
    (fun c₀ hc => ⟨(), ?_⟩) vsel
  obtain ⟨t, ht⟩ := I.exists_type_below_atom hc
  exact RecordDatum.prod_eq_of_prod_prod_eq (lawsb) (I.cw.z_central t.2.2.2) (I.cw.z_idem t.2.2.2) ht

end RNatCell

end HostData

/-- **The supports of the pieces at the cell's own codes** (Section 15). -/
theorem rnatBentPieceSupports : RNatBentPieceSupports := by
  unfold RNatBentPieceSupports
  intros
  exact RNatCell.CellBentData.pieceSupports _ _

end SymPlGH.Evaluation.Odd.Record
