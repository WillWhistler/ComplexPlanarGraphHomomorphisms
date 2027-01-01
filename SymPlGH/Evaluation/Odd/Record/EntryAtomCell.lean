module

public import SymPlGH.Evaluation.Odd.Record.EntryAtomTable
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomFamilyCutInputs
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The inputs of a top label at an atom from a corner of the whole lifts of a cell of the datum with the wire adjoined

Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20.

At record inputs with wire letters, the whole lifts of a cell of the datum `R⁺` with the wire adjoined give the inputs
of `WholeLifts.nonempty_labelInputs_of_table` at a corner passing the readers (`nonempty_labelInputs_of_cell`): their
laws and the splitting of their scalars by the minimal central atoms; the transport laws between the atoms at the
readers cut by the corner (`WholeLifts.atomTransport_of_cut`); the trace law of the range projections
(`WireCell.trace_ocut_proj_of_le`) and the standard bends, from the snake and the standard bends of the datum; and the
nonempty words of the whole types.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The inputs of a top label at an atom below a corner of a cell of the datum with the wire adjoined** (Section 15,
Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): the inputs of
`WholeLifts.nonempty_labelInputs_of_table` at the whole lifts of a lawful cell, with the snake and the standard bends
of
the datum and the atoms of the datum with the wire adjoined minimal central and self-adjoint. -/
theorem nonempty_labelInputs_of_cell (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    (C : WireCell (adjoinWire_laws I.laws hW)) (hC : C.Laws) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
      (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a)
    {S : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW)} (K : (WireCell.lifts C).PassingCorner S)
    (hclose : ClosedBelow (WireCell.lifts C) K.rd K.c)
    {q : ℕ} {CL : RecordCodeLegs (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW) q}
    {X : LegGens (I.datum.adjoinWire W) q} {PF : PhysicalFrame (I.datum.adjoinWire W) q}
    (hcl : PhysicalClosure PF (adjoinWire_laws I.laws hW) CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape (I.datum.adjoinWire W).letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {p' : ℕ} {base' : Fin p' → Fin (I.datum.adjoinWire W).letters}
    {rd' : (I.datum.adjoinWire W).PieceReaders base'} {Ch' : (WireCell.lifts C).LocalCharts rd'}
    (hA : (WireCell.lifts C).Actual CL X Ch')
    {ρT : ∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading K.Ch.ty S.spin S.parity e} {bound : ℕ}
    {F : (WireCell.lifts C).Atom → Prop}
    (T : (WireCell.lifts C).StoredTable CL X K.Ch S.spin (fun _ => S.parity) ρT bound F)
    (hρT : ∀ e, F e → (ρT e).Laws)
    (hFb : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 K.c = e.1 → F e)
    (hTS : ∀ b, ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l) (ha : S.BlockCoeffAlgebraic)
    (hden : ∀ (e : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e.1 K.c = e.1),
      AtomDensityData S K.Ch K.c (WireCell.lifts_laws hC)
        ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he (ρT e) (hρT e (hFb e he))
        (T.genDataAt e) (wembLetterDom W I.laws) (T.AtBlock e))
    (e : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e.1 K.c = e.1) (g : I.datum.Perms)
    (hread : ∑ i, (I.datum.adjoinWire W).reading i * ((I.datum.adjoinWire W).slotAction g⁻¹ *ᵥ e.1) i = 1) :
    Nonempty (LabelInputs (WireCell.lifts_laws hC)
      ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e I.code g
        (wembLetterDom W I.laws)) := by
  have : Fintype (WireCell.lifts C).Atom := have := (WireCell.lifts C).finite_atom; Fintype.ofFinite _
  have hWh := WireCell.lifts_laws hC
  exact nonempty_labelInputs_of_table hWh ((WireCell.lifts C).split hWh fun a h => (hmin a h).1) K hclose
    (atomTransport_of_cut hWh K.hCh K.hR K.hrd K.hc K.hci K.hcs (adjoinWire_snake hs hW))
    (fun t _ hp hle => WireCell.trace_ocut_proj_of_le hC (adjoinWire_snake hs hW) (adjoinWire_standardBends hb hW)
      t hp hle)
    (phaseAction_nw_ne_nil K.c fun b => WireCell.lifts_word_ne_nil hC (K.Ch.ty b))
    (adjoinWire_snake hs hW) (adjoinWire_standardBends hb hW) hmin hcl top finite hX hA T hρT hFb hTS ha hden I.code
    e he g hread

end SymPlGH.Evaluation.Odd.Record
