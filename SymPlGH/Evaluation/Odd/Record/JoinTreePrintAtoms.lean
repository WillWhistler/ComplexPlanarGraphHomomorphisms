module

public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAt
public import SymPlGH.Evaluation.Odd.Record.PhaseWireCut

/-!
# The printer of the tree of intervals at an atom of the whole lifts

See Section 15.

At the family of the atoms of the whole lifts below a central idempotent (`RecordDatum.WholeLifts.atomFamily`), with
the phase action of the whole lifts (`RecordDatum.WholeLifts.phaseAction`) and its opened action of moving wires
(`RecordDatum.WholeLifts.phaseWire`), every member reads every piece, so the printer of the tree of intervals of the
tree state proves `JoinTreePrinter` at every atom (`PhaseWire.joinTreePrinter_atomFamily`), from the laws of the phase
action, of the family and of the opened action with its cut law, and the action laws at the atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open RecordDatum.WholeLifts (AtomsBelow ClosedBelow AtomTransport atomFamily phaseAction phaseWire phaseAction_laws
  atomFamily_laws phaseWire_laws phaseWire_cutLaws_cut)

/-- **The printer of the tree of intervals at an atom of the whole lifts** (Section 15): the
charts being those of the readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers,
the atoms below `c₀` read every piece, and the opened action of the whole lifts satisfies its laws and the cut law over
the family of the atoms, so `joinTreePrinter_of_family_read` applies at every atom `i₀`, given the action laws at the
atoms (`RecordDatum.WholeLifts.atomMember_actionLaws`). -/
theorem joinTreePrinter_atomFamily {W : R.WholeLifts laws} {V : VerShared R laws}
    {rd₀ : R.PieceReaders V.base} {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split)
    (hclose : ClosedBelow W rd₀ c₀) (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1)
    (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws) (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch)
    (hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws) {M : ℕ}
    (eι : AtomsBelow W c₀ ≃ Fin M) (i₀ : AtomsBelow W c₀) (P : PhaseRecipe R laws) {dc : ℕ}
    (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).Realizes P
      (R.recordTreeEncodingV laws P pc hpc R.slotAct))
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : PhaseComp.JoinTreePrinter Rl blockIdem :=
  joinTreePrinter_of_family_read (phaseWire V Ch c₀) (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) eι
    i₀ (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
    (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
    (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
    hAL (fun _ _ => trivial) P pc hpc Rl blockIdem

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
