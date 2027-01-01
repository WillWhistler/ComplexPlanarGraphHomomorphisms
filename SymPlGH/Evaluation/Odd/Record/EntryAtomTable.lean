module

public import SymPlGH.Evaluation.Odd.Record.EntryAtomCorner
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The inputs of a top label at an atom from a corner passing the readers and a table of stored blocks

Section 15, Lemmas 15.17, 15.23 and 15.24, Theorem 15.20.

At a corner `c` passing the readers of shared data, with lawful charts of the readers cut by it, the atoms below it
closed under the paths of the cut readers, a physical frame with its closure, top wiring and finitely many rays, and a
table of stored blocks over the charts whose readings at the atoms below `c` are lawful and of the parity of the shared
data, with the block densities at those atoms on a domain, every atom `e` below `c` has the inputs of every top label
`g` reading the block at `e` after `α_g⁻¹` (`WholeLifts.nonempty_labelInputs_of_table`): the phase data with of
`WholeLifts.exists_atomPhaseData_table` and the inputs of Lemma 15.24 of
`WholeLifts.nonempty_atomStepInputs_family`, both at the corner `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The inputs of a top label at an atom below a corner passing the readers, from a table of stored blocks**
(Lemmas 15.17, 15.23 and 15.24, Theorem 15.20): at a corner passing the readers of
the shared data with the atoms below it closed under the paths of the cut readers, the transport laws of its charts,
the trace law of the range projections, nonempty words of the types, the standard bends, and a table of stored blocks
over its charts, lawful at the atoms below it, with block coefficients among those of the shared data, algebraic, and
the block densities at the atoms below it on a domain; for an atom `e` below the corner and a label `g` reading the
block at `e` after `α_g⁻¹`. -/
theorem nonempty_labelInputs_of_table [Fintype W.Atom] (hW : W.Laws) (hsplit : W.Split) {S : VerShared R laws}
    (K : W.PassingCorner S) (hclose : ClosedBelow W K.rd K.c) (hT : AtomTransport S K.Ch)
    (hTr : ∀ (t : W.T) {q : R.Reg → L.K}, R.IsCentral q → R.prod q (W.inc t) = q →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R q (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul q))
    (hnw : ∀ b, (phaseAction S K.Ch K.c).nw [b] ≠ []) (snake : R.Snake) (hb : R.StandardBends)
    (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a ∧ R.star a = a)
    {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {PF : PhysicalFrame R q}
    (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {p' : ℕ} {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}
    {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch')
    {ρT : ∀ e : W.Atom, W.AtomReading K.Ch.ty S.spin S.parity e} {bound : ℕ} {F : W.Atom → Prop}
    (T : W.StoredTable CL X K.Ch S.spin (fun _ => S.parity) ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (hFb : ∀ e : W.Atom, R.prod e.1 K.c = e.1 → F e)
    (hTS : ∀ b, ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l) (ha : S.BlockCoeffAlgebraic)
    {dom : ShapedInput R → Prop}
    (hden : ∀ (e : W.Atom) (he : R.prod e.1 K.c = e.1),
      AtomDensityData S K.Ch K.c hW hsplit e he (ρT e) (hρT e (hFb e he)) (T.genDataAt e) dom (T.AtBlock e))
    {d : ℕ} (code : R.Perms ↪ Fin d) (e : W.Atom) (he : R.prod e.1 K.c = e.1) (g : R.Perms)
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1) :
    Nonempty (LabelInputs hW hsplit e code g dom) := by
  obtain ⟨Pg, Rl, piece, h1, h2, h3, h4, h5⟩ := exists_atomPhaseData_table C top finite hX hA hW hsplit T hρT e he
    (hFb e he) (fun b _ => hTS b) ha (hden e he) (fun x => R.topLabel x.tree x.treeLabels = g) code
  let ρ : ∀ i : AtomsBelow W K.c, W.AtomReading K.Ch.ty S.spin S.parity i.1 := fun i => ρT i.1
  have hρ : ∀ i, (ρ i).Laws := fun i => hρT i.1 (hFb i.1 i.2)
  have hQ := nonempty_atomStepInputs_family hW hsplit hclose ρ hρ K.hCh K.hrd K.hR snake hb K.hc K.hci K.hcs K.hpass
    K.hreach hT hTr hnw hmin ⟨e, he⟩ code Rl g h3 (fun x hg hr hd ht => h5 x hg hr (congrFun h1 x ▸ hd) ht) hread
  exact ⟨⟨S, K, he, ρT e, hρT e (hFb e he), Pg, h1, h2, h3, Rl, piece, h4, hQ.some⟩⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
