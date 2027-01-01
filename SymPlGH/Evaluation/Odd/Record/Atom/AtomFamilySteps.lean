module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomStepInputsOf
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAtoms
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberTablesWholeAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSystemTablesOnAt
public import SymPlGH.Evaluation.Odd.Record.FamilyMembers

/-!
# The inputs of Lemma 15.24 at the members of the atoms below the corner

See Section 15.

At the member of an atom `i₀` below the corner `c₀`, the charts being those of the readers cut by `c₀`, the inputs of
Lemma 15.24 at a top label `g` hold (`WholeLifts.nonempty_atomStepInputs_family`) from the laws of the whole
lifts, of the charts and of the readers, the transport laws between the atoms, standard bends, the trace law of the
range projections of the whole types and nonempty neutral words of the pieces: the action laws at the atoms
(`atomMember_actionLaws`), the block idempotents of the atom (`PhaseMember.exists_blockIdems_atoms`), the printer of
the tree of intervals, the tables of the cut members and the vector table of the cap system at the atoms
(`PhaseWire.joinTreePrinter_atomFamily`, `PhaseWire.cutMemberTables_atomFamily_whole`,
`PhaseWire.capSystemTables_atomFamily`), and the trace comparison (`WholeLifts.atomMember_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}
  {c₀ : R.Reg → L.K}

/-- **The inputs of Lemma 15.24 at the member of an atom below the corner** (Section 15):
at an atom `i₀` below the corner, for a realization of the tree format with `v′` whose inputs contain the gated read
inputs of the domain of top label `g`, the atom read after `α_g⁻¹` as `1`. -/
theorem nonempty_atomStepInputs_family [Fintype W.Atom] (hW : W.Laws) (hsplit : W.Split)
    (hclose : ClosedBelow W rd₀ c₀) (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1)
    (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws) (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀)
    (snake : R.Snake) (hb : R.StandardBends) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport S Ch)
    (hTr : ∀ (t : W.T) {p : R.Reg → L.K}, R.IsCentral p → R.prod p (W.inc t) = p →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p))
    (hnw : ∀ b, (phaseAction S Ch c₀).nw [b] ≠ [])
    (hmin : ∀ a, R.IsAtomIdem a → R.MinimalCentral a ∧ R.star a = a)
    (i₀ : AtomsBelow W c₀) {P : PhaseRecipe R laws} {d : ℕ} (code : R.Perms ↪ Fin d)
    (Rl : ((atomFamily S Ch c₀ hW hsplit hclose ρ hρ).F i₀).Realizes P
      (R.recordTreeEncodingV laws P code code.injective R.slotAct)) (g : R.Perms)
    (hconj2 : ∀ c, P.conj' (P.conj' c) = c)
    (hin : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g → Rl.inputs x)
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ i₀.1.1) i = 1) :
    Nonempty (AtomStepInputs S Ch c₀ hW hsplit i₀.1 i₀.2 (ρ i₀) (hρ i₀) code Rl g) := by
  classical
  have hrb := S.obimod_reader
  have hri := S.reader_idem
  have hra := S.oadj_reader
  have hrb₀ : ∀ a, R.OBimod laws (rd₀ a) := fun a => by rw [hrd a]; exact obimod_cutReaders hc₀ hrb a
  have hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a := fun a => by
    rw [hrd a]; exact cutReaders_idem hc₀ hc₀i hrb hri a
  have hra₀ : ∀ a, oadj laws (rd₀ a) = rd₀ a := fun a => by rw [hrd a]; exact cutReaders_adj hc₀ hrb hc₀s hra a
  have hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1 := fun a e hne => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrb₀ hk
  have hAL : ∀ i, ((atomFamily S Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws := fun i =>
    atomMember_actionLaws S Ch c₀ hW hsplit i.1 i.2 (ρ i) (hρ i) hC hrd hR hrb hri hra snake hb hc₀ hc₀i
      hc₀s hpass hlsupp hreach
      (fun U _ _ hx hy => act_stateMul_of_olin hW hC U hx.2.2 hy.2.2)
      (fun U _ _ X hx hy hxX hyX => act_adj hW hC hR hrb₀ hri₀ hra₀ snake hlsupp hreach (hρ i) U X hx hy hxX hyX)
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  obtain ⟨_, blockIdem, hbI⟩ := PhaseMember.exists_blockIdems_atoms laws hmin ⟨i₀.1.2.1.1, i₀.1.2.2.2.1⟩ i₀.1.2.2.2.2.1
  let eι := Fintype.equivFin (AtomsBelow W c₀)
  exact nonempty_atomStepInputs S Ch c₀ hW hsplit i₀.1 i₀.2 (ρ i₀) (hρ i₀) code Rl g hA (hAL i₀) hconj2 blockIdem
    hbI hin
    (PhaseWire.joinTreePrinter_atomFamily hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass
      hreach hT hAL eι i₀ P code code.injective Rl blockIdem)
    (fun gens => PhaseWire.cutMemberTables_atomFamily_whole hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀
      hc₀i hc₀s hpass hreach hT eι i₀ P code code.injective Rl gens _ hb hTr hnw)
    (PhaseWire.capSystemTables_atomFamily hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass
      hreach hT hAL eι i₀ P code code.injective Rl)
    (fun U _ hU _ hz => atomMember_trace S Ch c₀ hW hsplit i₀.1 i₀.2 (ρ i₀) (hρ i₀) hC snake hb hrd hR hc₀ hc₀i
      hc₀s hpass hreach U hU hz)
    hread

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
