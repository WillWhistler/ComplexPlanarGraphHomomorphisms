module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseInputs
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberFacts
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness

/-!
# The inputs of Lemma 15.24 at the member of an atom from the laws of the member

See Section 15.

At the member of an atom of the whole lifts, with the laws of the action and of the member, a realization of the tree
format, block idempotents of the atom read after `α_g⁻¹` as `1`, inputs of the realization containing the gated read
inputs of the domain of top label `g`, the printer of the tree of intervals, the tables of the cut members, the vector
table of the cap system and the trace comparison on the live words whose readers the atom does not cut to zero, the
inputs of Lemma 15.24 at `g` hold
(`WholeLifts.nonempty_atomStepInputs`): the cut members are those of a spanning family at the colour alphabet
(`PhaseComp.colourSpanningIn`, `PhaseComp.cutMemberFacts`), the compression given the tuples comes from the printer and
the tables (`PhaseComp.cornerTablesFromTuples_of_laws`), and the physical identities from the laws
(`PhaseComp.physicalPhaseAt_of_laws`), the projection onto the selected pieces fixing a read tree state cut by the atom
(`VerShared.treeSelects_readAll_at`).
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

variable (S Ch c₀) in
/-- **The inputs of Lemma 15.24 at the member of an atom from the laws of the member** (Section 15):
from the laws of the action and of the member, block idempotents of the atom, the inputs of the
realization at the gated read inputs of the domain of top label `g`, the printer of the tree of intervals, the tables
of the cut members of every family, the vector table of the cap system, the trace comparison on the live words whose
readers the atom does not cut to zero, and the reading of the atom after `α_g⁻¹`. -/
theorem nonempty_atomStepInputs (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) {P : PhaseRecipe R laws} {d : ℕ}
    (code : R.Perms ↪ Fin d)
    (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
      (R.recordTreeEncodingV laws P code code.injective R.slotAct)) (g : R.Perms)
    (hA : (phaseAction S Ch c₀).Laws) (hAL : (atomMember S Ch c₀ hW hsplit e he ρ hρ).ActionLaws)
    (hconj2 : ∀ c, P.conj' (P.conj' c) = c) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K)
    (hb : PhaseMember.BlockIdems e.1 blockIdem)
    (hin : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g → Rl.inputs x)
    (hp : PhaseComp.JoinTreePrinter Rl blockIdem)
    (hm : ∀ gens : List ((atomMember S Ch c₀ hW hsplit e he ρ hρ).ColouredGen S.Colour S.colourLetter),
      PhaseComp.CutMemberTables Rl fun U cls D =>
        PhaseComp.cutMembers _ gens (Finset.univ : Finset (S.Colour → Bool)).toList U cls D)
    (hc : PhaseComp.CapSystemTables Rl)
    (htr : ∀ U : List (Fin S.pieces), (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ocut R e.1 (readerWord laws S.reader U) ≠ 0 → ∀ z : R.Reg → L.K, R.IsCentral z →
      ∀ y₁ ∈ (atomMember S Ch c₀ hW hsplit e he ρ hρ).actual [] U,
      ∀ y₂ ∈ (atomMember S Ch c₀ hW hsplit e he ρ hρ).actual [] U,
        Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws ((phaseAction S Ch c₀).act U y₁))
          (ocut R z ((phaseAction S Ch c₀).act U y₂)))) =
        Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws y₁) y₂))))
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1) :
    Nonempty (AtomStepInputs S Ch c₀ hW hsplit e he ρ hρ code Rl g) := by
  obtain ⟨gens, hsp⟩ := (atomMember S Ch c₀ hW hsplit e he ρ hρ).colourSpanningIn Rl.realization
  obtain ⟨hchk, hmemF, hcutF, hspanF, hfixF, hωmulF⟩ := PhaseComp.cutMemberFacts Rl gens hsp
  refine ⟨⟨_, a', blockIdem, hb, hin,
    PhaseComp.cornerTablesFromTuples_of_laws hA hAL Rl gens hsp blockIdem hb.central hp (hm gens) hc,
    hchk, hmemF, hcutF, hspanF, hfixF, hωmulF, fun x hx hr htop hl hR sx sy Dst hD hdx => ?_⟩⟩
  have hinx := hin x hx hr hdx htop
  obtain ⟨t₀, ht₀, hxt⟩ := hr
  have hsel := S.treeSelects_readAll_at Rl.selAt Rl.selAt_slot e.2.1.1 e.2.2.2.1 (Rl.pieceWord x)
    (Rl.pieceWord_base x hdx) ht₀ x.tree hxt x.treeLabels (Rl.pieceWord_sel x hdx)
  exact PhaseComp.physicalPhaseAt_of_laws hA hAL Rl gens hsp blockIdem hb hconj2 x hx hinx hl hR sx sy Dst hD
    (by rw [htop]; exact hread) hsel (htr _ hl hR)

variable (S Ch c₀) in
/-- **The trace comparison at the member of an atom** (Lemma 15.24, standard bends): on a word of pieces whose
readers the atom does not cut to zero, the charts being those of the readers cut by the corner `c₀`, the path of the
word is live from the atom (`ocut_readerWord_eq_zero_iff`), so the trace of `act(y₁)^* (z act(y₂))` is the trace of
`z (y₁^* y₂)` for actual states `y₁`, `y₂` and a central `z` (`trace_act_adj_ocut_act_at`). -/
theorem atomMember_trace [Fintype W.Atom] (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (hCh : Ch.Laws) (snake : R.Snake)
    (hb : R.StandardBends) (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀)
    (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (U : List (Fin S.pieces)) (hU : ocut R e.1 (readerWord laws S.reader U) ≠ 0) {z : R.Reg → L.K}
    (hz : R.IsCentral z) : ∀ y₁ ∈ (atomMember S Ch c₀ hW hsplit e he ρ hρ).actual [] U,
      ∀ y₂ ∈ (atomMember S Ch c₀ hW hsplit e he ρ hρ).actual [] U,
        Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws ((phaseAction S Ch c₀).act U y₁))
          (ocut R z ((phaseAction S Ch c₀).act U y₂)))) =
        Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws y₁) y₂))) := by
  obtain rfl : rd₀ = cutReaders R c₀ S.reader := funext hrd
  have hrb₀ := obimod_cutReaders hc₀ S.obimod_reader
  have hri₀ := cutReaders_idem hc₀ hc₀i S.obimod_reader S.reader_idem
  have hra₀ := cutReaders_adj hc₀ S.obimod_reader hc₀s S.oadj_reader
  have hU' : ocut R e.1 (readerWord laws (cutReaders R c₀ S.reader) U) ≠ 0 := by
    rwa [ocut_readerWord_cutReaders hc₀ hc₀i S.obimod_reader hpass he]
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp
    (fun h => hU' ((ocut_readerWord_eq_zero_iff hCh hW snake hR hrb₀ hri₀ hra₀ hreach e U).2 h))
  have hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach (cutReaders R c₀ S.reader) a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1 := fun a e hne => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    exact LocalCharts.prod_leftSupp_of_reach hCh hW snake hR hrb₀ hk
  intro y₁ hy₁ y₂ hy₂
  exact trace_act_adj_ocut_act_at hW hCh hrb₀ snake hri₀ hlsupp hb hz U hk hy₁ hy₂

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
