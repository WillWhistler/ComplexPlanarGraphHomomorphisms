module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberTablesNeutralAt
public import SymPlGH.Evaluation.Odd.Record.PhysElemLawsAtomAt
public import SymPlGH.Evaluation.Odd.Record.NeutralFoldAtomAt
public import SymPlGH.Evaluation.Odd.Record.PathAdj
public import SymPlGH.Evaluation.Odd.Record.OpenEndPath

/-!
# The tables of the cut members at an atom of the whole lifts, assembled

See Section 15.

At every atom of the whole lifts, on the letter elements for the enumeration of the outgoing frames, the neutral comb
over the opened neutral representations and the physical comb of the static data `combStaticAt` with the actions and
the passage coefficients of the letter elements have their element laws and the programs of their folds
(`WholeLifts.exists_combFoldPN_run_atomFamily`, `WholeLifts.exists_combFoldPAt_run_atomFamily`,
`WholeLifts.elemLaws_atomFamily`). The action laws at the atoms (`WholeLifts.atomMember_actionLaws`) hold from the laws
of the whole lifts, of the charts and of the readers at standard bends: a live reader at an atom lies under the left
support of its piece (`WholeLifts.LocalCharts.prod_leftSupp_of_reach`), the product of two bimodule states acts as the
composite of their actions (`WholeLifts.act_stateMul_of_olin`), and the state read with the conjugate-transposed
operator acts as the adjoint (`WholeLifts.act_adj`). So `CutMemberTables` holds at every atom for every list of
coloured generators (`PhaseWire.cutMemberTables_atomFamily_whole`), given the trace law of the range projections of
the whole types at standard bends and nonempty neutral words of the pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open RecordDatum.WholeLifts (AtomsBelow ClosedBelow AtomTransport atomFamily phaseAction phaseWire phaseAction_laws
  atomFamily_laws phaseWire_laws phaseWire_cutLaws_cut atomMember_actionLaws obimod_cutReaders cutReaders_idem
  cutReaders_adj)

/-- **The tables of the cut members at an atom of the whole lifts** (Section 15): at every atom
`i₀` below the corner `c₀`, the charts being those of the readers cut by `c₀`, `CutMemberTables` holds for every list
of coloured generators, from the laws of the whole lifts, of the charts and of the readers, the transport laws,
standard bends, the trace law of the range projections of the whole types and nonempty neutral words of the pieces:
the action laws at the atoms hold by these laws, and the neutral comb and the physical comb on the letter elements for
the enumeration of the outgoing frames have their element laws and the programs of their folds. -/
theorem cutMemberTables_atomFamily_whole {W : R.WholeLifts laws} {V : VerShared R laws}
    {rd₀ : R.PieceReaders V.base} {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split)
    (hclose : ClosedBelow W rd₀ c₀) (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1)
    (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws) (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch) {M : ℕ} (eι : AtomsBelow W c₀ ≃ Fin M) (i₀ : AtomsBelow W c₀)
    (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).Realizes P
      (R.recordTreeEncodingV laws P pc hpc R.slotAct))
    (gens : List (((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool))
    (hb : R.StandardBends)
    (hTr : ∀ (t : W.T) {p : R.Reg → L.K}, R.IsCentral p → R.prod p (W.inc t) = p →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p))
    (hnw : ∀ b, (phaseAction V Ch c₀).nw [b] ≠ []) :
    PhaseComp.CutMemberTables Rl
      (fun U cls D => PhaseComp.cutMembers ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) gens bs U cls
        D) := by
  have hrb₀ : ∀ a, R.OBimod laws (rd₀ a) := fun a => by rw [hrd a]; exact obimod_cutReaders hc₀ hrb a
  have hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a := fun a => by
    rw [hrd a]; exact cutReaders_idem hc₀ hc₀i hrb hri a
  have hra₀ : ∀ a, oadj laws (rd₀ a) = rd₀ a := fun a => by rw [hrd a]; exact cutReaders_adj hc₀ hrb hc₀s hra a
  have hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none →
      R.prod e.1 (Ch.leftSupp a) = e.1 := fun a e hne => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    exact RecordDatum.WholeLifts.LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrb₀ hk
  have hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws := fun i =>
    atomMember_actionLaws V Ch c₀ hW hsplit i.1 i.2 (ρ i) (hρ i) hC hrd hR hrb hri hra snake hb hc₀ hc₀i
      hc₀s hpass hlsupp hreach
      (fun U _ _ hx hy => RecordDatum.WholeLifts.act_stateMul_of_olin hW hC U hx.2.2 hy.2.2)
      (fun U _ _ X hx hy hxX hyX => RecordDatum.WholeLifts.act_adj hW hC hR hrb₀ hri₀ hra₀ snake hlsupp hreach
        (hρ i) U X hx hy hxX hyX)
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  have hxs := fun b g => PhaseAction.isOE_letterElAt (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) hA b g
  obtain ⟨KN, hKN⟩ := RecordDatum.WholeLifts.exists_combFoldPN_run_atomFamily hW hsplit hclose ρ hρ hC hrd hrb hri
    snake hc₀ hc₀i hc₀s hpass hb hTr hnw i₀ V.colourCode V.colourCode_injective
    (PhaseAction.letterElCountAt_pos (phaseAction V Ch c₀) _) _ hxs
  obtain ⟨K, hK⟩ := RecordDatum.WholeLifts.exists_combFoldPAt_run_atomFamily hW hsplit hclose ρ hρ hC hrd hR hrb hri
    hra snake hc₀ hc₀i hc₀s hpass hreach hT hAL eι i₀ V.colourCode V.colourCode_injective
    (PhaseAction.letterElCountAt_pos (phaseAction V Ch c₀) _)
    ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
      (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)))
  exact cutMemberTables_atomFamily_neutral hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass
    hreach hT hAL eι i₀ P pc hpc Rl gens bs
    (StN := PhaseComp.combStaticN (PhaseComp.nWire ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
      (PhaseComp.nWireR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
      (PhaseComp.nXs ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)
        ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
          (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
      (PhaseComp.nPi ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)
        ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
          (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
      hA (PhaseComp.nWire_laws hA) (PhaseComp.nWireR_lawsR hA) (PhaseComp.neutralRep_laws hA) hnw V.colourCode
      V.colourCode_injective) rfl rfl (fun _ _ => rfl) (fun a cl k Dn Λ => hKN a cl k Dn Λ) (K := K) hK
    (RecordDatum.WholeLifts.elemLaws_atomFamily hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass
      hreach hT hAL i₀)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
