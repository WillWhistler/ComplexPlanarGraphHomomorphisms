module

public import SymPlGH.Even.Direct.Cut.CutGraphCarriedEnds

/-!
# The cut graph of a terminal state is correct

Lemma 14.23, the position theorem in the form of the cut graph.

At a terminal state with the facts its starting nodes read (`BaseFacts`), passages without cycles and their frames of
smaller rank, the cut graph of the decorated replay of its terminal datum is correct (`cutGraphCorrect_terminal`): the
partners keep the ends and are involutions and every end is linked to exactly one starting end (the partners and the
starts of the cut graph); the equations have a solution at every leaf assignment in every group, the values read off the
starting nodes (`pathSol_final`); every solution agrees with it on the ends (`pathSol_unique`); and the reads name ends
of the state (`keyRead_ends`, `inputRead_ends`, `carried_ends_finalKt`), so every solution, in every group, has at every
key and input the slots, and at every carried position the member, that the final nodes of the elimination read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The cut graph of a terminal state is correct** (Lemma 14.34): at a terminal
state with the facts its starting nodes read, passages without cycles and leaving frames of smaller rank. -/
theorem cutGraphCorrect_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hT : TerminalState T p) (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p)
    (hac : PassagesAcyclic NT (fun _ => terminalDatum listOne tsrc rail NT p) p) :
    CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p := by
  have hF := hB.segs
  have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
  have hR := readSymm_terminal (NT := NT) (rail := rail) hF
  have hS := cutStartFacts_terminal hF hB.coupons hB.opp hB.ports hB.once hac
  have hends : ∀ e ∈ endsOf (fun _ => false) p, ∀ e',
      aPartner listOne tsrc rail p e = some e' ∨ bPartner NT (termDeco NT listOne tsrc rail p) listOne tsrc p e = some
          e' →
        e' ∈ endsOf (fun _ => false) p :=
    fun _ he _ h => partner_mem_endsOf NT _ hPF (railFacts_false listOne tsrc p) hR he h
  have hinvA : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      aPartner listOne tsrc rail p e' = some e := fun _ _ _ h => aPartner_inv h
  have hinvB : ∀ e ∈ endsOf (fun _ => false) p, ∀ e',
      bPartner NT (termDeco NT listOne tsrc rail p) listOne tsrc p e = some e' →
        bPartner NT (termDeco NT listOne tsrc rail p) listOne tsrc p e' = some e :=
    fun _ he _ h => bPartner_inv NT _ hPF (railFacts_false listOne tsrc p) hR he h
  have hstarts := cutStart_existsUnique hS
  have huniq : ∀ {G : Type} [Group G] (leaf : ℕ → G) (v w : CEnd → CutValG G),
      PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf v →
      PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf w →
      ∀ e ∈ endsOf (fun _ => false) p, v e = w e := fun leaf v w hv hw =>
    pathSol_unique X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf hends hinvA hinvB
      (fun e he => by
        obtain ⟨s, hs, hcs, hl, -⟩ := hstarts e he
        exact ⟨s, hs, hcs, hl⟩) hv hw
  refine
    { ends := hends
      inv_a := hinvA
      inv_b := hinvB
      starts := hstarts
      sol := fun leaf => ?_
      keySlots := fun leaf v hv off σ hσ dv => ?_
      carried := fun leaf v hv => ?_
      inputSlots := fun leaf v hv off σ hσ dv => ?_
      reads := ⟨fun off e d g h => ?_, carried_ends_finalKt X NT T carries tableSrc stripL hpos transportLabel coreOf
        chartL listOne tsrc rail p hB⟩ }
  · obtain ⟨w, hw, -, -⟩ := pathSol_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc
      rail p leaf hB hT hpass
    exact ⟨w, hw⟩
  · obtain ⟨w, hw, hsim, -⟩ := pathSol_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
      tsrc rail p leaf hB hT hpass
    rw [keys_final hsim off σ hσ dv]
    exact flatMap_readSlot_congr leaf fun e d g he => (huniq leaf v w hv hw e
      (keyRead_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB off e d g
        he)).symm
  · obtain ⟨w, hw, hsim, -⟩ := pathSol_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
      tsrc rail p leaf hB hT hpass
    rw [carried_final hsim]
    refine List.map_congr_left fun c hc => memberEval_congr leaf c.1 fun e he => (huniq leaf v w hv hw e ?_).symm
    exact carried_ends_finalKt X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      c hc e he
  · obtain ⟨w, hw, hsim, hK⟩ := pathSol_final X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
      tsrc rail p leaf hB hT hpass
    rw [inputs_final hsim hK.2 off σ hσ dv]
    exact flatMap_readSlot_congr leaf fun e d g he => (huniq leaf v w hv hw e
      (inputRead_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB off e d g
        he)).symm
  · rcases List.mem_append.mp h with h | h
    · exact keyRead_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB off e
        d g h
    · exact inputRead_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB off
        e d g h

end Terminal

end CutGraph

end SymPlGH.Record.Direct
