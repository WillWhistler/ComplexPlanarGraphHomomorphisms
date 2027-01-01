module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseLetters

/-!
# The final nodes of a terminal state read the values

See Section 12.

At a terminal state the ports read their runs in one direction at the two ends of a ribbon (`portsOK_terminal`), and
the paired runs at every cap of the elimination agree (`agreeAllR_terminal`: the nodes are ranked by the passages of
their strands). So the final nodes of the three runs read the values read off the starting nodes
(`simAt_final_terminal`): the oracle and the tracking elimination have one list of keys (`keys_fst_terminal`) and one
list of carried positions (`carried_snd_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- **The two ends of a ribbon read its runs in one direction** at a terminal state: one letter per segment, the reads
and the entering flags of the two ends opposite. -/
theorem portsOK_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    PortsOK NT (termDeco NT listOne tsrc rail p) p where
  unit := len_portSegs_terminal
  sym := by
    intro q vk hq i hi
    obtain ⟨u, k⟩ := vk
    obtain ⟨hu, hk, rfl⟩ := portVertex_spec hq
    exact readSymm_terminal hB.segs u hu k hk i hi
  ent := by
    intro q vk hq i hi
    obtain ⟨u, k⟩ := vk
    obtain ⟨hu, hk, rfl⟩ := portVertex_spec hq
    have hlen : ((termDeco NT listOne tsrc rail p).segsOf p (portOf p u k).1).length = portLen p (portOf p u k) := by
      rw [← length_portSegs_terminal' (NT := NT) (rail := rail) hB.segs (port_mem_ribbons hB.segs hu hk),
        ReplayDeco.length_portSegs]
      simp [ReplayDeco.segsOf, segPairs]
    have h := (termDeco NT listOne tsrc rail p).entOf_dual p (portOf p u k).1 (!(portOf p u k).2) i
      (by rw [hlen]; exact hi)
    rw [hlen, Bool.not_not] at h
    exact h

/-- **The paired runs at every cap of the elimination of a terminal state agree** (Lemma 14.34): the nodes
are ranked by the passages of their strands, the flags of the two ends of every segment opposite and their ranks
equal. -/
theorem agreeAllR_terminal (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) :
    AgreeAllR ((termDeco NT listOne tsrc rail p).segsOf p) ((termDeco NT listOne tsrc rail p).progOf p).length
      ((termDeco NT listOne tsrc rail p).addrOf p) ((termDeco NT listOne tsrc rail p).entOf p)
      (((termDeco NT listOne tsrc rail p).resetFlags NT) p) p.1.ribbonNames.length
      ((initC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).map projW) G := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  rw [initC_projW]
  have lens : ∀ v ∈ p.1.2.2, List.Forall₂ (fun q ms => ms.length = (Dd.segsOf p q.1).length) v.2
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p v) := fun v _ =>
    (lens_portsDeco NT Dd p v).imp fun {q ms} hq => by
      rw [hq, ReplayDeco.length_portSegs]
      simp [ReplayDeco.segsOf, segPairs]
  have hrank := nodes_rank_deco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) Dd.segsOf Dd.entOf Dd.rrOf p
    (fun _ => rfl) (fun _ => rfl) hpass
  refine agreeAll_of_rank (Dd.entOf p) (Dd.resetFlags NT p) (fun g => rankFrom
    (runCount (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) p)
    (fun v j => (runRanks (Dd.rrOf p) (Dd.segsOf p) v.2).getD j 0) 0 p.1.2.2 g) (Dd.rrOf p) (Dd.segsOf p)
    (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf_dual p) (Dd.rrOf_dual p) (Dd.length_entOf p) _ _ ?_ G
  refine (nInv_nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
    (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoTurnsOf X NT Dd hpos transportLabel coreOf
        rail)
    (decoCarriedOf X NT T Dd) (Dd.entOf p) (Dd.resetFlags NT p) (Dd.rrOf p) (Dd.segsOf p) p
    (fun v j => (runRanks (Dd.rrOf p) (Dd.segsOf p) v.2).getD j 0) 0 p.1.2.2 fun v hv => ?_).1
  have lv := lens v hv
  obtain ⟨rk, bd⟩ := nodeRank_rankInv (Dd.entOf p) (Dd.rrOf p) (Dd.segsOf p) (Dd.resetFlags NT p)
    (x := nodeW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoTurnsOf X NT Dd hpos transportLabel coreOf
          rail)
      (decoCarriedOf X NT T Dd) p v) lv (hrank v hv)
  have hcnt : runTotal (Dd.segsOf p) v.2 = runCount (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) p
      v :=
    sum_lens (Dd.segsOf p) lv
  exact ⟨lv, rk, fun ms hms m hm f hf => hcnt ▸ bd ms hms m hm f hf⟩

/-- **The final nodes of a terminal state read the values read off its starting nodes** (Section 12):
the values carry the letters of the ports, and the final nodes of the oracle, the inputs and the tracking elimination
read them at the unit frames. -/
theorem simAt_final_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) :
    ∃ w, PortLetters (termDeco NT listOne tsrc rail p) p w ∧
      SimAt X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p leaf w
        ((runC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).flatMap Prod.fst)
        (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)
        (inputsW X NT T (termDeco NT listOne tsrc rail p) transportLabel p)
        (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) 0 (fun _ => 1) ∧
      KeysOK (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) :=
  simAt_final X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p leaf
    (PortLetters (termDeco NT listOne tsrc rail p) p) (fun _ h => h)
    (portsOK_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB)
    (nodesOK_initC X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hB.ports)
    (agreeAllR_terminal X NT T hpos transportLabel coreOf listOne tsrc rail p hpass)
    (simNodes_initC X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p leaf _ hB
      fun Zf => portLetters_wOf X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
        leaf Zf hB)

/-- **The oracle and the tracking elimination of a terminal state have one list of keys.** -/
theorem keys_fst_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) :
    (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst := by
  obtain ⟨_, -, h, -⟩ := simAt_final_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p (fun _ => (1 : R.Perms)) hB hpass
  exact keys_fst_final h

/-- **The oracle and the tracking elimination of a terminal state have one list of carried positions.** -/
theorem carried_snd_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) :
    (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.2.map Prod.snd =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.2.1.map Prod.snd := by
  obtain ⟨_, -, h, -⟩ := simAt_final_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p (fun _ => (1 : R.Perms)) hB hpass
  exact carried_snd_final h

end Final

end CutGraph

end SymPlGH.Record.Direct
