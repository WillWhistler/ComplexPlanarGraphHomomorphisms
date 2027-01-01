module

public import SymPlGH.Paper.Section14RecordNodesCertWLPPairs
public import SymPlGH.Paper.Section14RecordNodesWLPStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes

/-!
# The move for one term at an unshaded doubled leaf writes every node for consecutive items (Lemma 14.39 (b))

The move for one term at the unshaded doubled leaf at `d` of the cleared record `r₁` (`wlpStep` with the emission of
the kit, then `wlpDead`, giving `r'`) writes its program in four parts, each node for items consecutive in a round of
`r₁`, of the record with the emitted vector (`Record.wlpTrackEmit`), or of `r'`:

* the alignment of the content of the bigon rotates it by the items of its reading before `U` (`bigonPre`): an
  interval of the reading of the bigon of `r₁`;
* the emission writes the letter of the exposed wire, its dual and the letter of the other wire; the dual gives the
  readout of (B2), an item of the bigon of the record with the emitted vector;
* the last rotation of the emitted vector moves the dual of the exposed wire and the near side of `U` to the end:
  the first items of the reading of the bigon of the record with the emitted vector (`Record.wlpEmit_take`);
* the content of the face beyond (`wlpContent_nodes`): the items before the far side of `U` and that side, in the
  face beyond of `r₁` (`beyond_split`), and the new items with the items after `U`, at the end of the reading of the
  merged face of `r'`, which reads its items as `r₁` does (`Record.wlpDead_wlpItemPair`).

`wlpStep_nodeWrittenFor` states it for any list of records containing the three; `wlpStep_nodesConsecutive` gives
`Record.NodesConsecutive` from `r₁` to `r'` through the record with the emitted vector. The subdivision of the
residual configuration writes no node (`wlpSub_nodesConsecutive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- Nodes read through their children as consecutive items of a record of the list are written for them. -/
theorem nodesFrom_written {K : RecordKit} {Ls : List Record} {ws : WordProgram} {N lo hi : ℕ}
    {P : List (ℕ × Bool) → Prop} (h : NodesFrom ws N lo hi P) (hP : ∀ L, P L → ∃ s ∈ Ls, s.ItemsConsecutive L) :
    ∀ q, lo ≤ q → q < hi → IsCatOrDual ws q → NodeWrittenFor K Ls ws N q := fun q h₁ h₂ h₃ => by
  obtain ⟨L, hL, hp⟩ := h q h₁ h₂ h₃
  obtain ⟨s, hs, hc⟩ := hP L hp
  exact .inl ⟨L, hL, .inl ⟨s, hs, .inl hc⟩⟩

/-- The dual of an interval of the items of an interval of a reading of a face. -/
theorem itemsConsecutive_of_dual {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {A : List RItem} (hA : A <:+: Record.faceReading f) {L : List (ℕ × Bool)}
    (h : wlpDualPairs L <:+: A.map s.wlpItemPair) : s.ItemsConsecutive L :=
  ⟨f, hf, .inr (h.trans (hA.map _))⟩

theorem getD_append_at_cw (ws W : WordProgram) (j : ℕ) :
    (ws ++ W).getD (ws.length + j) .empty = W.getD j .empty := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  congr 2; omega

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {Kt' : OpenKit} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt' letters bank Gen} {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- **The move for one term at an unshaded doubled leaf writes every node for consecutive items** (Lemma 14.39 (b)):
of the cleared record `r₁`, of the record with the emitted vector, or of the record `r'` after the move. -/
theorem wlpStep_nodeWrittenFor {r₁ r' : Record} {d N : ℕ}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r₁ d r') (hN : N ≤ r₁.program.length)
    {Ls : List Record} (h₁ : r₁ ∈ Ls) (hE : r₁.wlpTrackEmit ops cT dT d r' ∈ Ls) (hR : r' ∈ Ls) :
    r₁.program <+: r'.program ∧ ∀ q, r₁.program.length ≤ q → q < r'.program.length →
      IsCatOrDual r'.program q → NodeWrittenFor K Ls r'.program N q := by
  obtain ⟨R, hRs, hr'⟩ := Option.map_eq_some_iff.mp H.step
  have hr'p : r'.program = R.program := by rw [← hr']; rfl
  have hr'f : r'.faces = R.faces := by rw [← hr']; rfl
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts hRs
  have hUe : r₁.leafU d = U := leafU_eq hs
  have hF : LeafFaces r₁ d (r₁.leafU d) := H.shape.faces
  have hFU : LeafFaces r₁ d U := hUe ▸ hF
  set lk := leafEmission ops cT dT with hlk
  set A := r₁.leafAligned ops d with hA
  set Em := emitStep ops cT (r₁.hubSide d) A.1 A.2 with hEm
  set mv := r₁.emitMoved d (r₁.hubSide d) (A.2.sideWire (r₁.hubSide d)) (A.1.program.length + 1) with hmv
  set E := r₁.wlpTrackEmit ops cT dT d r' with hEdef
  have hRun : r₁.leafRun ops cT d = wlpRotStep ops Em.1 Em.2 mv := rfl
  -- the programs
  obtain ⟨pA, nA⟩ := wlpRotStep_nodes ops r₁ (r₁.bigonForm d) ((r₁.bigonPre d).map r₁.wlpItemPair) hN
  have pE : A.1.program <+: Em.1.program := by
    obtain ⟨⟨m, hm⟩, -⟩ := emitStep_wlpExt ops cT (r₁.hubSide d) A.1 A.2
    exact ⟨m, hm.symm⟩
  have hNA : N ≤ A.1.program.length := hN.trans pA.length_le
  have hNE : N ≤ Em.1.program.length := hNA.trans pE.length_le
  obtain ⟨pRun, nRun⟩ := wlpRotStep_nodes ops Em.1 Em.2 mv hNE
  have hs₀ : r₁.program ++ lk.prog r₁ d = (wlpRotStep ops Em.1 Em.2 mv).1.program := by
    rw [← hRun]; exact (leafEmission_s₀ ops cT dT r₁ d).1
  have hN₀ : N ≤ (r₁.program ++ lk.prog r₁ d).length := by rw [hs₀]; exact hNE.trans pRun.length_le
  obtain ⟨pC, nC⟩ := wlpContent_nodes ops lk r₁ d U (r₁.leafNew lk d) hN₀
  have hRp : R.program = (wlpContent ops lk r₁ d U (r₁.leafNew lk d)).1.program := (wlpStep_faces hRs hs).2.1
  have pCw : r₁.program ++ lk.prog r₁ d <+: r'.program := by rw [hr'p, hRp]; exact pC
  have pRw : (wlpRotStep ops Em.1 Em.2 mv).1.program <+: r'.program := hs₀ ▸ pCw
  have pEw : Em.1.program <+: r'.program := pRun.trans pRw
  have pAw : A.1.program <+: r'.program := pE.trans pEw
  -- the faces of the cleared record
  have hsp := beyond_split (lk := lk) H.stage hFU
  -- (1) the alignment
  have c₁ : ∀ q, r₁.program.length ≤ q → q < A.1.program.length → IsCatOrDual r'.program q →
      NodeWrittenFor K Ls r'.program N q := by
    refine nodesFrom_written (nA.of_prefix pAw le_rfl) fun L hL => ⟨r₁, h₁, ?_⟩
    obtain ⟨B, hB, -⟩ := H.aligned
    exact itemsConsecutive_of_dual hF.bigon.1 (by rw [hB]; exact (List.prefix_append _ _).isInfix) hL
  -- the bigon of the record with the emitted vector
  have hlen : r₁.wlpBigonIdx d < (r₁.wlpTrackPre ops cT dT d r').faces.length := by
    rw [(Record.wlpTrackPre_fields ops cT dT r₁ r' d).2.2.2.2]; exact hF.bigon_lt
  have hmemE : (((r₁.wlpTrackPre ops cT dT d r').faces.getD (r₁.wlpBigonIdx d) ([], [], 0)).1,
      [r₁.wlpEmitReading ops cT dT d], r₁.wlpEmitNode ops cT d) ∈ E.faces := by
    show _ ∈ (r₁.wlpTrackPre ops cT dT d r').faces.set _ _
    exact List.mem_iff_getElem.mpr ⟨r₁.wlpBigonIdx d, by simpa using hlen, by simp⟩
  have hEpair : E.wlpItemPair = r₁.wlpItemPair := Record.wlpTrackEmit_wlpItemPair ops cT dT r₁ r' d
  -- (2) the emission
  have c₂ : ∀ q, A.1.program.length ≤ q → q < Em.1.program.length → IsCatOrDual r'.program q →
      NodeWrittenFor K Ls r'.program N q := by
    intro q hq₁ hq₂ hcd
    have hcd' : IsCatOrDual Em.1.program q := hcd.of_prefix pEw hq₂
    rcases hM : A.2.sideWire (r₁.hubSide d) with _ | m
    · have : Em.1 = A.1 := by rw [hEm]; unfold emitStep; rw [hM]
      rw [this] at hq₂; omega
    · have hEp : Em.1.program = A.1.program ++ emitWords K A.1.program.length m (A.2.sideWire !(r₁.hubSide d)) := by
        rw [hEm]; unfold emitStep; rw [hM]; exact Record.pushExprs_program' _ _
      obtain ⟨j, rfl⟩ : ∃ j, q = A.1.program.length + j := ⟨q - A.1.program.length, by omega⟩
      have hget : Em.1.program.getD (A.1.program.length + j) .empty =
          (emitWords K A.1.program.length m (A.2.sideWire !(r₁.hubSide d))).getD j .empty := by
        rw [hEp]; exact getD_append_at_cw _ _ j
      unfold IsCatOrDual at hcd'
      rw [hget] at hcd'
      match j, hcd' with
      | 0, hcd' => simp [emitWords] at hcd'
      | 1, _ =>
        refine .inr ⟨⟨A.1.program.length, ?_⟩, E, hE, _, hmemE, ⟨r₁.freshKey, none, A.1.program.length + 1⟩, ?_, rfl⟩
        · rw [getD_of_prefix_ne pEw (by rw [hget]; simp [emitWords]), hget]; simp [emitWords]
        · rw [faceReading_single]
          unfold Record.wlpEmitReading Record.leafReadout
          simp only [leafEmission]
          rw [← hA, hM]
          simp only [Option.map_some, readoutItems]
          split <;> simp
      | j + 2, hcd' =>
        rcases ho : A.2.sideWire !(r₁.hubSide d) with _ | a <;> rw [ho] at hcd' <;>
          rcases j with _ | j <;> simp [emitWords, List.getD_eq_getElem?_getD] at hcd'
  -- (3) the last rotation of the emitted vector
  have c₃ : ∀ q, Em.1.program.length ≤ q → q < (wlpRotStep ops Em.1 Em.2 mv).1.program.length →
      IsCatOrDual r'.program q → NodeWrittenFor K Ls r'.program N q := by
    refine nodesFrom_written (nRun.of_prefix pRw le_rfl) fun L hL => ⟨E, hE, ?_⟩
    refine itemsConsecutive_of_dual hmemE (A := (r₁.wlpEmitReading ops cT dT d).take (r₁.wlpMovedLen ops d))
      (by rw [faceReading_single]; exact (List.take_prefix _ _).isInfix) ?_
    rw [hEpair, Record.wlpEmit_take ops cT dT hF]; exact hL
  -- (4) the content of the face beyond
  have c₄ : ∀ q, (r₁.program ++ lk.prog r₁ d).length ≤ q → q < r'.program.length →
      IsCatOrDual r'.program q → NodeWrittenFor K Ls r'.program N q := by
    rw [hr'p, hRp]
    refine nodesFrom_written nC fun L hL => ?_
    rcases hL with hL | ⟨⟨k, p, inv⟩, hy, rfl⟩ | hL
    · refine ⟨r₁, h₁, itemsConsecutive_of_dual hFU.beyond.1 ?_ hL⟩
      rw [hsp.1, List.append_assoc]; exact (List.prefix_append _ _).isInfix
    · refine ⟨r₁, h₁, _, hFU.beyond.1, ?_⟩
      have hU : U = some (k, p, inv) := hy
      set it : RItem := ⟨k, some true, p⟩
      have hpair : r₁.wlpItemPair it = (p, (r₁.wlpItemPair it).2) := rfl
      have hin : [r₁.wlpItemPair it] <:+: (Record.faceReading (r₁.faceWith (r₁.graph.leafKi d))).map r₁.wlpItemPair := by
        rw [hsp.1, hU]
        exact ⟨(r₁.wlpPre d).map r₁.wlpItemPair, (r₁.wlpSuf d (some (k, p, inv))).map r₁.wlpItemPair,
          by simp [leafFar, it]⟩
      rw [hpair] at hin
      rcases hx : (r₁.wlpItemPair it).2
      · rw [hx] at hin; exact .inr (by rw [wlpDualPairs_single]; exact hin)
      · rw [hx] at hin; exact .inl hin
    · refine ⟨r', hR, ?_⟩
      obtain ⟨hlt, hgetf⟩ := Record.wlpMerge_beyond_face H.stage hRs hs hFU
      have hmem : R.faces.getD (r₁.wlpMergeIdx d) ([], [], 0) ∈ r'.faces := by
        rw [hr'f, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hread : Record.faceReading (R.faces.getD (r₁.wlpMergeIdx d) ([], [], 0)) =
          r₁.wlpPre d ++ (r₁.leafNew lk d ++ r₁.wlpSuf d U) := by
        rw [hgetf]; show (r₁.leafEntries lk d U _).reverse.flatten = _; rw [hsp.2, List.append_assoc]
      have hpairs : (r₁.leafNew lk d ++ r₁.wlpSuf d U).map r₁.wlpItemPair =
          (r₁.leafNew lk d ++ r₁.wlpSuf d U).map r'.wlpItemPair := by
        refine List.map_congr_left fun it hit => ?_
        have hit' : it ∈ r'.allItems := by
          rw [Record.allItems_eq]
          refine List.mem_flatMap.mpr ⟨_, hmem, (faceReading_mem_iff _ _).mp ?_⟩
          rw [hread]; exact List.mem_append_right _ hit
        rw [← hr'] at hit' ⊢
        exact (Record.wlpDead_wlpItemPair hRs H.stage.keysNodup (hr' ▸ H.stage'.itemsOfTrees) hit').symm
      refine itemsConsecutive_of_dual hmem (A := r₁.leafNew lk d ++ r₁.wlpSuf d U)
        (by rw [hread]; exact (List.suffix_append _ _).isInfix) ?_
      rw [← hpairs]; exact hL
  -- the four parts
  refine ⟨pA.trans pAw, fun q hq₁ hq₂ hcd => ?_⟩
  by_cases e₁ : q < A.1.program.length
  · exact c₁ q hq₁ e₁ hcd
  by_cases e₂ : q < Em.1.program.length
  · exact c₂ q (by omega) e₂ hcd
  by_cases e₃ : q < (wlpRotStep ops Em.1 Em.2 mv).1.program.length
  · exact c₃ q (by omega) e₃ hcd
  · exact c₄ q (by rw [hs₀]; omega) hq₂ hcd

/-- **The move for one term at an unshaded doubled leaf writes every node for consecutive items** (Lemma 14.39 (b)),
through the record with the emitted vector, once it keeps the runs of the diagram and is reached from `r₁` by a row
of steps of the wiring record. -/
theorem wlpStep_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) {r₁ r' : Record} {d : ℕ}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r₁ d r')
    (hrun : PlusRunInvW Cat K (r₁.wlpTrackEmit ops cT dT d r'))
    (hrow : Record.RunRow Cat K r₁ (r₁.wlpTrackEmit ops cT dT d r')) :
    Record.NodesConsecutive Cat K r₁ r' := by
  have hp : (r₁.wlpTrackEmit ops cT dT d r').program = r'.program :=
    (Record.wlpTrackPre_fields ops cT dT r₁ r' d).1
  obtain ⟨hpre, hq⟩ := wlpStep_nodeWrittenFor (Ls := r₁ :: ([r₁.wlpTrackEmit ops cT dT d r'] ++ [r']))
    H le_rfl (by simp) (by simp) (by simp)
  refine ⟨hpre, [r₁.wlpTrackEmit ops cT dT d r'], ?_, hq⟩
  intro s hs
  rw [List.mem_singleton] at hs
  subst hs
  exact ⟨hrun, hrow, hp ▸ List.prefix_refl _⟩

/-- **The subdivision of the residual configuration writes no node.** -/
theorem wlpSub_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r₁ : Record) (i : ℕ) :
    Record.NodesConsecutive Cat K r₁ (r₁.wlpSub i) :=
  .of_program_eq rfl

/-- **The empty leaf tree left out of the stretches writes no node.** -/
theorem wlpDead_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r R : Record) (d : ℕ) :
    Record.NodesConsecutive Cat K R (wlpDead r d R) :=
  .of_program_eq rfl

/-- **The residual configuration writes every node for consecutive items** (Lemma 14.39 (b)): the subdivision writes
none, the move for one term at the subdivided record writes every node for consecutive items through its record with
the emitted vector, and so do the normal form of the trees and the contraction, the records between keeping the runs
of the diagram and being reached by rows of steps of the wiring record. -/
theorem wlpResidual_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) {r₁ r' r₂ r₃ : Record} {i : ℕ}
    (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) (r₁.wlpSub i) i r')
    (hrun : PlusRunInvW Cat K ((r₁.wlpSub i).wlpTrackEmit ops cT dT i r'))
    (hrow : Record.RunRow Cat K (r₁.wlpSub i) ((r₁.wlpSub i).wlpTrackEmit ops cT dT i r'))
    (hS : PlusRunInvW Cat K (r₁.wlpSub i) ∧ Record.RunRow Cat K r₁ (r₁.wlpSub i))
    (hR : PlusRunInvW Cat K r' ∧ Record.RunRow Cat K r₁ r')
    (hR₂ : PlusRunInvW Cat K r₂ ∧ Record.RunRow Cat K r₁ r₂)
    (hnorm : Record.NodesConsecutive Cat K r' r₂) (hm2 : Record.NodesConsecutive Cat K r₂ r₃) :
    Record.NodesConsecutive Cat K r₁ r₃ :=
  ((((wlpSub_nodesConsecutive Cat K r₁ i).trans (wlpStep_nodesConsecutive Cat H hrun hrow) hS.1 hS.2).trans
    hnorm hR.1 hR.2).trans hm2 hR₂.1 hR₂.2)

end SymPlGH.Paper.Section14Record
