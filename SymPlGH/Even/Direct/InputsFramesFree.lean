module

public import SymPlGH.Even.Direct.DecoFramesFree
public import SymPlGH.Even.Direct.Cut.CutGraph

/-!
# The run of the elimination on the inputs of a decorated replay is free of frames

See Lemma 14.34. The inputs of the transports of a recipe are segments of its source words
under members threaded through the recipe (`passInputs`), so their members are built from the creators and the input of
the recipe (`passInputs_closed`). At a decorated replay whose members of segments carry only frames of entering runs
of their node that are not reset runs, the inputs of every node carry only entering frames of its runs
(`framesIn_decoInputsNode`); the run of the elimination on the inputs shares the members of the runs and the carried
positions of the run on the oracle values. So along the ranked elimination of a terminal state the inputs of the
compiled state are free of frames (`framesIn_inputsW`), and they do not depend on the values of the frames
(`nodeO_inputsW_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section RecipeInputs

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (Q : AccTerm → Prop) (hmul : ∀ a b, AccTerm.frames a = [] → Q b → Q (.mul a b))
  (hcw : ∀ k, ∀ a ∈ cw k, Q a) (hcv : ∀ k, ∀ a ∈ cv k, Q a) (transportLabel : ℕ)

include hmul hcw hcv in
/-- **The members of the inputs of the transports of a recipe are built from its creators and its input.** -/
theorem passInputs_closed : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ a ∈ ms, Q a) →
    ∀ t ∈ CutGraph.passInputs NT ws ra cutsAt segs cw cv transportLabel r offW offV ms, ∀ a ∈ selMembers t.2, Q a
  | .coupon l s t, offW, _, ms, hms, u, hu, a, ha => by
      simp only [CutGraph.passInputs] at hu
      split_ifs at hu
      · rw [List.mem_singleton] at hu
        subst hu
        exact hms a (mem_selMembers_segSel _ _ ha)
      · simp at hu
  | .identity _, _, _, _, _, u, hu, _, _ => by simp [CutGraph.passInputs] at hu
  | .cup _, _, _, _, _, u, hu, _, _ => by simp [CutGraph.passInputs] at hu
  | .cap _, _, _, _, _, u, hu, _, _ => by simp [CutGraph.passInputs] at hu
  | .comp f g, offW, offV, ms, hms, u, hu, a, ha => by
      simp only [CutGraph.passInputs, List.mem_append] at hu
      rcases hu with hu | hu
      · exact passInputs_closed f offW offV ms hms u hu a ha
      · exact passInputs_closed g _ _ _ (memOut_closed NT ws ra cutsAt segs cw cv Q hmul hcw hcv f offW offV ms hms)
          u hu a ha
  | .tensor f g, offW, offV, ms, hms, u, hu, a, ha => by
      simp only [CutGraph.passInputs, List.mem_append] at hu
      rcases hu with hu | hu
      · exact passInputs_closed f offW offV _ (armIn_closed NT ws ra cutsAt segs Q hmul f g offV ms hms) u hu a ha
      · exact passInputs_closed g _ _ _ (fun b hb => hms b (List.mem_of_mem_drop hb)) u hu a ha

end RecipeInputs

section Deco

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- **The members of a node and of its creators carry only entering frames of its runs**, when the members of its
segments carry only frames of entering runs that are not reset runs. -/
theorem memFrames_decoNode (p : MacroState) (v : MacroVertex) (hm : MemFramesEnter NT Dd p v) :
    (∀ s, ∀ f ∈ AccTerm.frames (Dd.memOf p v s), f ∈ rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v)) ∧
    (∀ k, ∀ a ∈ cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v k,
      ∀ f ∈ AccTerm.frames a, f ∈ rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v)) ∧
    (∀ k, ∀ a ∈ cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v k,
      ∀ f ∈ AccTerm.frames a, f ∈ rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v)) := by
  set S := rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v) with hS
  have hent : ∀ q, Dd.entOf p q = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).map fun s => !s.2.2.1 := fun q => rfl
  have hframe : ∀ k q i s, v.2[k]? = some q → (Dd.portSegs p q)[i]? = some s → s.2.2.1 = false →
      (decoRd NT Dd p q).getD i false = false →
      ((v.2.take k).map fun q => (Dd.portSegs p q).length).sum + i ∈ S := by
    intro k q i s hk hs hdir hrd
    have hmk : (runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)[k]? =
        some ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).map (Dd.memOf p v)) := by
      simp [runsDeco, hk]
    have := frame_mem_rowFrames_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (decoRd NT Dd p)
      (Dd.entOf p) hent 0 v.2 _ k i q _ s hk hmk (by simp) hs hdir hrd
    rw [Nat.zero_add] at this
    exact this
  have hrd : ∀ q i, ¬ Dd.resetRun NT p q i → (decoRd NT Dd p q).getD i false = false := by
    intro q i h
    cases hb : (decoRd NT Dd p q).getD i false with
    | false => rfl
    | true => exact absurd ((Dd.resetFlags_getD NT p q i).mp hb).2 h
  have hmem : ∀ s, ∀ f ∈ AccTerm.frames (Dd.memOf p v s), f ∈ S := by
    intro s f hf
    obtain ⟨k, q, i, s', hk, hs', hdir, hnr, rfl⟩ := hm s f hf
    exact hframe k q i s' hk hs' hdir (hrd q i hnr)
  refine ⟨hmem, fun k a ha => ?_, fun k a ha => ?_⟩
  · unfold cwDecoOf at ha
    cases hv1 : v.1 with
    | inl l => rw [hv1] at ha; exact absurd ha List.not_mem_nil
    | inr r =>
        rw [hv1] at ha
        obtain ⟨_, _, s, _, rfl⟩ := mem_cwAt _ _ _ _ _ _ r 0 k a ha
        exact hmem s
  · unfold cvDecoOf at ha
    cases hv1 : v.1 with
    | inl l => rw [hv1] at ha; exact absurd ha List.not_mem_nil
    | inr r =>
        rw [hv1] at ha
        obtain ⟨_, _, s, _, rfl⟩ := mem_cvAt _ _ _ _ _ _ r 0 k a ha
        exact hmem s

include hpos coreOf rail in
/-- **The inputs of a node of a decorated replay carry only entering frames of its runs**, with its members and its
carried positions, when the members of its segments do. -/
theorem framesIn_decoInputsNode (p : MacroState) (v : MacroVertex) (hm : MemFramesEnter NT Dd p v) :
    FramesIn (rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v))
      (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v, decoNodePorts NT Dd p v,
        CutGraph.decoInputsOf NT Dd transportLabel p v, decoNodeCarried X NT T Dd p v) := by
  have h := framesIn_decoNode X NT T Dd hpos transportLabel coreOf rail p v hm
  obtain ⟨hmem, hcw, hcv⟩ := memFrames_decoNode NT Dd p v hm
  refine ⟨h.1, fun t ht m hmt f hf => ?_, h.2.2⟩
  set S := rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v)
  let Q : AccTerm → Prop := fun m => ∀ f ∈ AccTerm.frames m, f ∈ S
  have hmul : ∀ a b, AccTerm.frames a = [] → Q b → Q (.mul a b) := fun a b ha hb f hf => by
    simp only [AccTerm.frames, ha, List.nil_append] at hf
    exact hb f hf
  change t ∈ CutGraph.decoInputsOf NT Dd transportLabel p v at ht
  unfold CutGraph.decoInputsOf at ht
  cases hv1 : v.1 with
  | inl l => rw [hv1] at ht; exact absurd ht List.not_mem_nil
  | inr r =>
      rw [hv1] at ht
      exact passInputs_closed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) _ _ Q hmul hcw hcv
        transportLabel r 0 0 [] (fun _ h => absurd h List.not_mem_nil) t ht m hmt f hf

include hpos coreOf rail in
/-- **The nodes of the run on the inputs of a decorated replay carry only entering frames of their runs.** -/
theorem framesRow_inputsNodes (p : MacroState) (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) :
    ∀ (base : ℕ) (vs : List MacroVertex), (∀ v ∈ vs, v ∈ p.1.2.2) →
      ∀ n ∈ nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
        (CutGraph.decoInputsOf NT Dd transportLabel) (decoNodeCarried X NT T Dd) p base vs, FramesRow (Dd.entOf p) n
  | _, [], _, n, hn => by simp [nodesFrom] at hn
  | base, v :: vs, hvs, n, hn => by
      simp only [nodesFrom, List.mem_cons] at hn
      rcases hn with rfl | hn
      · have h := framesIn_shiftFrame base (framesIn_decoInputsNode X NT T Dd hpos transportLabel coreOf rail p v
          (hm v (hvs v List.mem_cons_self)))
        unfold FramesRow
        dsimp only
        rw [rowFrames_shiftFrame]
        exact h
      · exact framesRow_inputsNodes p hm _ vs (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) n hn

include hpos coreOf rail in
/-- **The run of the elimination on the inputs of a terminal decorated replay is free of frames**, when the frames of
the leaving members are entering runs of smaller rank and the members of the segments carry only frames of entering
runs that are not reset runs. -/
theorem framesIn_inputsW (p : MacroState) (hT : TerminalState T p) (hpass : Dd.SegsPassage_frames p)
    (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) :
    FramesIn [] (CutGraph.inputsW X NT T Dd transportLabel p) := by
  have lens : ∀ v ∈ p.1.2.2, List.Forall₂ (fun q ms => ms.length = (Dd.segsOf p q.1).length) v.2
      (decoNodePorts NT Dd p v) := fun v _ => by
    have h := forall₂_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (decoRd NT Dd p) 0 v.2 _
      (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)
    refine h.imp fun {q ms} hq => ?_
    rw [hq]
    show (Dd.portSegs p q).length = _
    rw [Dd.length_portSegs]
    simp [ReplayDeco.segsOf, segPairs]
  have hrank := nodes_rank_deco Dd.addrOf Dd.segsAt Dd.memOf (decoRd NT Dd) Dd.segsOf Dd.entOf Dd.rrOf p
    (fun _ => rfl) (fun _ => rfl) hpass
  have hN := nInv_stateNodesW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
    (CutGraph.decoInputsOf NT Dd transportLabel) (decoNodeCarried X NT T Dd) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p)
    (Dd.segsOf p) p lens hrank
  have hrows : ∀ n ∈ eliminateW (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p) p.1.ribbonNames.length
      (stateNodesW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
        (CutGraph.decoInputsOf NT Dd transportLabel) (decoNodeCarried X NT T Dd) p), n.1 = [] := by
    intro x hx
    have hm' := List.mem_map_of_mem (f := mapSnd Prod.fst) hx
    rw [eliminateW_map, stateNodesW_map] at hm'
    exact rows_eliminate_terminal (R := R) T p hT _ _ _ _ hm'
  exact framesIn_final (decoRd NT Dd p) _ (Dd.rrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
    (Dd.entOf_dual p) (Dd.rrOf_dual p) (Dd.length_entOf p) p.1.ribbonNames.length _ hN
    (framesRow_inputsNodes X NT T Dd hpos transportLabel coreOf rail p hm 0 p.1.2.2 (fun _ h => h)) hrows

include hpos coreOf rail in
/-- **The inputs of the compiled state of a terminal decorated replay do not depend on the values of the frames.** -/
theorem nodeO_inputsW_frames (p : MacroState) (hT : TerminalState T p) (hpass : Dd.SegsPassage_frames p)
    (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) {G : Type} [Group G] (leaf fr fr' : ℕ → G) (k : ℕ) :
    nodeO leaf fr (CutGraph.inputsW X NT T Dd transportLabel p) k =
      nodeO leaf fr' (CutGraph.inputsW X NT T Dd transportLabel p) k :=
  nodeO_congr_frames (framesIn_inputsW X NT T Dd hpos transportLabel coreOf rail p hT hpass hm) leaf fr fr' k

end Deco

end SymPlGH.Record.Direct
