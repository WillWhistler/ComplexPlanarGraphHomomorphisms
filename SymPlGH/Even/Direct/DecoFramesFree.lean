module

public import SymPlGH.Even.Direct.Elim.ElimFramesFree
public import SymPlGH.Even.Direct.EnterFramesTerms
public import SymPlGH.Even.Direct.NodeTermsClosure
public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteInstance
public import SymPlGH.Even.Direct.NodeDecoState
public import SymPlGH.Even.Direct.PositionsShortBase

/-!
# The compiled table of a decorated replay is free of frames

See Section 12. At a decorated replay whose members of segments carry only frames of
entering runs of their node that are not reset runs (`MemFramesEnter`), every term of every node (members of its runs,
oracle values, carried positions) carries only entering frames of its runs (`framesIn_decoNode`): the members of the
runs are the members of their segments, the unit or the frames of their entering runs (`enterFrames_terms`), and the
oracle values and carried positions are built from members (`passTurns_closed`, `passCarried_closed`,
`readsCarried_closed`, `routeTabVOf_closed`). Moving the frames of a node past those of the earlier nodes keeps this
(`framesIn_shiftFrame`). So along the ranked elimination of a terminal state the compiled table becomes free of frames
(`framesIn_decoFinal`), and its oracle does not depend on the values of the frames (`nodeO_decoFinal_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Members

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)

/-- Every member of a split run is a member of the original list. -/
theorem mem_splitRuns (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) :
    ∀ (row : List (ℕ × Bool)) (ms : List AccTerm) {ms' : List AccTerm} {a : AccTerm},
      ms' ∈ splitRuns segsQ row ms → a ∈ ms' → a ∈ ms
  | [], _, _, _, h, _ => by simp [splitRuns] at h
  | q :: row, ms, ms', a, h, ha => by
      simp only [splitRuns, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_of_mem_take ha
      · exact List.mem_of_mem_drop (mem_splitRuns segsQ row _ h ha)

end Members

section Shift

/-- The node of a state moved past `b` frames. -/
def framesShiftNode (b : ℕ) (x : NodeW R) : NodeW R :=
  (x.1, x.2.1.map (List.map (AccTerm.shiftFrame b)), x.2.2.1.map (fun t => (t.1, t.2.map (AccTerm.shiftFrame b))),
    x.2.2.2.map fun e => (AccTerm.shiftFrame b e.1, e.2))

/-- The row frames of shifted members are the shifted row frames. -/
theorem rowFrames_shiftFrame (ent : ℕ × Bool → List Bool) (b : ℕ) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      rowFrames ent row (mss.map (List.map (AccTerm.shiftFrame b))) = (rowFrames ent row mss).map (· + b)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: row, ms :: mss => by
      rw [List.map_cons, rowFrames_cons, rowFrames_cons, portFrames_shiftFrame, rowFrames_shiftFrame ent b row mss,
        List.map_append]

/-- **Moving the frames of a node keeps its terms among its entering frames.** -/
theorem framesIn_shiftFrame {S : List ℕ} (b : ℕ) {x : NodeW R} (h : FramesIn S x) :
    FramesIn (S.map (· + b)) (framesShiftNode b x) := by
  refine ⟨fun ms hms m hm f hf => ?_, fun t ht m hm f hf => ?_, fun e he f hf => ?_⟩
  · obtain ⟨ms0, hms0, rfl⟩ := List.mem_map.mp hms
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    rw [frames_shiftFrame] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map_of_mem (h.1 ms0 hms0 m0 hm0 g hg)
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    rw [selMembers_map] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    rw [frames_shiftFrame] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map_of_mem (h.2.1 t0 ht0 m0 hm0 g hg)
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [frames_shiftFrame] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map_of_mem (h.2.2 e0 he0 g hg)

end Shift

section Deco

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- **The members of the segments of a node carry only frames of its entering runs that are not reset runs.** -/
def MemFramesEnter (p : MacroState) (v : MacroVertex) : Prop :=
  ∀ s, ∀ j ∈ AccTerm.frames (Dd.memOf p v s), ∃ (k : ℕ) (q : ℕ × Bool) (i : ℕ) (s' : ℕ × Bool × Bool × ℕ),
    v.2[k]? = some q ∧ (Dd.portSegs p q)[i]? = some s' ∧ s'.2.2.1 = false ∧ ¬ Dd.resetRun NT p q i ∧
      j = ((v.2.take k).map fun q => (Dd.portSegs p q).length).sum + i

/-- **The terms of a node of a decorated replay carry only entering frames of its runs**, when the members of its
segments do. -/
theorem framesIn_decoNode (p : MacroState) (v : MacroVertex) (hm : MemFramesEnter NT Dd p v) :
    FramesIn (rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v))
      (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v, decoNodePorts NT Dd p v,
        decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf
          (stripLetterVal Dd.segsAt)) rail p v,
        decoNodeCarried X NT T Dd p v) := by
  set S := rowFrames (Dd.entOf p) v.2 (decoNodePorts NT Dd p v) with hS
  let Q : AccTerm → Prop := fun m => ∀ f ∈ AccTerm.frames m, f ∈ S
  have hone : Q .one := fun f hf => by simp [AccTerm.frames] at hf
  have hmul : ∀ a b, AccTerm.frames a = [] → Q b → Q (.mul a b) := fun a b ha hb f hf => by
    simp only [AccTerm.frames, ha, List.nil_append] at hf
    exact hb f hf
  -- a frame of an entering run that is not a reset run is an entering frame of the row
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
  have hmem : ∀ s, Q (Dd.memOf p v s) := by
    intro s f hf
    obtain ⟨k, q, i, s', hk, hs', hdir, hnr, rfl⟩ := hm s f hf
    exact hframe k q i s' hk hs' hdir (hrd q i hnr)
  -- the members of entering frames rows
  have hEF : ∀ (mss : List (List AccTerm)), (∀ ms ∈ mss, ∀ m ∈ ms, Q m) →
      ∀ ms ∈ enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (decoRd NT Dd p) 0 v.2 mss, ∀ m ∈ ms, Q m :=
    fun mss hin => enterFrames_terms (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (decoRd NT Dd p) Q hone 0 v.2 mss
      (fun k q i s hk hs hdir hrd' f hf => by
        simp only [AccTerm.frames, List.mem_singleton] at hf
        subst hf
        simpa using hframe k q i s hk hs hdir hrd') hin
  have hports : ∀ ms ∈ decoNodePorts NT Dd p v, ∀ m ∈ ms, Q m := by
    refine hEF _ fun ms hms m hm => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hms
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hm
    exact hmem s
  -- the creators of an owner
  have hcw : ∀ r, ∀ k, ∀ a ∈ cwAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p v) r 0 k,
      Q a := fun r k a ha => by
    obtain ⟨_, _, s, _, rfl⟩ := mem_cwAt _ _ _ _ _ _ r 0 k a ha
    exact hmem s
  have hcv : ∀ r, ∀ k, ∀ a ∈ cvAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p v) r 0 k,
      Q a := fun r k a ha => by
    obtain ⟨_, _, s, _, rfl⟩ := mem_cvAt _ _ _ _ _ _ r 0 k a ha
    exact hmem s
  have htab : ∀ l a b msIn msOut σ, (∀ x ∈ msIn, Q x) → (∀ x ∈ msOut, Q x) →
      routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v l a b
        msIn msOut = some σ → ∀ x ∈ selMembers σ, Q x :=
    fun l a b msIn msOut σ _ hout h => routeTabVOf_closed Q hone hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel
      coreOf p v l a b msIn msOut hout h
  -- the members of the runs of the node as its carried positions read them
  have hportsOf : ∀ ms ∈ nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (decoRd NT Dd) p v, ∀ m ∈ ms, Q m := by
    unfold nodePortsOf
    cases hv1 : v.1 with
    | inl l =>
        refine hEF _ fun ms hms m hm => ?_
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hms
        rw [List.eq_of_mem_replicate hm]
        exact hone
    | inr r =>
        refine hEF _ fun ms hms m hm => ?_
        have hm' := mem_splitRuns _ _ _ hms hm
        refine memOut_closed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) _ _ Q hmul ?_ ?_ r 0 0 []
          (fun _ h => absurd h List.not_mem_nil) m hm'
        · intro k a ha; simp only [cwDecoOf, hv1] at ha; exact hcw r k a ha
        · intro k a ha; simp only [cvDecoOf, hv1] at ha; exact hcv r k a ha
  refine ⟨hports, fun t ht m hm f hf => ?_, fun e he f hf => ?_⟩
  · -- the oracle values
    change t ∈ nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt _ _ _ rail p v at ht
    unfold nodeTurnsOf at ht
    cases hv1 : v.1 with
    | inl l => rw [hv1] at ht; exact absurd ht List.not_mem_nil
    | inr r =>
        rw [hv1] at ht
        refine passTurns_closed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) _ _ Q hmul ?_ ?_ _ rail
          htab r 0 0 [] (fun _ h => absurd h List.not_mem_nil) t ht m hm f hf
        · intro k a ha; simp only [cwDecoOf, hv1] at ha; exact hcw r k a ha
        · intro k a ha; simp only [cvDecoOf, hv1] at ha; exact hcv r k a ha
  · -- the carried positions
    change e ∈ nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt _ _ (decoRd NT Dd) p v at he
    unfold nodeCarriedOf at he
    rcases List.mem_append.mp he with he | he
    · cases hv1 : v.1 with
      | inl l =>
          rw [hv1] at he
          obtain ⟨ms, hms, hm⟩ := List.mem_flatten.mp (mem_carriedAt_fst _ _ _ _ he)
          exact hportsOf ms hms _ hm f hf
      | inr r =>
          rw [hv1] at he
          refine passCarried_closed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) _ _ Q hone hmul ?_ ?_
            _ r 0 0 [] (fun _ h => absurd h List.not_mem_nil) e he f hf
          · intro k a ha; simp only [cwDecoOf, hv1] at ha; exact hcw r k a ha
          · intro k a ha; simp only [cvDecoOf, hv1] at ha; exact hcv r k a ha
    · exact readsCarried_closed _ _ _ Q hone _ _ _ _ v.2 _ hportsOf _ _ e he f hf


/-- **The nodes of a decorated replay carry only entering frames of their runs.** -/
theorem framesRow_decoNodes (p : MacroState) (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) :
    ∀ (base : ℕ) (vs : List MacroVertex), (∀ v ∈ vs, v ∈ p.1.2.2) →
      ∀ n ∈ nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
        (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf
          (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) p base vs, FramesRow (Dd.entOf p) n
  | _, [], _, n, hn => by simp [nodesFrom] at hn
  | base, v :: vs, hvs, n, hn => by
      simp only [nodesFrom, List.mem_cons] at hn
      rcases hn with rfl | hn
      · have h := framesIn_shiftFrame base (framesIn_decoNode X NT T Dd hpos transportLabel coreOf rail p v
          (hm v (hvs v List.mem_cons_self)))
        unfold FramesRow
        dsimp only
        rw [rowFrames_shiftFrame]
        exact h
      · exact framesRow_decoNodes p hm _ vs (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) n hn

/-- **The compiled table of a terminal decorated replay is free of frames**, when the frames of the leaving members
are entering runs of smaller rank and the members of the segments carry only frames of entering runs that are not
reset runs. -/
theorem framesIn_decoFinal (p : MacroState) (hT : TerminalState T p) (hpass : Dd.SegsPassage_frames p)
    (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) :
    FramesIn [] (finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf
      (decoNodePorts NT Dd) (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel
        coreOf (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) p) := by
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
    (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf
      (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) (Dd.entOf p) (decoRd NT Dd p) (Dd.rrOf p)
    (Dd.segsOf p) p lens hrank
  have hrows : ∀ n ∈ eliminateW (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p) p.1.ribbonNames.length
      (stateNodesW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) (decoNodePorts NT Dd)
        (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf
          (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) p), n.1 = [] := by
    intro x hx
    have hm' := List.mem_map_of_mem (f := mapSnd Prod.fst) hx
    rw [eliminateW_map, stateNodesW_map] at hm'
    exact rows_eliminate_terminal (R := R) T p hT _ _ _ _ hm'
  exact framesIn_final (decoRd NT Dd p) _ (Dd.rrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
    (Dd.entOf_dual p) (Dd.rrOf_dual p) (Dd.length_entOf p) p.1.ribbonNames.length _ hN
    (framesRow_decoNodes X NT T Dd hpos transportLabel coreOf rail p hm 0 p.1.2.2 (fun _ h => h)) hrows

/-- **The oracle of the compiled state of a terminal decorated replay does not depend on the values of the frames.** -/
theorem nodeO_decoFinal_frames (p : MacroState) (hT : TerminalState T p) (hpass : Dd.SegsPassage_frames p)
    (hm : ∀ v ∈ p.1.2.2, MemFramesEnter NT Dd p v) {G : Type} [Group G] (leaf fr fr' : ℕ → G) (k : ℕ) :
    nodeO leaf fr (finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf
      (decoNodePorts NT Dd) (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel
        coreOf (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) p) k =
    nodeO leaf fr' (finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf
      (decoNodePorts NT Dd) (decoNodeTurns NT Dd (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel
        coreOf (stripLetterVal Dd.segsAt)) rail) (decoNodeCarried X NT T Dd) p) k :=
  nodeO_congr_frames (framesIn_decoFinal X NT T Dd hpos transportLabel coreOf rail p hT hpass hm) leaf fr fr' k

end Deco

end SymPlGH.Record.Direct
