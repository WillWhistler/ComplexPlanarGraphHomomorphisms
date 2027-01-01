module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.Route.RoutePositionsSizes
public import SymPlGH.Even.Direct.Replay.ReplayElimRows
public import SymPlGH.Even.Direct.CarriedCover

/-!
# The runs of the elimination of a decorated replay typed at the twists of the frames

Lemmas 14.34 and 14.37.

The typing flags of a port are its read flags with the runs whose letter carries a label some node starts cleared: such
a read is a bend and its run continues its strand (`typingFlags`, Lemma 14.34). At a terminal state
the instrumented nodes
of a decorated replay, their members read off the decorations with the unit at the read runs of given flags, start a
ranked elimination: every entering run is its own frame or the unit at a flagged read run, and the frames of a leaving
member are entering runs of smaller rank (`nInv_decoNodesM`); the two ends of every ribbon have opposite entering flags
and equal ranks; the elimination empties every row (`rows_decoNodesM`); and the ports of the nodes are distinct at a
well-formed drawing (`decoNodesM_portsNodup`). So every run of every node and of every cap state is typed at the lifts
of its row at the lifts of the elimination, at the twists of the frames (`portsTypedL_decoNodes`). The nodes of an
elimination are good off their twists when their ports are distinct and off the empty node and their outputs the
words of their rows (`NodesGood₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Good

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

end Good

section Deco

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

open Classical in
/-- **The typing flags of the runs of a port** (Lemma 14.34, on several starts and bends of a strand): the read flags
with the runs whose letter carries a label some node starts cleared; such a read is a bend and its run continues its
strand. -/
def typingFlags (p : MacroState) (q : ℕ × Bool) : List Bool :=
  (List.range (Dd.portSegs p q).length).map fun i => (Dd.readFlags p q).getD i false &&
    !decide (Dd.NodeStarted NT p ((decoWordAt (Dd.prog p) ((Dd.portSegs p q).getD i (0, false, false, 0)).1
      ((Dd.portSegs p q).getD i (0, false, false, 0)).2.1).headD default).2.1)

/-- **A run of the typing flags is a read run whose letter carries a label no node starts.** -/
theorem typingFlags_getD (p : MacroState) (q : ℕ × Bool) (i : ℕ)
    (h : (typingFlags NT Dd p q).getD i false = true) :
    (Dd.readFlags p q).getD i false = true ∧
      ∀ t, decoWordAt (Dd.prog p) ((Dd.portSegs p q).getD i (0, false, false, 0)).1
        ((Dd.portSegs p q).getD i (0, false, false, 0)).2.1 = [t] → ¬ Dd.NodeStarted NT p t.2.1 := by
  unfold typingFlags at h
  by_cases hi : i < (Dd.portSegs p q).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)] at h
    simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at h
    refine ⟨h.1, fun t ht => ?_⟩
    have h2 := h.2
    rw [ht] at h2
    exact h2
  · rw [List.getD_eq_default _ _ (by simpa using hi)] at h
    exact absurd h (by decide)

/-- The runs of the ports of a node of a decorated replay have one member per segment, at any flags. -/
theorem lens_nodePortsDecoF (p : MacroState) (v : MacroVertex) :
    List.Forall₂ (fun q ms => ms.length = (Dd.segsOf p q.1).length) v.2
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v) := by
  have h := forall₂_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (rdF p) 0 v.2 _
    (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)
  refine h.imp fun {q ms} hq => ?_
  rw [hq]
  show (Dd.portSegs p q).length = _
  rw [Dd.length_portSegs]
  simp [ReplayDeco.segsOf, segPairs]

/-- **The instrumented nodes of a decorated replay with their starts**: the members of their runs read off the
decorations, the unit at the read runs of the flags `rdF`. -/
abbrev decoNodesM (p : MacroState) : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)) :=
  stateNodesM X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
    (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
    (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
    (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) nodeMarks p

/-- The rank of the frames of the nodes of a decorated replay: the rank of the run of each frame. -/
abbrev decoRankOf (p : MacroState) : ℕ → ℕ :=
  rankFrom (runCount (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF) p)
    (fun v j => (runRanks (Dd.rrOf p) (Dd.segsOf p) v.2).getD j 0) 0 p.1.2.2

/-- The decorated nodes with marks project to the word nodes of the state. -/
theorem decoNodesM_map (p : MacroState) :
    (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).map (mapSnd Prod.fst) =
      stateNodesW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
        (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
        (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p :=
  nodesFromM_map _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The nodes of a decorated replay start a ranked elimination with distinct entering frames**
(Lemma 14.34), when the frames of the decorations of the leaving segments are entering runs of smaller rank. -/
theorem nInv_decoNodesM (p : MacroState) (hpass : Dd.SegsPassage_frames p) :
    NInv (Dd.entOf p) (rdF p) (decoRankOf Dd rdF p) (Dd.rrOf p) (Dd.segsOf p)
      ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).map (mapSnd Prod.fst)) := by
  rw [decoNodesM_map]
  exact nInv_stateNodesW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) _ _ _ (Dd.entOf p) (rdF p)
    (Dd.rrOf p) (Dd.segsOf p) p (fun v _ => lens_nodePortsDecoF Dd rdF p v)
    (nodes_rank_deco Dd.addrOf Dd.segsAt Dd.memOf rdF Dd.segsOf Dd.entOf Dd.rrOf p (fun _ => rfl)
      (fun _ => rfl) hpass)

/-- **The elimination of the nodes of a decorated replay at a terminal state empties every row** (Section 14). -/
theorem rows_decoNodesM (p : MacroState) (terminal : TerminalState Tb p) :
    ∀ s ∈ eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length
      (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p), s.1 = [] := by
  intro s hs
  have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hs
  rw [eliminateM_map, decoNodesM_map] at hm
  have hm2 := List.mem_map_of_mem (f := mapSnd Prod.fst) hm
  rw [eliminateW_map, stateNodesW_map] at hm2
  exact rows_eliminate_terminal (R := R₀) Tb p terminal _ _ _ _ hm2

/-- **The ports of the nodes of a decorated replay are distinct** at a well-formed drawing with opposite ends. -/
theorem decoNodesM_portsNodup (p : MacroState) (hwf : p.1.WellFormed) (hopp : p.1.OppositeEnds) :
    ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup := by
  rw [← flatMap_fst_mapSnd Prod.fst, decoNodesM_map, ← flatMap_fst_mapSnd Prod.fst, stateNodesW_map]
  simpa [drawingNodes, List.flatMap_map] using ports_nodup_of_opposite p.1 hwf hopp

/-- The nodes of a decorated replay with the starts `nodeMarks` and the flags `rdF`, without their starts. -/
abbrev decoNodesW (p : MacroState) : List (List (ℕ × Bool) × NodeW R₀) :=
  (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).map (mapSnd Prod.fst)

/-- **The twists of the frames of the elimination of a decorated replay** Lemma 13.25: each equation read at
the leaves of its cap state at the lifts of the elimination. -/
abbrev decoTwist {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (p : MacroState) : ℕ → H :=
  frameTwistL (elimFrameEqsV (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p)
      (elimLeaf T X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
        (Dd.entOf p))
      p.1.ribbonNames.length (decoNodesW X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))
    (framesRankBound (Dd.entOf p) (decoRankOf Dd rdF p)
      (decoNodesW X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))

/-- **The lifts of the elimination of a decorated replay** Lemma 13.25, keyed by rows. -/
abbrev decoLift {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (p : MacroState) : List (ℕ × Bool) → H :=
  elimLift T X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p)
    p.1.ribbonNames.length (decoNodesW X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p)

/-- **The runs typed at the twists of the frames at a decorated replay** (Lemmas 13.25, 14.34 and 14.37): at a terminal
state, when the frames of the decorations of the leaving segments are entering runs of smaller rank, the ports of the
nodes are distinct and the initial nodes are in order for the typing at the twists of the frames, every run of every
initial node and of every cap state of the elimination is typed at the lifts of its row at the lifts of the
elimination, its member read at the leaves of the occurrences there and the frames at their twists, when the start
variables of the closure read the start readers of their labels at the lift one (`readsAt_routeStart`). -/
theorem portsTypedL_decoNodes {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hI : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p)
        (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hpn : ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup)
    (hreads : ReadsAt T X (compressWords Dd.progOf Dd.addrOf p) st
      (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
        p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).2
      (closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
        p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))).1.1 1) :
    (∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
        PortsTypedL T X (compressWords Dd.progOf Dd.addrOf p) st tw (compressDeco Dd.progOf Dd.addrOf p)
          (Dd.segsOf p) (Dd.addrOf p) (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p)
          (decoLift X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p s.1) (mapSnd Prod.fst s)) ∧
      CapPortsAllL T X (compressWords Dd.progOf Dd.addrOf p) st tw (compressDeco Dd.progOf Dd.addrOf p)
        (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p)
        (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p) p.1.ribbonNames.length
        (decoNodesW X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p) :=
  portsTypedL_frameTwist hmate hseg empty (rdF p) (decoRankOf Dd rdF p) (Dd.entOf_dual p) (Dd.rrOf_dual p)
    (Dd.length_entOf p) p.1.ribbonNames.length _
    (nInv_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p hpass) hI hpn
    (rows_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p terminal) hreads _
    (fun _ hj => lt_framesRankBound _ _ hj)

end Deco

end SymPlGH.Record.Direct
