module

public import SymPlGH.Even.Direct.Cut.CutStartTyping
public import SymPlGH.Even.Direct.Elim.ElimLiftRows
public import SymPlGH.Even.Direct.Elim.ElimOwnerRuns
public import SymPlGH.Even.Direct.TD.TDNodeBases

/-!
# The starting ends of the cut graph typed by the runs of the elimination

Lemmas 14.23 and 14.34, at the typed datum (Lemmas 14.24 and 14.37).

The right lift of a vertex in the cut graph (`vertexLift`, over the nodes of the three runs) is its lift in the
elimination of the instrumented nodes of the decorated replay (`decoLift`): the lifts of the elimination read the nodes
only through their rows and expressions (`vertexLift_eq_decoLift`). When every run of every initial node of the
elimination is typed at the lifts of its row (`PortsTypedL`), the starting ends of the cut graph of a terminal state
are typed at their start readers:

* at a coupon node, the run of a starting end leaves the node, its member the unit, or is a reset read flagged as a
  read of the elimination, its member the unit; so the run is typed from the lift of its port under the unit
  (`hcoup_of_portsTyped`, the hypothesis `hcoup` of `hstart_terminal`);
* at an owner, a starting end at the target of an entering run is the end of a reset read flagged as a read of the
  elimination; its run is typed under the unit, so the end is typed in its recipe by the unit
  (`segTyped_iff_endTyped`); the other starting ends are typed in their recipes by the unit
  (`hown_of_portsTyped`, the hypothesis `hown` of `hstart_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Lifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

/-- **The right lift of a vertex is its lift in the elimination of the instrumented nodes** (Lemma 14.24): both
eliminations have the rows and the expressions of the vertices. -/
theorem vertexLift_eq_decoLift (v : ℕ) :
    vertexLift X NT T Dd hpos transportLabel coreOf rail p TL v =
      decoLift X NT T Dd hpos transportLabel coreOf rail nodeMarks rdF TL p (vertexAt p v).2 := by
  have h : ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW).map (mapSnd Prod.fst) =
      (decoNodesW X NT T Dd hpos transportLabel coreOf rail nodeMarks rdF p).map (mapSnd Prod.fst) := by
    rw [initC, initFrom_projW, nodesFrom_map, decoNodesW, decoNodesM_map, stateNodesW_map, drawingNodes]
  exact congrFun (elimLift_congr TL X _ _ _ _ _ _ h) _

end Lifts

section Starts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K}
  {carries : Fin R.signature.coupons → Bool} {tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {stripL : ℕ → Bool}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}
  {RT : RecordDatum L} {H : Type} [Group H] {TL : LiftedLetters RT R.letters H}
  {nodeMarks : MacroState → MacroVertex → StartMarks} {rdF : MacroState → ℕ × Bool → List Bool}
  {st : ℕ × ℕ → H × Fin R.letters} {tw : ℕ → H} {ν : ℕ → H}

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

/-- **The run of every port position of a vertex is typed at the lifts of its row** at the right lift of the vertex,
when every run of every initial node of the elimination of a terminal state is (`PortsTypedL`): its member is that of
the decorated replay with its frames moved past the base of the node, read at some leaves and the frames at `ν`. -/
theorem stRun_vertex (hF : SegFacts listOne tsrc p)
    (hPT : ∀ z ∈ decoNodesW X NT T DT hpos transportLabel coreOf rail nodeMarks rdF p,
      PortsTypedL TL X ((DT).words p) st tw ((DT).prog p) ((DT).segsOf p) ((DT).addrOf p) ν
        (decoLift X NT T DT hpos transportLabel coreOf rail nodeMarks rdF TL p z.1) z)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    ∃ (b : ℕ) (leaf : ℕ → H), SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
      (rowPortLift TL X ((DT).words p) ((DT).addrOf p) (vertexAt p v).2
        (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) k) i
      ((AccTerm.shiftFrame b (((nodePortsDeco (DT).addrOf (DT).segsAt (DT).memOf rdF p (vertexAt p v)).getD k []).getD i
        .one)).eval leaf ν) := by
  have hvx : vertexAt p v = p.1.2.2[v] := vertexAt_eq p hv
  obtain ⟨x, hx, hx1, hx2⟩ := nodesFrom_getElem X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT)
    (nodePortsDeco (DT).addrOf (DT).segsAt (DT).memOf rdF)
      (nodeTurnsOf NT (termDeco NT listOne tsrc rail p).progOf
      (termDeco NT listOne tsrc rail p).addrOf (termDeco NT listOne tsrc rail p).raOf
      (termDeco NT listOne tsrc rail p).cutsAt (termDeco NT listOne tsrc rail p).segsAt
      (cwDecoOf NT (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf
      (termDeco NT listOne tsrc rail p).raOf (termDeco NT listOne tsrc rail p).cutsAt
      (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf)
      (cvDecoOf NT (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf
      (termDeco NT listOne tsrc rail p).raOf (termDeco NT listOne tsrc rail p).cutsAt
      (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf)
      (routeTabVOf hpos X (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf
      (termDeco NT listOne tsrc rail p).segsAt transportLabel coreOf
      (stripLetterVal (termDeco NT listOne tsrc rail p).segsAt)) rail)
      (nodeCarriedOf X NT T (termDeco NT listOne tsrc rail p).progOf
      (termDeco NT listOne tsrc rail p).addrOf (termDeco NT listOne tsrc rail p).raOf
      (termDeco NT listOne tsrc rail p).cutsAt (termDeco NT listOne tsrc rail p).segsAt
      (cwDecoOf NT (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf
      (termDeco NT listOne tsrc rail p).raOf (termDeco NT listOne tsrc rail p).cutsAt
      (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf)
      (cvDecoOf NT (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf
      (termDeco NT listOne tsrc rail p).raOf (termDeco NT listOne tsrc rail p).cutsAt
      (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf)
      ((termDeco NT listOne tsrc rail p).resetFlags NT))
      p 0 p.1.2.2 v hv
  have hxW : x ∈ decoNodesW X NT T DT hpos transportLabel coreOf rail nodeMarks rdF p := by
    show x ∈ (decoNodesM X NT T DT hpos transportLabel coreOf rail nodeMarks rdF p).map (mapSnd Prod.fst)
    rw [decoNodesM_map]
    exact hx
  rw [← hvx] at hx1 hx2
  have hl2 := lens_nodePortsDecoF DT rdF p (vertexAt p v)
  have hlenk : ((nodePortsDeco (DT).addrOf (DT).segsAt (DT).memOf rdF p (vertexAt p v)).getD k []).length =
      ((DT).segsOf p (portOf p v k).1).length := forall₂_getD_both hl2 (0, false) [] hk
  have hsl : ((DT).segsOf p (portOf p v k).1).length = portLen p (portOf p v k) := by
    rw [ReplayDeco.segsOf, segPairs, List.length_map, ← (DT).length_portSegs p (portOf p v k),
      length_portSegs_terminal' hF (port_mem_ribbons hF hv hk)]
  have hidx : RunIdx x.1 x.2 k i := by
    refine ⟨by rw [hx1]; exact hk, ?_⟩
    show i < (x.2.2.1.getD k []).length
    rw [hx2, length_getD_map_shiftFrame, hlenk, hsl]
    exact hi
  have h := hPT x hxW k i hidx
  unfold StRun at h
  rw [hx2, getD_map_shiftFrame, hx1,
    ← vertexLift_eq_decoLift X NT T DT hpos transportLabel coreOf rail p TL nodeMarks rdF v] at h
  exact ⟨_, _, h⟩

/-- **The lift of the port of a vertex at the right lift of the vertex is the lift of the port** (`vertexPortLift`),
the ports of the state distinct. -/
theorem rowPortLift_vertex (hP : (p.1.2.2.flatMap Prod.snd).Nodup) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) :
    rowPortLift TL X ((DT).words p) ((DT).addrOf p) (vertexAt p v).2
        (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) k =
      vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k) := by
  simp only [vertexPortLift, portVertex_eq hP hv hk]

/-- **The runs of the coupon nodes at their starting ends are typed from the lifts of their ports under the unit**
(Lemma 14.34; the hypothesis `hcoup` of `hstart_terminal`), when every run of every initial node of the elimination is
typed at the lifts of its row and the reset reads entering the nodes are flagged as reads of the elimination: a
leaving run of a coupon node carries the unit (`derivedDeco_leaveOne`), and so does a flagged entering run. -/
theorem hcoup_of_portsTyped (hF : SegFacts listOne tsrc p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hPT : ∀ z ∈ decoNodesW X NT T DT hpos transportLabel coreOf rail nodeMarks rdF p,
      PortsTypedL TL X ((DT).words p) st tw ((DT).prog p) ((DT).segsOf p) ((DT).addrOf p) ν
        (decoLift X NT T DT hpos transportLabel coreOf rail nodeMarks rdF TL p z.1) z)
    (hrd : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
      readAt NT DT p (portOf p v k) i = true → leavesAt DT p (portOf p v k) i = false →
        (rdF p (portOf p v k)).getD i false = true) :
    ∀ v < p.1.2.2.length, (∃ l, (vertexAt p v).1 = .inl l) → ∀ k < (vertexAt p v).2.length,
      ∀ i < portLen p (portOf p v k), CutStart NT DT rail listOne tsrc p (.term v k i) →
        SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
          (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1 := by
  intro v hv hl k hk i hi hs
  obtain ⟨l, hl⟩ := hl
  obtain ⟨b, leaf, h⟩ := stRun_vertex (rdF := rdF) (nodeMarks := nodeMarks) hF hPT hv hk hi
  rw [rowPortLift_vertex hP hv hk] at h
  have hl1 : ((DT).portSegs p (portOf p v k)).length = portLen p (portOf p v k) :=
    length_portSegs_terminal' hF (port_mem_ribbons hF hv hk)
  have hil : i < ((DT).portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  obtain ⟨s, hsI⟩ : ∃ s, ((DT).portSegs p (portOf p v k))[i] = s := ⟨_, rfl⟩
  have hsm : s ∈ (DT).portSegs p (portOf p v k) := by
    rw [← hsI]
    exact List.getElem_mem hil
  have hsq : (portSegsAt ((DT).segsAt p) ((DT).addrOf p) (portOf p v k))[i]? = some s := by
    rw [← hsI]
    exact List.getElem?_eq_getElem hil
  have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
    rw [portOf_eq p hk]
    exact List.getElem?_eq_getElem hk
  have hlv : leavesAt DT p (portOf p v k) i = s.2.2.1 := by
    rw [leavesAt_of_unit DT p (len_portSegs_terminal _) hil, List.getD_eq_getElem _ _ hil, hsI]
  have hone :
      ((nodePortsDeco (DT).addrOf (DT).segsAt (DT).memOf rdF p (vertexAt p v)).getD k []).getD i .one = .one := by
    show ((enterFrames (portSegsAt ((DT).segsAt p) ((DT).addrOf p)) (rdF p) 0 (vertexAt p v).2
      (runsDeco ((DT).segsAt p) ((DT).addrOf p) ((DT).memOf p (vertexAt p v)) (vertexAt p v).2)).getD k []).getD i
        .one = .one
    refine enterFrames_one_of_start _ _ 0 _ _ (forall₂_runsDeco _ _ _ _) hq hsq ?_
    cases hd : s.2.2.1
    · refine Or.inr ⟨rfl, hrd v hv k hk i hi ?_ (hlv.trans hd)⟩
      rcases hs with h1 | h1
      · rw [hlv, hd] at h1
        exact absurd h1 (by decide)
      · exact h1
    · refine Or.inl ⟨rfl, ?_⟩
      rw [runsDeco_getD _ _ _ hq hsq]
      exact derivedDeco_leaveOne NT _ p (vertexAt p v) l hl s
        (List.mem_flatMap.mpr ⟨portOf p v k, portOf_mem p hk, hsm⟩) hd
  rw [hone] at h
  exact h

/-- **The starting ends of the owners off the rails are typed in their recipes by the unit** (Lemma 14.34; the
hypothesis `hown` of `hstart_terminal`), when every run of every initial node of the elimination is typed at the lifts
of its row, the reset reads entering the nodes are flagged as reads of the elimination, and every starting end of an
owner off the rails is the target end of an entering run or is typed in its recipe by the unit: at the target end of
an entering run, the starting end is the end of a reset read, so its run carries the unit and is typed, and so is the
end (`segTyped_iff_endTyped`). -/
theorem hown_of_portsTyped
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hS : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      OwnerWalkShape TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) ((DT).prog p) ((DT).segsAt p) ((DT).addrOf p)
        ((DT).segsAt p) p.1.1 listOne tsrc rail r (vertexAt p v).2)
    (hPT : ∀ z ∈ decoNodesW X NT T DT hpos transportLabel coreOf rail nodeMarks rdF p,
      PortsTypedL TL X ((DT).words p) st tw ((DT).prog p) ((DT).segsOf p) ((DT).addrOf p) ν
        (decoLift X NT T DT hpos transportLabel coreOf rail nodeMarks rdF TL p z.1) z)
    (hrd : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
      readAt NT DT p (portOf p v k) i = true → leavesAt DT p (portOf p v k) i = false →
        (rdF p (portOf p v k)).getD i false = true)
    (hanc : ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        (∃ k i, ∃ _ : k < (vertexAt p v).2.length,
          i < (portSegsAt ((DT).segsAt p) ((DT).addrOf p) (vertexAt p v).2[k]).length ∧
          RunEnt ((DT).entOf p) (vertexAt p v).2 k i ∧
          (x, b) = runEnd ((DT).addrOf p) ((DT).segsAt p) p.1.1 r (vertexAt p v).2 k i) ∨
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b)) :
    ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b) := by
  intro x b v r hown hx hrl hs
  rcases hanc x b v r hown hx hrl hs with ⟨k, i, hk, hi, hent, heq⟩ | h
  · obtain ⟨hv, hr, -⟩ := ownerOf_spec hown
    have hF := hB.segs
    have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
    have hSv := hS v hv r hr
    have hpk : (vertexAt p v).2[k] = portOf p v k := (portOf_eq p hk).symm
    have hl1 : ((DT).portSegs p (portOf p v k)).length = portLen p (portOf p v k) :=
      length_portSegs_terminal' hF (port_mem_ribbons hF hv hk)
    have hil : i < ((DT).portSegs p (portOf p v k)).length := by
      rw [hpk] at hi
      exact hi
    have hi' : i < portLen p (portOf p v k) := by rw [← hl1]; exact hil
    -- the run enters the owner
    have hlvF : leavesAt DT p (portOf p v k) i = false := by
      have he' : (((DT).portSegs p (portOf p v k)).map fun s => !s.2.2.1).getD i false = true := hent
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil] at he'
      simp only [Option.map_some, Option.getD_some, Bool.not_eq_eq_eq_not, Bool.not_true] at he'
      rw [leavesAt_of_unit DT p (len_portSegs_terminal _) hil, List.getD_eq_getElem _ _ hil]
      exact he'
    -- the starting end is the end of a reset read
    obtain ⟨hlt, -⟩ := exposedEnd_owner hPF hv hr hk hi'
    have hoff : ((((vertexAt p v).2.take k).flatMap (portSegsAt ((DT).segsAt p) ((DT).addrOf p))).length) =
        portOffset p v k := by
      rw [List.length_flatMap]
      exact sum_portSegs_terminal hF hv k
    have hE : (x, b) = (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] := by
      rw [heq]
      show (Expr.tgtEnds p.1.1 r).getD ((((vertexAt p v).2.take k).flatMap
        (portSegsAt ((DT).segsAt p) ((DT).addrOf p))).length + i) ((0, 0), false) = _
      rw [hoff, List.getD_eq_getElem _ _ hlt]
    have hrec : recPort p x b = some (v, k, i) := by
      have h := recPort_tgt hPF hv hr hk hi' hlt
      rw [← hE] at h
      exact h
    have hout : Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (x, b) = false := by
      rw [hE, outOwner_terminal (rail := rail) hF hB.coupons hv hr hk hi' hlt]
      exact hlvF
    have hread : readAt NT DT p (portOf p v k) i = true := by
      by_contra hne
      simp only [CutStart, hown] at hs
      exact hs.2 ⟨(v, k, i), hrec, hout, by simpa using hne⟩
    -- the run carries the unit and is typed
    obtain ⟨b0, leaf, h⟩ := stRun_vertex (rdF := rdF) (nodeMarks := nodeMarks) hF hPT hv hk hi'
    obtain ⟨s, hsI⟩ : ∃ s, ((DT).portSegs p (portOf p v k))[i] = s := ⟨_, rfl⟩
    have hsq : (portSegsAt ((DT).segsAt p) ((DT).addrOf p) (portOf p v k))[i]? = some s := by
      rw [← hsI]
      exact List.getElem?_eq_getElem hil
    have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
      rw [portOf_eq p hk]
      exact List.getElem?_eq_getElem hk
    have hsd : s.2.2.1 = false := by
      have h' := hlvF
      rw [leavesAt_of_unit DT p (len_portSegs_terminal _) hil, List.getD_eq_getElem _ _ hil, hsI] at h'
      exact h'
    have hone : ((nodePortsDeco (DT).addrOf (DT).segsAt (DT).memOf rdF p (vertexAt p v)).getD k []).getD i .one =
        .one := by
      show ((enterFrames (portSegsAt ((DT).segsAt p) ((DT).addrOf p)) (rdF p) 0 (vertexAt p v).2
        (runsDeco ((DT).segsAt p) ((DT).addrOf p) ((DT).memOf p (vertexAt p v)) (vertexAt p v).2)).getD k []).getD i
          .one = .one
      exact enterFrames_one_of_start _ _ 0 _ _ (forall₂_runsDeco _ _ _ _) hq hsq
        (Or.inr ⟨hsd, hrd v hv k hk i hi' hread hlvF⟩)
    rw [hone] at h
    rw [portOf_eq p hk] at h
    have hT := (segTyped_iff_endTyped TL X ((DT).words p) ((DT).prog p) ((DT).addrOf p) ((DT).segsAt p) NT ((DT).raOf p)
      ((DT).cutsAt p) st tw ((DT).segsAt p) p.1.1 hSv.nodup hSv.len hSv.segLen hSv.words (vertexAt p v).2 hSv.out
      hSv.keys hSv.spell hSv.one hk hi (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1).mpr h
    rw [heq]
    exact hT
  · exact h

end Starts

end CutGraph

end SymPlGH.Record.Direct
