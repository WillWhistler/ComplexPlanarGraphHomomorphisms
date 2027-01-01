module

public import SymPlGH.Even.Direct.Replay.ReplayLiveFinal
public import SymPlGH.Even.Direct.Cut.CutGraphCombined

/-!
# The starts of the compiled state at the variable offsets of the tracking elimination

Lemma 14.34. The variables of a node of the elimination are
those of its vertices, each placed after the variables of the nodes before it by the tensor products.

The elimination with the starts (`eliminateM`) and the tracking elimination (`eliminateKt`) read the rows only, so they
are the projections of one run on pairs (`eliminateMT`, `eliminateMT_proj`). Along it every node keeps its variable
starts equal to those of its vertices at their variable offsets (`MarksAt`): a rotation and a cap keep the starts and
the offsets, and a tensor product places those of its second factor after the variables of the first in both. So the
variable starts of the compiled state are the starts of its vertices, each shifted by the variable offset of the vertex
in the tracking elimination, in the order of the elimination (`finalM_marks_finalKt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The starts of the vertices at their offsets -/

/-- **The variable starts of the vertices at their offsets**: for every vertex with its variable offset, in order, the
variable starts `B v` of the vertex, every variable shifted by the offset. -/
def marksAtOffsets (B : ℕ → List ((ℕ × ℕ) × ℕ)) (offs : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  offs.flatMap fun vo => (B vo.1).map fun s => (s.1, s.2 + vo.2)

/-- The marks at concatenated offsets are the concatenated marks. -/
theorem marksAtOffsets_append (B : ℕ → List ((ℕ × ℕ) × ℕ)) (xs ys : List (ℕ × ℕ)) :
    marksAtOffsets B (xs ++ ys) = marksAtOffsets B xs ++ marksAtOffsets B ys :=
  List.flatMap_append

/-- The marks at shifted offsets are the shifted marks. -/
theorem marksAtOffsets_shift (B : ℕ → List ((ℕ × ℕ) × ℕ)) (n : ℕ) :
    ∀ ys : List (ℕ × ℕ), marksAtOffsets B (ys.map fun t => (t.1, t.2 + n)) =
      (marksAtOffsets B ys).map fun s => (s.1, s.2 + n)
  | [] => rfl
  | y :: ys => by
      have ih := marksAtOffsets_shift B n ys
      simp only [marksAtOffsets, List.map_cons, List.flatMap_cons, List.map_append, List.map_map] at ih ⊢
      rw [ih]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      omega

/-- The marks at the single offset `(v, 0)` are the marks of `v`. -/
theorem marksAtOffsets_single (B : ℕ → List ((ℕ × ℕ) × ℕ)) (v : ℕ) : marksAtOffsets B [(v, 0)] = B v := by
  simp [marksAtOffsets]

/-! ## The two runs on pairs -/

/-- A node of the two runs: the instrumented node with its starts, and the tracked node. -/
abbrev NodeMT (R : RecordDatum L) := (NodeW R × StartMarks) × NodeKt R

section Pairs

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (segs : ℕ → List (ℕ × Bool))
  (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The fusion of two nodes of the two runs. -/
def fuseMT (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeMT R) : List (ℕ × Bool) × NodeMT R :=
  ((fuseNodesM segs ent e0 addr e b (x.1, x.2.1) (y.1, y.2.1)).1,
    ((fuseNodesM segs ent e0 addr e b (x.1, x.2.1) (y.1, y.2.1)).2,
      (fuseNodesKt NT Dd p e0 addr e b (x.1, x.2.2) (y.1, y.2.2)).2))

/-- The cap of a loop of the two runs. -/
def capLoopMT (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeMT R) : List (ℕ × Bool) × NodeMT R :=
  ((capLoopM segs ent e0 addr e b (x.1, x.2.1)).1,
    ((capLoopM segs ent e0 addr e b (x.1, x.2.1)).2, (capLoopKt NT Dd p e0 addr e b (x.1, x.2.2)).2))

/-- One step of the elimination of the two runs. -/
def elimStepMT (nodes : List (List (ℕ × Bool) × NodeMT R)) : List (List (ℕ × Bool) × NodeMT R) :=
  match fuseSplit nodes with
  | some (q, x, y, rest) => fuseMT NT Dd p segs ent e0 addr q.1 q.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (q, x, rest) => capLoopMT NT Dd p segs ent e0 addr q.1 q.2 x :: rest
    | none => nodes

/-- `k` steps of the elimination of the two runs. -/
def eliminateMT : ℕ → List (List (ℕ × Bool) × NodeMT R) → List (List (ℕ × Bool) × NodeMT R)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateMT k (elimStepMT NT Dd p segs ent e0 addr nodes)

/-- The projection of the two runs on the instrumented nodes with their starts. -/
abbrev projMarks (x : List (ℕ × Bool) × NodeMT R) : List (ℕ × Bool) × (NodeW R × StartMarks) := (x.1, x.2.1)

/-- The projection of the two runs on the tracked nodes. -/
abbrev projTrack (x : List (ℕ × Bool) × NodeMT R) : List (ℕ × Bool) × NodeKt R := (x.1, x.2.2)

/-- The row of fused nodes with marks, in closed form. -/
theorem fuseNodesM_fst (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    (fuseNodesM segs ent e0 addr e b x y).1 =
      ((x.1.rotate (x.1.idxOf (e, b) + 1) ++ y.1.rotate (y.1.idxOf (e, !b))).rotate
        ((x.1.rotate (x.1.idxOf (e, b) + 1)).length - 1)).drop 2 := by
  have h := congrArg Prod.fst (fuseNodesM_map segs ent e0 addr e b x y)
  simp only [mapSnd] at h
  rw [h, fuseNodesW_fst]

/-- Capping a loop of a node with marks drops the two capped ports. -/
theorem capLoopM_fst (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × (NodeW R × StartMarks)) :
    (capLoopM segs ent e0 addr e b x).1 = (x.1.rotate (x.1.idxOf (e, b))).drop 2 := by
  have h := congrArg Prod.fst (capLoopM_map segs ent e0 addr e b x)
  simp only [mapSnd] at h
  rw [h, capLoopW_fst]

/-- **One step of the two runs projects to one step of each run.** -/
theorem elimStepMT_proj (nodes : List (List (ℕ × Bool) × NodeMT R)) :
    (elimStepMT NT Dd p segs ent e0 addr nodes).map projMarks = elimStepM segs ent e0 addr (nodes.map projMarks) ∧
      (elimStepMT NT Dd p segs ent e0 addr nodes).map projTrack = elimStepKt NT Dd p e0 addr (nodes.map projTrack) := by
  have hM : nodes.map projMarks = nodes.map (mapSnd Prod.fst) := rfl
  have hK : nodes.map projTrack = nodes.map (mapSnd Prod.snd) := rfl
  unfold elimStepMT elimStepM elimStepKt
  rw [hM, hK, fuseSplit_mapSnd, fuseSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · simp only [Option.map_none]
    rw [capSplit_mapSnd, capSplit_mapSnd]
    rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · simp
    · simp only [Option.map_some, List.map_cons]
      refine ⟨rfl, ?_⟩
      congr 1
      show (_, _) = _
      refine Prod.ext ?_ rfl
      simp only [capLoopMT]
      rw [capLoopM_fst, capLoopKt_fst]
  · simp only [Option.map_some, List.map_cons]
    refine ⟨rfl, ?_⟩
    congr 1
    show (_, _) = _
    refine Prod.ext ?_ rfl
    simp only [fuseMT]
    rw [fuseNodesM_fst, fuseNodesKt_fst]

/-- **The two runs project to the two eliminations.** -/
theorem eliminateMT_proj : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeMT R)),
    (eliminateMT NT Dd p segs ent e0 addr k nodes).map projMarks = eliminateM segs ent e0 addr k (nodes.map projMarks) ∧
      (eliminateMT NT Dd p segs ent e0 addr k nodes).map projTrack = eliminateKt NT Dd p e0 addr k (nodes.map projTrack)
  | 0, nodes => ⟨rfl, rfl⟩
  | k + 1, nodes => by
      obtain ⟨h1, h2⟩ := elimStepMT_proj NT Dd p segs ent e0 addr nodes
      obtain ⟨g1, g2⟩ := eliminateMT_proj k (elimStepMT NT Dd p segs ent e0 addr nodes)
      exact ⟨by rw [eliminateMT, eliminateM, g1, h1], by rw [eliminateMT, eliminateKt, g2, h2]⟩

/-! ## The starts at the offsets along the two runs -/

variable (B : ℕ → List ((ℕ × ℕ) × ℕ))

/-- **The starts of a node of the two runs are those of its vertices at their offsets**: its two expressions agree, the
variable starts of the instrumented node are the starts `B v` of the vertices of the tracked node at their variable
offsets, and no start lies at a turn slot. -/
def MarksAt (x : NodeMT R) : Prop :=
  x.1.1.1 = x.2.1 ∧ x.1.2.1 = marksAtOffsets B x.2.2.2.2.2 ∧ x.1.2.2 = []

/-- **A rotation keeps the starts at the offsets**, with the rows of the two runs. -/
theorem marksAt_rotK : ∀ (k : ℕ) (row : List (ℕ × Bool)) (x : NodeMT R), MarksAt B x →
    (rotKM segs e0 addr k (row, x.1)).1 = (rotKKt e0 addr k (row, x.2)).1 ∧
      MarksAt B ((rotKM segs e0 addr k (row, x.1)).2, (rotKKt e0 addr k (row, x.2)).2)
  | 0, _, _, h => ⟨rfl, h⟩
  | _ + 1, [], _, h => ⟨rfl, h⟩
  | k + 1, q :: row, x, h => by
      obtain ⟨he, hm, ht⟩ := h
      have h' : MarksAt B ((rotNodeW segs e0 addr q row x.1.1, rotMarks x.1.2), rotNodeKt e0 addr q row x.2) := by
        refine ⟨?_, hm, ?_⟩
        · simp only [rotNodeW_fst, rotNodeKt, he]
        · simp only [rotMarks, ht, List.map_nil]
      have key := marksAt_rotK k (row ++ [q]) _ h'
      simp only [rotKM, rotKKt]
      exact key

/-- **A tensor product keeps the starts at the offsets**: the second factor after the variables of the first. -/
theorem marksAt_tensor {x y : NodeMT R} (hx : MarksAt B x) (hy : MarksAt B y) :
    MarksAt B ((tensorW x.1.1 y.1.1, tensorMarks x.1.1.1 x.1.2 y.1.2), tensorKt x.2 y.2) := by
  obtain ⟨hxe, hxm, hxt⟩ := hx
  obtain ⟨hye, hym, hyt⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [tensorW, tensorKt, hxe, hye]
  · simp only [tensorMarks, tensorKt, marksAtOffsets_append, hxm, hym, hxe, nVars]
    rw [marksAtOffsets_shift]
  · simp only [tensorMarks, hxt, hyt, List.map_nil, List.append_nil]

/-- **A cap keeps the starts at the offsets.** -/
theorem marksAt_cap (p' : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeMT R} (hx : MarksAt B x) :
    MarksAt B ((capNodeW segs e0 addr ent p' row x.1.1, x.1.2), capNodeKt NT Dd p e0 addr p' row x.2) := by
  obtain ⟨he, hm, ht⟩ := hx
  exact ⟨by simp only [capNodeW, capNodeKt, he], hm, ht⟩

/-- **A fusion of two nodes of the two runs keeps the starts at the offsets.** -/
theorem marksAt_fuseMT (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeMT R} (hx : MarksAt B x.2)
    (hy : MarksAt B y.2) : MarksAt B (fuseMT NT Dd p segs ent e0 addr e b x y).2 := by
  obtain ⟨hxr, hx'⟩ := marksAt_rotK segs e0 addr B (x.1.idxOf (e, b) + 1) x.1 x.2 hx
  obtain ⟨hyr, hy'⟩ := marksAt_rotK segs e0 addr B (y.1.idxOf (e, !b)) y.1 y.2 hy
  have htens := marksAt_tensor B hx' hy'
  obtain ⟨htr, ht'⟩ := marksAt_rotK segs e0 addr B
    ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).1.length - 1)
    ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).1 ++
      (rotKM segs e0 addr (y.1.idxOf (e, !b)) (y.1, y.2.1)).1) _ htens
  have hcap := marksAt_cap NT Dd p segs ent e0 addr B (e, !b)
    ((rotKM segs e0 addr ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).1.length - 1)
      ((rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).1 ++
        (rotKM segs e0 addr (y.1.idxOf (e, !b)) (y.1, y.2.1)).1,
        (tensorW (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).2.1
            (rotKM segs e0 addr (y.1.idxOf (e, !b)) (y.1, y.2.1)).2.1,
          tensorMarks (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).2.1.1
            (rotKM segs e0 addr (x.1.idxOf (e, b) + 1) (x.1, x.2.1)).2.2
            (rotKM segs e0 addr (y.1.idxOf (e, !b)) (y.1, y.2.1)).2.2))).1.drop 2) ht'
  simp only [fuseMT, fuseNodesM, fuseNodesKt]
  rw [← hxr, ← hyr, ← htr]
  exact hcap

/-- **A cap of a loop of the two runs keeps the starts at the offsets.** -/
theorem marksAt_capLoopMT (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeMT R} (hx : MarksAt B x.2) :
    MarksAt B (capLoopMT NT Dd p segs ent e0 addr e b x).2 := by
  obtain ⟨hxr, hx'⟩ := marksAt_rotK segs e0 addr B (x.1.idxOf (e, b)) x.1 x.2 hx
  have hcap := marksAt_cap NT Dd p segs ent e0 addr B (e, !b)
    ((rotKM segs e0 addr (x.1.idxOf (e, b)) (x.1, x.2.1)).1.drop 2) hx'
  simp only [capLoopMT, capLoopM, capLoopKt]
  rw [← hxr]
  exact hcap

/-- **A step of the two runs keeps the starts at the offsets.** -/
theorem marksAt_elimStepMT (nodes : List (List (ℕ × Bool) × NodeMT R)) (h : ∀ z ∈ nodes, MarksAt B z.2) :
    ∀ z ∈ elimStepMT NT Dd p segs ent e0 addr nodes, MarksAt B z.2 := by
  unfold elimStepMT
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact marksAt_capLoopMT NT Dd p segs ent e0 addr B q.1 q.2 (h x (perm.mem_iff.mpr List.mem_cons_self))
      · exact h z (perm.mem_iff.mpr (List.mem_cons_of_mem _ hz))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact marksAt_fuseMT NT Dd p segs ent e0 addr B q.1 q.2 (h x (perm.mem_iff.mpr List.mem_cons_self))
        (h y (perm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))

/-- **The two runs keep the starts at the offsets.** -/
theorem marksAt_eliminateMT : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeMT R)),
    (∀ z ∈ nodes, MarksAt B z.2) → ∀ z ∈ eliminateMT NT Dd p segs ent e0 addr k nodes, MarksAt B z.2
  | 0, _, h => h
  | k + 1, nodes, h =>
      marksAt_eliminateMT k _ (marksAt_elimStepMT NT Dd p segs ent e0 addr B nodes h)

/-- **The closure keeps the starts at the offsets.** -/
theorem marksAt_closeNodes : ∀ nodes : List (List (ℕ × Bool) × NodeMT R), (∀ z ∈ nodes, MarksAt B z.2) →
    MarksAt B (closeNodesM e0 (nodes.map projMarks), closeNodesKt e0 (nodes.map projTrack))
  | [], _ => ⟨rfl, rfl, rfl⟩
  | z :: rest, h => by
      have hz := h z List.mem_cons_self
      have hr := marksAt_closeNodes rest fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
      exact marksAt_tensor B (x := z.2) (y := (closeNodesM e0 (rest.map projMarks),
        closeNodesKt e0 (rest.map projTrack))) hz hr

end Pairs

/-! ## The starts of the compiled state -/

section Final

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- The rows, expressions and starts of the instrumented nodes with their starts are those of the vertices. -/
theorem nodesFromM_skel (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    (nodesFromM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks p base
        vs).map (fun n => (n.1, n.2.1.1, n.2.2)) =
      vs.map fun v => (v.2, nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v, nodeMarks p v)
  | _, [] => rfl
  | base, v :: vs => by
      have ih := nodesFromM_skel p (base + ((nodePorts p v).map List.length).sum) vs
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons, List.map_cons] at ih ⊢
      rw [ih]

/-- **The initial pairs**: the instrumented nodes with their starts beside the tracked nodes. -/
def initMT (p : MacroState) : List (List (ℕ × Bool) × NodeMT R) :=
  List.zipWith (fun m k => (m.1, (m.2, k.2)))
    (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks p)
    (trackNodes X NT T Dd hpos transportLabel coreOf rail p)

/-- There is one node with marks per vertex. -/
theorem length_stateNodesM (p : MacroState) :
    (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks
      p).length = p.1.2.2.length := by
  have h := congrArg List.length (nodesFromM_skel X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p 0 p.1.2.2)
  simpa only [List.length_map, stateNodesM] using h

/-- The node with marks at an index is the node of the vertex there. -/
theorem getElem_stateNodesM (p : MacroState) {i : ℕ}
    (hi : i < (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried
      nodeMarks p).length) (hi' : i < p.1.2.2.length) :
    (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks
        p)[i].1 = p.1.2.2[i].2 ∧
      (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks
        p)[i].2.1.1 = nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p p.1.2.2[i] ∧
      (stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks
        p)[i].2.2 = nodeMarks p p.1.2.2[i] := by
  have h := congrArg (fun l => l[i]?) (nodesFromM_skel X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p 0 p.1.2.2)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some] at h
  rw [show (nodesFromM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks
      p 0 p.1.2.2)[i]? = some ((stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns
        nodeCarried nodeMarks p)[i]) from List.getElem?_eq_getElem hi] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The tracked starting nodes project to the nodes with marks. -/
theorem initMT_projMarks (p : MacroState) :
    (initMT X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p).map projMarks =
      stateNodesM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) nodePorts nodeTurns nodeCarried nodeMarks p := by
  have hl := length_stateNodesM X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p
  have hk : (trackNodes X NT T Dd hpos transportLabel coreOf rail p).length = p.1.2.2.length := by simp [trackNodes]
  apply List.ext_getElem
  · simp [initMT, hl, hk]
  · intro i h1 h2
    simp only [initMT, List.getElem_map, List.getElem_zipWith]

/-- The tracked starting nodes project to the tracked nodes. -/
theorem initMT_projTrack (p : MacroState) :
    (initMT X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p).map projTrack =
      trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
  have hl := length_stateNodesM X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p
  have hk : (trackNodes X NT T Dd hpos transportLabel coreOf rail p).length = p.1.2.2.length := by simp [trackNodes]
  apply List.ext_getElem
  · simp [initMT, hl, hk]
  · intro i h1 h2
    have hi : i < p.1.2.2.length := by rw [← hk]; exact h2
    obtain ⟨hr, -, -⟩ := getElem_stateNodesM X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p
      (by rw [hl]; exact hi)
      hi
    simp only [initMT, List.getElem_map, List.getElem_zipWith, trackNodes, List.getElem_range, hr]
    rw [vertexAt, List.getD_eq_getElem _ _ hi]

/-- The marks at the offsets of the starting nodes are the marks of their vertices. -/
theorem marksAt_initMT (p : MacroState) (B : ℕ → List ((ℕ × ℕ) × ℕ))
    (hB : ∀ v < p.1.2.2.length, (nodeMarks p (vertexAt p v)).1 = B v)
    (hturn : ∀ v ∈ p.1.2.2, (nodeMarks p v).2 = []) :
    ∀ z ∈ initMT X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p,
      MarksAt B z.2 := by
  intro z hz
  have hl := length_stateNodesM X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p
  have hk : (trackNodes X NT T Dd hpos transportLabel coreOf rail p).length = p.1.2.2.length := by simp [trackNodes]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hi' : i < p.1.2.2.length := by
    simp only [initMT, List.length_zipWith, hl, hk, min_self] at hi
    exact hi
  obtain ⟨-, he, hm⟩ := getElem_stateNodesM X NT T Dd nodePorts nodeTurns nodeCarried nodeMarks p
    (by rw [hl]; exact hi')
    hi'
  have hv : vertexAt p i = p.1.2.2[i] := by rw [vertexAt, List.getD_eq_getElem _ _ hi']
  simp only [initMT, List.getElem_zipWith, trackNodes]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.getElem_map, List.getElem_range]
    rw [he, hv]
  · simp only [List.getElem_map, List.getElem_range, marksAtOffsets_single]
    rw [hm, ← hv, hB i hi']
  · rw [hm]
    exact hturn _ (List.getElem_mem hi')

/-- **The variable starts of the compiled state are the starts of its vertices at the variable offsets of the
tracking elimination** (Lemma 14.34), read through any function `B` giving the starts of every vertex: when
no vertex starts a strand at a turn slot, the variable starts of the compiled state with its starts are, in the order
of the vertices in the tracking elimination, the starts of every vertex, each variable shifted by the variable offset
of the vertex. -/
theorem finalM_marks_offsets (p : MacroState) (B : ℕ → List ((ℕ × ℕ) × ℕ))
    (hB : ∀ v < p.1.2.2.length, (nodeMarks p (vertexAt p v)).1 = B v)
    (hturn : ∀ v ∈ p.1.2.2, (nodeMarks p v).2 = []) :
    (finalM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf nodePorts nodeTurns nodeCarried
        nodeMarks p).2.1 = marksAtOffsets B (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2 := by
  set Z := initMT X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p with hZ
  obtain ⟨hM, hK⟩ := eliminateMT_proj NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
    p.1.ribbonNames.length Z
  have hinv := marksAt_closeNodes (Dd.progOf p).length B
    (eliminateMT NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length Z)
    (marksAt_eliminateMT NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) _ _ Z
      (marksAt_initMT X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p B hB
        hturn))
  rw [hM, hK, initMT_projMarks, initMT_projTrack] at hinv
  exact hinv.2.1

/-- **The variable starts of the compiled state are the starts of its vertices at the variable offsets of the
tracking elimination** (Lemma 14.34): when no vertex starts a strand at a turn slot, the variable starts of
the compiled state with its starts are, in the order of the vertices in the tracking elimination, the starts of every
vertex, each variable shifted by the variable offset of the vertex. -/
theorem finalM_marks_finalKt (p : MacroState) (hturn : ∀ v ∈ p.1.2.2, (nodeMarks p v).2 = []) :
    (finalM X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf nodePorts nodeTurns nodeCarried
        nodeMarks p).2.1 =
      marksAtOffsets (fun v => (nodeMarks p (vertexAt p v)).1)
        (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2 :=
  finalM_marks_offsets X NT T Dd hpos transportLabel coreOf rail nodePorts nodeTurns nodeCarried nodeMarks p _
    (fun _ _ => rfl) hturn

end Final

end CutGraph

end SymPlGH.Record.Direct
