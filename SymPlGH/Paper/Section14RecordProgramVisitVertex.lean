module

public import SymPlGH.Paper.Section14RecordProgramVisitFaces

/-!
# The vertex trees after the visit by machines (proof of Theorem 14.10, `The diagram`)

The key of the crossing on the leg of a corner leaf (`WBVisitKeys.leafKey`) is read in a table of the visited
corners that are not roots (`leafKey_eq_lookup`), so the trees after the visit are the fold `vlTreeP` with that
table (`vertexTreeP`); with the stretches and faces after the visit they give the record the contents are folded on
(`visitStartP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run filterWithProgram
  filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run notP notP_run)

theorem find?_map_eq_lookup (p : ℕ → Bool) (g h : ℕ → ℕ) (c : ℕ) : ∀ l : List ℕ,
    (l.find? fun x => p x && g x == c).map h = ((l.filter p).map fun x => (g x, h x)).lookup c
  | [] => rfl
  | a :: l => by
    by_cases hp : p a
    · by_cases hg : g a = c
      · simp [List.find?_cons, hp, hg, List.filter_cons, List.lookup]
      · have hb : (c == g a) = false := beq_false_of_ne (Ne.symm hg)
        have hb' : (g a == c) = false := beq_false_of_ne hg
        simp only [List.find?_cons, hp, Bool.true_and, hb', List.filter_cons, ite_true, List.map_cons,
          List.lookup, hb]
        exact find?_map_eq_lookup p g h c l
    · simp only [List.find?_cons, hp, Bool.false_and, List.filter_cons, Bool.false_eq_true, ite_false]
      exact find?_map_eq_lookup p g h c l

/-- The table of the keys of the corner leaves: the visited corners that are not roots, with their names. -/
def WBVisitKeys.leafTable (r : Record) (V : WBVisitKeys) : VlTab :=
  ((List.range r.graph.count).filter fun x => V.visited r x && !WBVisitKeys.isRoot r x).map
    fun x => (r.graph.cornerNames.getD x 0, V.cornerKey x)

theorem leafKey_eq_lookup (r : Record) (V : WBVisitKeys) (c : ℕ) : V.leafKey r c = (V.leafTable r).lookup c := by
  unfold WBVisitKeys.leafKey WBVisitKeys.leafTable
  have := find?_map_eq_lookup (fun x => V.visited r x && !WBVisitKeys.isRoot r x)
    (fun x => r.graph.cornerNames.getD x 0) V.cornerKey c (List.range r.graph.count)
  rw [← this]

namespace VisitMachines

variable {J : Type} {eJ : BitEncoding J} {r : Program J Record eJ recordData} {V : J → WBVisitKeys}
  (W : VisitMachines r V)

/-- **The table of the keys of the corner leaves**, by a machine. -/
def leafTableP : Program J VlTab eJ vlTabBits :=
  let x : Program (ℕ × J) ℕ (prodBitEncoding NB eJ) NB := entProgram NB
  mapWithProgram (filterWithProgram (shapeDartsP r) (SymPlGH.Record.Direct.CompileProg.andP (W.liftV.visitedVP x)
      (notP (isRootP (inProgram r) x))))
    ((mbCnameP (inProgram r) x).fanout (addP (inProgram W.b) x))

theorem leafTableP_run (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.leafTableP).run j = (V j).leafTable (r.run j) := by
  have hm : min (r.run j).graph.count ((r.run j).graph.left.length + 1) = (r.run j).graph.count := Nat.min_eq_left hj
  unfold WBVisitKeys.leafTable
  simp only [leafTableP, mapWithProgram_run, filterWithProgram_run, shapeDartsP_run, hm]
  rw [List.map_congr_left (g := fun x => ((r.run j).graph.cornerNames.getD x 0, (V j).cornerKey x))]
  · congr 1
    apply List.filter_congr
    intro x _
    simp only [SymPlGH.Record.Direct.CompileProg.andP_run, notP_run, isRootP_run, inProgram_run, entProgram_run]
    rw [W.liftV.visitedVP_run (entProgram NB) (x, j) hj]
    rfl
  · intro x _
    simp [mbCnameP_run, W.b_run, WBVisitKeys.cornerKey, liftV]

/-- **A vertex tree after the visit** (`WBVisitKeys.vertexTree`). -/
def vertexTreeP (v : Program J (ℕ × RTree) eJ vtreeBits) : Program J (ℕ × RTree) eJ vtreeBits :=
  let v1 := (projectFirst NB rtreeBits).comp v
  let T := vlTreeP.comp (((projectSecond NB rtreeBits).comp v).fanout (W.kQ.fanout (W.PQ.fanout W.leafTableP)))
  v1.fanout (ifProgram (W.visitedVP v1) (crossTreeP (addP W.b v1) W.PQ T) T)

theorem vertexTreeP_run (v : Program J (ℕ × RTree) eJ vtreeBits) (j : J)
    (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.vertexTreeP v).run j = (V j).vertexTree (r.run j) (v.run j) := by
  have hl : (fun c => ((V j).leafTable (r.run j)).lookup c) = (V j).leafKey (r.run j) := by
    funext c; rw [leafKey_eq_lookup]
  unfold WBVisitKeys.vertexTree
  simp only [vertexTreeP, Program.fanout_run, Program.comp_run, projectFirst_run, ifProgram_run, W.visitedVP_run _ j hj,
    crossTreeP_run, addP_run, W.b_run, W.PQ_run, vlTreeP_run, projectSecond_run, W.kQ_run, W.leafTableP_run j hj,
    vlTree, hl, WBVisitKeys.cornerKey]

/-- **The record the contents are folded on**: the vertex trees, stretches and faces after the visit. -/
def visitStartP : Program J Record eJ recordData :=
  recordP (graphP r) (mapWithProgram (vertexTreesP r) (W.liftV.vertexTreeP (entProgram vtreeBits)))
    (mapWithProgram (stretchesP r) (W.liftV.stretchAfterP (entProgram stretchBits)))
    (mapWithProgram (facesP r) (W.liftV.faceAfterP (entProgram faceBits)))
    (programP r) (exprsP r) (formsP r) (qP r)

theorem visitStartP_run (j : J) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (W.visitStartP).run j = { r.run j with
      vertexTrees := (r.run j).vertexTrees.map ((V j).vertexTree (r.run j))
      stretches := (r.run j).stretches.map ((V j).stretchAfter (r.run j))
      faces := (r.run j).faces.map ((V j).faceAfter (r.run j)) } := by
  simp only [visitStartP, recordP_run, graphP_run, mapWithProgram_run, vertexTreesP_run, stretchesP_run, facesP_run,
    programP_run, exprsP_run, formsP_run, qProgram_run]
  congr 1
  · apply List.map_congr_left; intro v _
    exact W.liftV.vertexTreeP_run (entProgram vtreeBits) (v, j) hj
  · apply List.map_congr_left; intro s _
    exact W.liftV.stretchAfterP_run (entProgram stretchBits) (s, j) hj
  · apply List.map_congr_left; intro f _
    exact W.liftV.faceAfterP_run (entProgram faceBits) (f, j) hj

end VisitMachines

end SymPlGH.Paper.Section14Record
