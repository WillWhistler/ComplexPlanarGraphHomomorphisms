module

public import SymPlGH.Paper.Section14RecordProgramShadedGrafts
public import SymPlGH.Paper.Section14RecordMoveShadedLeaf

/-!
# The parts of the shaded bigon by machines (proof of Lemma 14.23)

Machines for the parts of the shaded bigon and of the shaded doubled leaf read on a record (`Record.sbParts`,
`Record.slParts`): the darts of the bigon, the bound of the keys, the vertex trees of its ends re-rooted with the
keys on their paths, the stretches, the program with the strings of the stretches, the two grafts and the normal
forms of the two new trees. The inverse of the rotation is read on the first darts of the rotation, so the machines
compute the parts on records of the shape of the run (`opShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run dropP dropP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run enumProgram enumProgram_run
  idxOfProgram idxOfProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  notP notP_run)

theorem sbKeyBound_eq_keyBound (r : Record) : r.sbKeyBound = r.keyBound := rfl

/-- The encoding of a re-rooted vertex tree with the keys of its path. -/
abbrev rvBits : BitEncoding ((ℕ × RTree) × List ℕ) := prodBitEncoding vtreeBits LNB

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-! ## The darts -/

/-- The dart of the bigon at its left vertex. -/
def sbE₁P : Program I ℕ eI NB := ifProgram (shoreAtP r d) (FP (graphP r) d) d
/-- The dart of the bigon at its right vertex. -/
def sbE₂P : Program I ℕ eI NB := FP (graphP r) (sbE₁P r d)
/-- The corner `Q_y`. -/
def sbQP : Program I ℕ eI NB := RP (graphP r) (sbE₁P r d)
/-- The corner `P_x`. -/
def sbPP : Program I ℕ eI NB := RP (graphP r) (sbE₂P r d)

@[simp] theorem sbE₁P_run (i : I) : (sbE₁P r d).run i = (r.run i).graph.sbE₁ (d.run i) := by
  simp [sbE₁P, DartCode.sbE₁]
@[simp] theorem sbE₂P_run (i : I) : (sbE₂P r d).run i = (r.run i).graph.sbE₂ (d.run i) := by
  simp [sbE₂P, DartCode.sbE₂]
@[simp] theorem sbQP_run (i : I) : (sbQP r d).run i = (r.run i).graph.sbQ (d.run i) := by
  simp [sbQP, DartCode.sbQ]
@[simp] theorem sbPP_run (i : I) : (sbPP r d).run i = (r.run i).graph.sbP (d.run i) := by
  simp [sbPP, DartCode.sbP]

/-- The name of the corner at a dart. -/
def sbCnameP (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x (cornerNamesListP r) 0

@[simp] theorem sbCnameP_run (x : Program I ℕ eI NB) (i : I) :
    (sbCnameP r x).run i = (r.run i).graph.sbCname (x.run i) := by
  simp [sbCnameP, DartCode.sbCname]

theorem lpre_eq_sbLinv (c : DartCode) (x : ℕ) : c.Lpre x = c.sbLinv x := rfl

/-! ## The vertex trees -/

theorem sameCycle_decide (r : Record) (i j : ℕ) :
    decide (r.graph.SameCycle r.graph.L i j) = decide (j ∈ r.graph.orbit r.graph.L i) := by
  rw [← atVertex_eq]
  show decide ((List.range (r.graph.count + 1)).any (fun k => r.graph.L^[k] i == j) = true) = _
  rw [Bool.decide_eq_true]
  rfl

/-- **The index of the vertex tree at the vertex of a dart.** -/
def vertexIdxP (e : Program I ℕ eI NB) : Program I ℕ eI NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (vertexTreesP r) (ifProgram (memP (inProgram e) (orbitLP (graphP (inProgram r))
    ((projectFirst NB rtreeBits).comp (entProgram vtreeBits)))) (natProgram 1) (natProgram 0)))

theorem vertexIdxP_run (e : Program I ℕ eI NB) (i : I) :
    (vertexIdxP r e).run i =
      (r.run i).vertexTrees.findIdx fun v => decide ((r.run i).graph.SameCycle (r.run i).graph.L v.1 (e.run i)) := by
  rw [findIdx_eq_idxOf_ones]
  simp only [vertexIdxP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, memP_run, inProgram_run, orbitLP_run, graphP_run,
    Program.comp_run, Function.comp_apply, entProgram_run, projectFirst_run, sameCycle_decide, vertexTreesP_run]

/-- **A vertex tree seen from the corner of a dart**, with the keys of the path (`sbRerootAt`). -/
def sbRerootAtP (B : Program I ℕ eI NB) (v : Program I (ℕ × RTree) eI vtreeBits) (x : Program I ℕ eI NB) :
    Program I ((ℕ × RTree) × List ℕ) eI rvBits :=
  let t : Program I RTree eI rtreeBits := (projectSecond NB rtreeBits).comp v
  let v1 : Program I ℕ eI NB := (projectFirst NB rtreeBits).comp v
  ifProgram (eqP v1 x) (v.fanout (constant _ LNB []))
    ((x.fanout (rerootInP.comp ((t.fanout (B.fanout (sbCnameP r x))).fanout (cornerTreeP (sbCnameP r v1))))).fanout
      (pathKeysP.comp (t.fanout (sbCnameP r x))))

theorem sbRerootAtP_run (B : Program I ℕ eI NB) (v : Program I (ℕ × RTree) eI vtreeBits) (x : Program I ℕ eI NB)
    (i : I) : (sbRerootAtP r B v x).run i = sbRerootAt (r.run i).graph (B.run i) (v.run i) (x.run i) := by
  simp only [sbRerootAtP, ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    projectSecond_run, Program.fanout_run, constant_run, rerootInP_run, sbCnameP_run, cornerTreeP_run,
    pathKeysP_run, sbRerootAt]
  by_cases h : (v.run i).1 = x.run i <;> simp [h]

/-- The vertex tree of an end of the bigon, from the dart of the bigon at it and its corner. -/
def sbEndP (e corner : Program I ℕ eI NB) : Program I ((ℕ × RTree) × List ℕ) eI rvBits :=
  sbRerootAtP r (keyBoundP r) (getDP (vertexIdxP r e) (vertexTreesP r) (0, .equality .nil))
    (lpreP r (lpreP r corner))

theorem sbEndP_run (e corner : Program I ℕ eI NB) (i : I)
    (hs : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (sbEndP r e corner).run i = sbRerootAt (r.run i).graph (r.run i).sbKeyBound
      ((r.run i).vertexTrees.getD ((r.run i).vertexTrees.findIdx fun v =>
        decide ((r.run i).graph.SameCycle (r.run i).graph.L v.1 (e.run i))) (0, .equality .nil))
      ((r.run i).graph.sbLinv ((r.run i).graph.sbLinv (corner.run i))) := by
  have h1 := lpreP_run r corner i hs
  have h2 := lpreP_run r (lpreP r corner) i hs
  simp only [sbEndP, sbRerootAtP_run, keyBoundP_run, getDP_run, vertexTreesP_run, vertexIdxP_run, h2, h1,
    sbKeyBound_eq_keyBound, lpre_eq_sbLinv]

end Parts

end SymPlGH.Paper.Section14Record
