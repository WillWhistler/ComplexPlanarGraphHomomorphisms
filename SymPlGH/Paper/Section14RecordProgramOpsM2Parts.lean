module

public import SymPlGH.Paper.Section14RecordProgramOpsRerootRun
public import SymPlGH.Paper.Section14RecordProgramOpsM2Close
public import SymPlGH.Even.Direct.Core.CoreChordState

/-!
# The parts of the contraction by machines (Lemma 14.8 on records)

Machines for the parts of the contraction read on a record: the darts `m2z`, the dart before a dart in the rotation
(`DartCode.Lpre`, on a record of the shape `opShape`), the bound of the keys (`Record.keyBound`), the vertex tree of a
dart (`Record.treeAt`, its vertex read on the first darts of the rotation), and the vertex tree re-rooted at a dart
(`Record.rerootAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run listMaxProgram
  listMaxProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- The dart of the shaded corner of the vertex `{d, L d}`. -/
def m2zP (d : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (shadedAtP (graphP r) (LP (graphP r) d)) d (LP (graphP r) d)

@[simp] theorem m2zP_run (d : Program I ℕ eI NB) (i : I) : (m2zP r d).run i = (r.run i).m2z (d.run i) := by
  simp [m2zP, Record.m2z]

/-- The darts below the bound of the rotation table, `min count (|left| + 1)` of them. -/
def shapeDartsP : Program I (List ℕ) eI LNB :=
  takeP (countP (graphP r)) (indicesP (appP (leftP (graphP r)) (constant _ LNB [0])))

@[simp] theorem shapeDartsP_run (i : I) :
    (shapeDartsP r).run i = List.range (min (r.run i).graph.count ((r.run i).graph.left.length + 1)) := by
  simp [shapeDartsP]

/-- **The dart before a dart in the rotation.** -/
def lpreP (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let l := flatMapWithProgram (shapeDartsP r) (ifProgram (eqP (LP (graphP (inProgram r)) (entProgram NB)) (inProgram x)) (singleProgram (entProgram NB))
    (constant _ LNB []))
  ifProgram (isNatProgram (lengthProgram l) 0) x (getDP (natProgram 0) l 0)

theorem find?_getD_eq {l : List ℕ} {p : ℕ → Bool} {d : ℕ} :
    (l.find? p).getD d = if (l.filter p).length = 0 then d else (l.filter p).getD 0 0 := by
  rw [← List.head?_filter]
  rcases l.filter p with _ | ⟨a, l'⟩ <;> rfl

theorem lpreP_run (x : Program I ℕ eI NB) (i : I)
    (h : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1) :
    (lpreP r x).run i = (r.run i).graph.Lpre (x.run i) := by
  have hm : min (r.run i).graph.count ((r.run i).graph.left.length + 1) = (r.run i).graph.count :=
    Nat.min_eq_left h
  simp only [lpreP, ifProgram_run, isNatProgram_run, lengthProgram_run, flatMapWithProgram_run, shapeDartsP_run, hm, eqP_run, LP_run,
    graphP_run, inProgram_run, entProgram_run, singleProgram_run, constant_run, getDP_run, natProgram_run, DartCode.Lpre, find?_getD_eq]
  rw [flatMap_ite_eq_filter]
  simp only [decide_eq_true_eq]

/-- The keys of the items of a list of item lists. -/
def itemKeysP (l : Program I (List RItem) eI (listBitEncoding ritemBits)) : Program I (List ℕ) eI LNB :=
  (mapFramedList ((projectFirst NB _).comp (injOutP _ RItem.toFields RItem.toFields_injective))).comp l

@[simp] theorem itemKeysP_run (l : Program I (List RItem) eI (listBitEncoding ritemBits)) (i : I) :
    (itemKeysP l).run i = (l.run i).map RItem.key := by
  simp only [itemKeysP, Program.comp_run, Function.comp_apply, mapFramedList_run]
  rfl

/-- The trees of a record: its vertex trees, then its hanging trees. -/
def rtreesP : Program I (List RTree) eI (listBitEncoding rtreeBits) :=
  appP ((mapFramedList (projectSecond NB rtreeBits)).comp (vertexTreesP r))
    (flattenProgram ((mapFramedList ((mapFramedList (projectSecond BB rtreeBits)).comp
      (projectSecond NB _))).comp (stretchesP r)))

theorem progComp_run_fun' {A B C : Type} {eA : BitEncoding A} {eB : BitEncoding B} {eC : BitEncoding C}
    (p : Program B C eB eC) (q : Program A B eA eB) : (p.comp q).run = fun x => p.run (q.run x) := rfl

@[simp] theorem rtreesP_run (i : I) : (rtreesP r).run i = (r.run i).rtrees := by
  simp only [rtreesP, appP_run, Program.comp_run, Function.comp_apply, mapFramedList_run, vertexTreesP_run,
    flattenProgram_run, stretchesP_run, Record.rtrees, progComp_run_fun', List.flatMap_def]
  rfl

/-- **The bound of the keys of a record.** -/
def keyBoundP : Program I ℕ eI NB :=
  addP (listMaxProgram (appP (flattenProgram ((mapFramedList keysProgram).comp (rtreesP r)))
    (itemKeysP (flattenProgram (flattenProgram ((mapFramedList ((projectFirst _ NB).comp (projectSecond LNB _))).comp
      (facesP r))))))) (natProgram 1)

@[simp] theorem keyBoundP_run (i : I) : (keyBoundP r).run i = (r.run i).keyBound := by
  simp only [keyBoundP, addP_run, listMaxProgram_run, appP_run, flattenProgram_run, Program.comp_run, Function.comp_apply,
    mapFramedList_run, rtreesP_run, itemKeysP_run, facesP_run, natProgram_run, Record.keyBound, Record.usedKeys,
    progComp_run_fun', List.flatMap_def]
  rw [show keysProgram.run = RTree.keys from funext keysProgram_run]
  rw [List.flatten_flatten, List.map_map]
  rfl

end Parts

/-! ## The vertex tree of a dart -/

theorem atVertex_eq (r : Record) (i j : ℕ) : r.atVertex i j = decide (j ∈ r.graph.orbit r.graph.L i) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← r.graph.sameCycle_iff_mem_orbit r.graph.L_mem]
  rfl

section Tree

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- The vertex trees at the vertex of a dart. -/
def treesAtP (j : Program I ℕ eI NB) : Program I (List (ℕ × RTree)) eI (listBitEncoding vtreeBits) :=
  flatMapWithProgram (vertexTreesP r) (ifProgram (memP (inProgram j) (orbitLP (graphP (inProgram r)) ((projectFirst NB rtreeBits).comp
    (entProgram vtreeBits)))) (singleProgram (entProgram vtreeBits)) (constant _ (listBitEncoding vtreeBits) []))

/-- **The vertex tree of the vertex of a dart.** -/
def treeAtProgram (j : Program I ℕ eI NB) : Program I (ℕ × RTree) eI vtreeBits :=
  ifProgram (isNatProgram (lengthProgram (treesAtP r j)) 0) (j.fanout (constant _ rtreeBits (.equality .nil)))
    (getDP (natProgram 0) (treesAtP r j) (0, .equality .nil))

theorem treeAtProgram_run (j : Program I ℕ eI NB) (i : I) : (treeAtProgram r j).run i = (r.run i).treeAt (j.run i) := by
  have hf : (treesAtP r j).run i = (r.run i).vertexTrees.filter fun v => (r.run i).atVertex v.1 (j.run i) := by
    simp only [treesAtP, flatMapWithProgram_run, ifProgram_run, memP_run, inProgram_run, orbitLP_run, graphP_run, Program.comp_run,
      Function.comp_apply, entProgram_run, projectFirst_run, singleProgram_run, constant_run, atVertex_eq]
    exact flatMap_ite_eq_filter' _ _
  rw [Record.treeAt, M2Close.find?_eq_filter_head, ← hf]
  simp only [treeAtProgram, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.fanout_run, constant_run, getDP_run, natProgram_run,
    decide_eq_true_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h), List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h)]

/-- The corner names of the dart code of a record. -/
def cornerNamesListP : Program I (List ℕ) eI LNB :=
  (projectSecond (listBitEncoding BB) LNB).comp ((projectSecond (listBitEncoding BB) _).comp
    ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP (graphP r))))))

@[simp] theorem cornerNamesListP_run (i : I) : (cornerNamesListP r).run i = (r.run i).graph.cornerNames := rfl

/-- A corner leaf. -/
def cornerTreeP (x : Program I ℕ eI NB) : Program I RTree eI rtreeBits :=
  rtreeP (numsP [natProgram 3, x]) (fun i => .corner (x.run i)) fun _ => rfl

@[simp] theorem cornerTreeP_run (x : Program I ℕ eI NB) (i : I) : (cornerTreeP x).run i = .corner (x.run i) := rfl

/-- **The vertex tree re-rooted at a dart**, the keys on the path under `B +`. -/
def rerootAtP (B j : Program I ℕ eI NB) : Program I RTree eI rtreeBits :=
  ifProgram (eqP ((projectFirst NB rtreeBits).comp (treeAtProgram r j)) j) ((projectSecond NB rtreeBits).comp (treeAtProgram r j))
    (rerootInP.comp ((((projectSecond NB rtreeBits).comp (treeAtProgram r j)).fanout
      (B.fanout (getDP j (cornerNamesListP r) 0))).fanout
      (cornerTreeP (getDP ((projectFirst NB rtreeBits).comp (treeAtProgram r j)) (cornerNamesListP r) 0))))

theorem rerootAtP_run (B j : Program I ℕ eI NB) (i : I) :
    (rerootAtP r B j).run i = (r.run i).rerootAt (B.run i) (j.run i) := by
  simp only [rerootAtP, ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    projectSecond_run, treeAtProgram_run, Program.fanout_run, getDP_run, cornerNamesListP_run, cornerTreeP_run,
    rerootInP_run, Record.rerootAt, decide_eq_true_eq]

/-- The stretch of the edge of a dart. -/
def stretchOfP (x : Program I ℕ eI NB) : Program I (List (Bool × RTree)) eI (listBitEncoding (prodBitEncoding BB rtreeBits)) :=
  SymPlGH.Record.Direct.CoreProg.lookupDP x (stretchesP r) (constant _ _ [])

@[simp] theorem stretchOfP_run (x : Program I ℕ eI NB) (i : I) :
    (stretchOfP r x).run i = (r.run i).stretchOf (x.run i) := by
  simp [stretchOfP, Record.stretchOf]

/-- The shore of a dart. -/
def shoreAtP (x : Program I ℕ eI NB) : Program I Bool eI BB :=
  getDP x ((projectFirst (listBitEncoding BB) _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (dartFieldsP (graphP r)))))) false

@[simp] theorem shoreAtP_run (x : Program I ℕ eI NB) (i : I) :
    (shoreAtP r x).run i = (r.run i).graph.shore.getD (x.run i) false := by simp [shoreAtP]; rfl

/-- The tree is the equality tensor with no further leg: its tokens are `[0, 0]`. -/
def isEmptyEqP (t : Program I RTree eI rtreeBits) : Program I Bool eI BB :=
  SymPlGH.Record.Direct.CoreProg.bandProgram (isNatProgram (getDP (natProgram 0) (rtreeCodeP t) 9) 0) (isNatProgram (getDP (natProgram 1) (rtreeCodeP t) 9) 0)

theorem isEmptyEqP_run (t : Program I RTree eI rtreeBits) (i : I) :
    (isEmptyEqP t).run i = (t.run i).isEmptyEquality := by
  simp only [isEmptyEqP, SymPlGH.Record.Direct.CoreProg.bandProgram_run, isNatProgram_run, getDP_run, natProgram_run, rtreeCodeP_run]
  rcases t.run i with ⟨_ | ⟨c, cs⟩⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ <;>
    simp [RTree.code, RTree.isEmptyEquality, RForest.length]

/-- **The interval of the contraction at `z`.** -/
def m2IntervalP (z : Program I ℕ eI NB) : Program I (List (Bool × RTree)) eI
    (listBitEncoding (prodBitEncoding BB rtreeBits)) :=
  appP (appP (stretchOfP r (RP (graphP r) z))
    (ifProgram (isEmptyEqP ((projectSecond NB rtreeBits).comp (treeAtProgram r z))) (constant _ _ [])
      (singleProgram ((shoreAtP r z).fanout ((projectSecond NB rtreeBits).comp (treeAtProgram r z))))))
    (stretchOfP r (LP (graphP r) z))

theorem m2IntervalP_run (z : Program I ℕ eI NB) (i : I) :
    (m2IntervalP r z).run i = (r.run i).m2Interval (z.run i) := by
  simp only [m2IntervalP, appP_run, stretchOfP_run, RP_run, LP_run, graphP_run, ifProgram_run, isEmptyEqP_run,
    Program.comp_run, Function.comp_apply, projectSecond_run, treeAtProgram_run, constant_run, singleProgram_run,
    Program.fanout_run, shoreAtP_run, Record.m2Interval]

end Tree

end SymPlGH.Paper.Section14Record
