module

public import SymPlGH.Paper.Section14RecordProgramClearVertex
public import SymPlGH.Paper.Section14RecordSubdivide

/-!
# The subdivision of an edge by a machine (proof of Lemma 14.11, Lemma 14.23)

The dart code after the subdivision is read dart by dart and extended by the four new darts (`subGraphP`); the faces
have the two new darts inserted after the subdivided one, with empty item lists (`subFaceP`, by `sdSubItems_eq`).
`subdivideP` computes `Record.subdivide` on every record of the shape of the run (`subdivideP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run eqP eqP_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  ltP ltP_run notP notP_run)

/-! ## Closed forms -/

theorem sdSubItems_eq (j : ℕ) : ∀ (xs : List ℕ) (ys : List (List RItem)), Record.subItems j xs ys =
    (ys.mapIdx fun k y => (k, y)).flatMap fun p => if p.1 < xs.length ∧ xs.getD p.1 0 = j then [p.2, [], []] else [p.2]
  | [], ys => by
    simp only [Record.subItems, List.length_nil, Nat.not_lt_zero, false_and, if_false]
    have : ∀ l : List (ℕ × List RItem), l.flatMap (fun p => [p.2]) = l.map Prod.snd := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [this]
    apply List.ext_getElem (by simp); intro n h1 h2; simp
  | x :: xs, [] => by simp [Record.subItems]
  | x :: xs, y :: ys => by
    rw [mapIdx_flatMap_cons, Record.subItems, sdSubItems_eq j xs ys]
    simp only [List.length_cons, Nat.zero_lt_succ, true_and, List.getD_cons_zero, Nat.add_lt_add_iff_right,
      List.getD_cons_succ]
    split_ifs <;> simp

section Machines

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- The lists of the dart code of a record. -/
def gRightP : Program I (List ℕ) eI LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP (graphP r))))
def gShoreP : Program I (List Bool) eI (listBitEncoding BB) :=
  (projectFirst (listBitEncoding BB) _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (dartFieldsP (graphP r)))))
def gShadedP : Program I (List Bool) eI (listBitEncoding BB) :=
  (projectFirst (listBitEncoding BB) LNB).comp ((projectSecond (listBitEncoding BB) _).comp
    ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP (graphP r))))))

@[simp] theorem gRightP_run (i : I) : (gRightP r).run i = (r.run i).graph.right := rfl
@[simp] theorem gShoreP_run (i : I) : (gShoreP r).run i = (r.run i).graph.shore := rfl
@[simp] theorem gShadedP_run (i : I) : (gShadedP r).run i = (r.run i).graph.shaded := rfl

/-- A dart number after the subdivision. -/
def subShiftP {J : Type} {eJ : BitEncoding J} (n i : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (ltP i n) i (addP i (natProgram 4))

@[simp] theorem subShiftP_run {J : Type} {eJ : BitEncoding J} (n i : Program J ℕ eJ NB) (j : J) :
    (subShiftP n i).run j = Record.subShift (n.run j) (i.run j) := by
  simp only [subShiftP, ifProgram_run, ltP_run, addP_run, natProgram_run, Record.subShift]
  split_ifs <;> simp_all

end Machines

section Sub

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (j c : Program I ℕ eI NB)

/-- A list of four booleans. -/
def bools4P {J : Type} {eJ : BitEncoding J} (a b c d : Program J Bool eJ BB) :
    Program J (List Bool) eJ (listBitEncoding BB) :=
  bConsP a (bConsP b (bConsP c (singleProgram d)))

@[simp] theorem bools4P_run {J : Type} {eJ : BitEncoding J} (a b c d : Program J Bool eJ BB) (i : J) :
    (bools4P a b c d).run i = [a.run i, b.run i, c.run i, d.run i] := by simp [bools4P]

/-- **The dart code after the subdivision** of the edge of `j` (`Record.subGraph`). -/
def subGraphP : Program I DartCode eI dartBits :=
  let n := countP (graphP r)
  let ds := shapeDartsP r
  let i : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let g := graphP (inProgram (eA := NB) r)
  let b := RP (graphP r) j
  let sj := shoreAtP r j
  let tj := getDP j (gShadedP r) false
  dartP (addP n (natProgram 4))
    (appP (mapWithProgram ds (subShiftP (inProgram n) (LP g i)))
      (numsP [addP n (natProgram 1), n, addP n (natProgram 3), addP n (natProgram 2)]))
    (appP (mapWithProgram ds (ifProgram (eqP i (inProgram j)) (inProgram n)
        (ifProgram (cdAndP (eqP i (inProgram b)) (eqP (RP g i) (inProgram j))) (inProgram (addP n (natProgram 3))) (subShiftP (inProgram n) (RP g i)))))
      (numsP [j, addP n (natProgram 2), addP n (natProgram 1), b]))
    (appP (mapWithProgram ds (getDP i (inProgram (gShoreP r)) false)) (bools4P (notP sj) (notP sj) sj sj))
    (appP (mapWithProgram ds (getDP i (inProgram (gShadedP r)) false)) (bools4P (notP tj) tj (notP tj) tj))
    (appP (mapWithProgram ds (getDP i (inProgram (cornerNamesListP r)) 0)) (numsP [natProgram 0, c, natProgram 0, addP c (natProgram 1)]))

theorem subGraphP_run (k : I) (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (subGraphP r j c).run k = (r.run k).subGraph (j.run k) (c.run k) := by
  have hm : min (r.run k).graph.count ((r.run k).graph.left.length + 1) = (r.run k).graph.count := Nat.min_eq_left h
  simp only [subGraphP, dartP_run, addP_run, countP_run, graphP_run, natProgram_run, appP_run, mapWithProgram_run, shapeDartsP_run,
    hm, numsP_run, List.map_cons, List.map_nil, bools4P_run, notP_run, shoreAtP_run, getDP_run, gShadedP_run,
    gShoreP_run, cornerNamesListP_run, Record.subGraph, Record.subExt, Record.subB, RP_run]
  congr 1
  · congr 1; apply List.map_congr_left; intro i _; simp [DartCode.L]
  · congr 1; apply List.map_congr_left; intro i _
    simp only [ifProgram_run, eqP_run, entProgram_run, inProgram_run, cdAndP_run, RP_run, graphP_run, subShiftP_run, addP_run,
      countP_run, natProgram_run, DartCode.R]
    by_cases h1 : i = j.run k <;> by_cases h2 : i = (r.run k).graph.right.getD (j.run k) 0 <;>
      by_cases h3 : (r.run k).graph.right.getD i 0 = j.run k <;> simp [h1, h2, h3]

/-- The key of a stretch after the subdivision. -/
def subKeyP {J : Type} {eJ : BitEncoding J} (n b k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (eqP k b) n (subShiftP n k)

@[simp] theorem subKeyP_run {J : Type} {eJ : BitEncoding J} (n b k : Program J ℕ eJ NB) (i : J) :
    (subKeyP n b k).run i = Record.subKey (n.run i) (b.run i) (k.run i) := by
  simp only [subKeyP, ifProgram_run, eqP_run, subShiftP_run, Record.subKey]
  split_ifs <;> simp_all

/-- **A face after the subdivision** (`Record.subFace`). -/
def subFaceP {J : Type} {eJ : BitEncoding J} (n j : Program J ℕ eJ NB)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  let fl : Program J (List ℕ) eJ LNB := filterWithProgram (faceDartsP f) (ltP (entProgram NB) (inProgram n))
  let z : Program (ℕ × J) ℕ (prodBitEncoding NB eJ) NB := entProgram NB
  let e : Program ((ℕ × List RItem) × J) (ℕ × List RItem) (prodBitEncoding (prodBitEncoding NB (listBitEncoding ritemBits)) eJ)
    (prodBitEncoding NB (listBitEncoding ritemBits)) := entProgram _
  let k := (projectFirst NB (listBitEncoding ritemBits)).comp e
  let y := (projectSecond NB (listBitEncoding ritemBits)).comp e
  (flatMapWithProgram fl (ifProgram (eqP z (inProgram j)) (bConsP z (numsP [addP (inProgram n) (natProgram 1), addP (inProgram n) (natProgram 3)])) (singleProgram z))).fanout
    ((flatMapWithProgram (enumProgram (faceEntriesP f)) (ifProgram (cdAndP (ltP k (lengthProgram (inProgram fl))) (eqP (getDP k (inProgram fl) 0) (inProgram j)))
      (bConsP y (bConsP (constant _ _ []) (singleProgram (constant _ _ [])))) (singleProgram y))).fanout (faceContentP f))

theorem subFaceP_run {J : Type} {eJ : BitEncoding J} (n j : Program J ℕ eJ NB)
    (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (i : J) :
    (subFaceP n j f).run i = Record.subFace (n.run i) (j.run i) (f.run i) := by
  have key : (fun a : ℕ => (ltP (entProgram NB) (inProgram (eA := NB) n)).run (a, i)) = fun a => decide (a < n.run i) := by
    funext a; exact decide_eq_decide.mpr Iff.rfl
  simp only [Record.subFace, SymPlGH.Decision.Even.Open.Subdivide.insAfter, sdSubItems_eq]
  simp only [subFaceP, Program.fanout_run, flatMapWithProgram_run, filterWithProgram_run, faceDartsP_run, key,
    faceEntriesP_run, enumProgram_run, faceContentP_run]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show List.flatMap _ _ = List.flatMap _ _
    congr 1; funext z; by_cases hz : z = j.run i <;> simp [hz]
  · show List.flatMap _ _ = List.flatMap _ _
    congr 1; funext p
    simp only [ifProgram_run, cdAndP_run, Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run,
      lengthProgram_run, inProgram_run, filterWithProgram_run, faceDartsP_run, eqP_run, getDP_run, projectSecond_run, bConsP_run,
      singleProgram_run, constant_run, key]
    simp only [ltP_run, entProgram_run, projectFirst_run, Program.comp_run, Function.comp_apply]
    split_ifs with h1 h2 h2 <;> first
      | rfl
      | (exfalso; simp_all [key]; obtain ⟨hb, he⟩ := ‹_ ∧ _›; simp [List.getElem?_eq_getElem hb] at he; simp_all)

/-- **The record with the edge of `j` subdivided** (`Record.subdivide`), by a machine. -/
def subdivideP : Program I Record eI recordData :=
  let n := countP (graphP r)
  let vt : Program I (ℕ × RTree) eI vtreeBits := (addP n (natProgram 1)).fanout (constant _ rtreeBits (.equality .nil))
  let vt' : Program I (ℕ × RTree) eI vtreeBits := (addP n (natProgram 3)).fanout (constant _ rtreeBits (.equality .nil))
  let s : Program ((ℕ × List (Bool × RTree)) × I) (ℕ × List (Bool × RTree)) (prodBitEncoding stretchBits eI)
    stretchBits := entProgram _
  recordP (subGraphP r j c) (appP (vertexTreesP r) (bConsP vt (singleProgram vt')))
    (mapWithProgram (stretchesP r) ((subKeyP (inProgram n) (inProgram (RP (graphP r) j)) ((projectFirst NB _).comp s)).fanout
      ((projectSecond NB _).comp s)))
    (mapWithProgram (facesP r) (subFaceP (inProgram n) (inProgram j) (entProgram faceBits))) (programP r) (exprsP r) (formsP r) (qP r)

/-- **The machine computes the subdivision** on every record of the shape of the run. -/
theorem subdivideP_run (k : I) (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (subdivideP r j c).run k = (r.run k).subdivide (j.run k) (c.run k) := by
  simp only [subdivideP, recordP_run, subGraphP_run r j c k h, appP_run, vertexTreesP_run, bConsP_run, singleProgram_run,
    Program.fanout_run, addP_run, countP_run, graphP_run, natProgram_run, constant_run, mapWithProgram_run, stretchesP_run,
    subKeyP_run, inProgram_run, RP_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run,
    entProgram_run, facesP_run, subFaceP_run, programP_run, exprsP_run, formsP_run, qProgram_run, Record.subdivide, Record.subB,
    DartCode.R]

end Sub

end SymPlGH.Paper.Section14Record
