module

public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Even.Direct.White.WhiteBigonChordState
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The corners of the segment of a chord as programs

Theorem 14.10 and Lemma 14.23: the move on a white bigon read as one chord
rewrites the segment of the merged face: the corner of every dart of the run, then the corners of its fringe leaves,
each with new names linear in the base of the state (`chordTerms`, `liveTerm`, `fringeTerm`), and renames the leg of
the corner of every dart with its fifth new name (`chordLegPairs`, `chordRename`). The `j`-th corner reads the index
`j`, so the corners of a dart start at the number of corners before it.

In closed form the corners of a run are the corners of every dart at its index, the number of corners of the darts
before it (`segTermsOf`, `chordTerms_eq`), and the leg pairs likewise (`segPairsOf`, `chordLegPairs_eq`); the index is
a sum over a prefix of the run (`segIdx`). So the corners and the leg pairs are programs (`segTermsOfProgram`,
`segPairsOfProgram`) on the darts of the run with their shores, names and fringe leaves, the corners encoded by their
fields (`SegB`); and so is the renaming of the move (`pairSwapProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-! ## The corners of a run in closed form -/

/-- A dart of a run with its shore, its name and its fringe leaves. -/
abbrev SegDart := ℕ × (Bool × (ℕ × List FringeLeaf))

/-- The dart `o` of a live map with its shore, its name and its fringe leaves. -/
def segDartOf (M : LiveMap) (fringe : ℕ → List FringeLeaf) (o : ℕ) : SegDart := (o, M.shore o, M.name o, fringe o)

/-- The number of corners of a dart: its own and those of its fringe leaves. -/
def segLen (e : SegDart) : ℕ := 1 + e.2.2.2.length

/-- The corner of a dart at the index `j` (`liveTerm`). -/
def liveTermOf (base j : ℕ) (e : SegDart) : SegTerm :=
  ⟨e.2.1, chordFresh base j 4, hostName e.2.2.1, legName e.2.2.1, chordFresh base j 1, chordFresh base j 2,
    chordFresh base j 3⟩

/-- The corners of a dart from the index `j`: its own, then those of its fringe leaves. -/
def dartTerms (base j : ℕ) (e : SegDart) : List SegTerm := liveTermOf base j e :: fringeTerms base (j + 1) e.2.2.2

/-- The index of the `i`-th dart of a run whose first corner has the index `j`. -/
def segIdx (j : ℕ) (es : List SegDart) (i : ℕ) : ℕ := j + ((es.take i).map segLen).sum

/-- **The corners of a run in closed form**: the corners of every dart from its index. -/
def segTermsOf (base j : ℕ) (es : List SegDart) : List SegTerm :=
  (es.mapIdx fun i e => (i, e)).flatMap fun p => dartTerms base (segIdx j es p.1) p.2

/-- **The leg pairs of a run in closed form**: the leg of every dart with its fifth new name at its index. -/
def segPairsOf (base j : ℕ) (es : List SegDart) : List (ℕ × ℕ) :=
  (es.mapIdx fun i e => (i, e)).map fun p => (legName p.2.2.2.1, chordFresh base (segIdx j es p.1) 4)

/-- The segment index after a segment adds its length. -/
theorem segIdx_succ (j : ℕ) (e : SegDart) (es : List SegDart) (i : ℕ) :
    segIdx j (e :: es) (i + 1) = segIdx (j + segLen e) es i := by
  simp only [segIdx, List.take_succ_cons, List.map_cons, List.sum_cons]
  omega

/-- Indexing a list headed by `e` gives `(0, e)` followed by the shifted indices of the tail. -/
theorem mapIdx_pair_cons {α : Type} (e : α) (es : List α) :
    ((e :: es).mapIdx fun i a => (i, a)) = (0, e) :: (es.mapIdx fun i a => (i, a)).map fun p => (p.1 + 1, p.2) := by
  rw [List.mapIdx_cons, CoreProg.map_mapIdx_eq]

/-- The segment index at zero is the start. -/
theorem segIdx_zero (j : ℕ) (es : List SegDart) : segIdx j es 0 = j := by
  simp [segIdx]

/-- The terms of a segment list headed by `e` are the dart terms of `e` followed by the rest. -/
theorem segTermsOf_cons (base j : ℕ) (e : SegDart) (es : List SegDart) :
    segTermsOf base j (e :: es) = dartTerms base j e ++ segTermsOf base (j + segLen e) es := by
  unfold segTermsOf
  rw [mapIdx_pair_cons, List.flatMap_cons, List.flatMap_map, segIdx_zero]
  congr 1
  congr 1
  funext p
  simp only [Function.comp_def, segIdx_succ]

/-- The pairs of a segment list headed by `e` start with its leg name and fresh chord name. -/
theorem segPairsOf_cons (base j : ℕ) (e : SegDart) (es : List SegDart) :
    segPairsOf base j (e :: es) = (legName e.2.2.1, chordFresh base j 4) :: segPairsOf base (j + segLen e) es := by
  unfold segPairsOf
  rw [mapIdx_pair_cons, List.map_cons, List.map_map, segIdx_zero]
  congr 1
  congr 1
  funext p
  simp only [Function.comp_def, segIdx_succ]

/-- **The corners of a run are the corners in closed form.** -/
theorem chordTerms_eq (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) :
    ∀ (D : List ℕ) (j : ℕ), chordTerms M fringe base j D = segTermsOf base j (D.map (segDartOf M fringe))
  | [], _ => rfl
  | o :: D, j => by
    rw [List.map_cons, segTermsOf_cons, ← chordTerms_eq M fringe base D]
    simp only [chordTerms, dartTerms, liveTermOf, liveTerm, segDartOf, segLen, List.cons_append]
    rw [show j + 1 + (fringe o).length = j + (1 + (fringe o).length) by omega]

/-- **The leg pairs of a run are the leg pairs in closed form.** -/
theorem chordLegPairs_eq (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) :
    ∀ (D : List ℕ) (j : ℕ), chordLegPairs M fringe base j D = segPairsOf base j (D.map (segDartOf M fringe))
  | [], _ => rfl
  | o :: D, j => by
    rw [List.map_cons, segPairsOf_cons, ← chordLegPairs_eq M fringe base D]
    simp only [chordLegPairs, segDartOf, segLen]
    rw [show j + 1 + (fringe o).length = j + (1 + (fringe o).length) by omega]

/-- The corners of the fringe leaves of a dart in closed form. -/
theorem fringeTerms_eq (base : ℕ) :
    ∀ (j : ℕ) (fs : List FringeLeaf),
      fringeTerms base j fs = (fs.mapIdx fun i f => (i, f)).map fun p => fringeTerm base (j + p.1) p.2
  | _, [] => rfl
  | j, f :: fs => by
    rw [fringeTerms, mapIdx_pair_cons, List.map_cons, List.map_map, fringeTerms_eq base (j + 1) fs]
    congr 1
    exact List.map_congr_left fun p _ => by simp only [Function.comp_def]; congr 1; omega

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run)

/-! ## The encoding of a corner -/

/-- The fields of a corner of a segment: its shore, its leg, its host ribbon out, its new leg, its host ribbon and its
two `Y` ribbons. -/
abbrev SegTuple := Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The fields of a corner. -/
def segTuple (t : SegTerm) : SegTuple := (t.shore, t.r, t.out, t.ℓ, t.x, t.yo, t.y)

/-- The corner of its fields. -/
def segOfTuple (x : SegTuple) : SegTerm :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

/-- The encoding of the fields of a corner. -/
abbrev STB : BitEncoding SegTuple :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB NB)))))

/-- **The encoding of a corner of a segment**, by its fields. -/
def SegB : BitEncoding SegTerm :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse STB segTuple (fun x => some (segOfTuple x))
    fun _ => rfl

/-- The encoding of the lists of corners. -/
abbrev segsB : BitEncoding (List SegTerm) := listBitEncoding SegB

/-- The fields of a corner, read off its code. -/
def segTupleProgram : Program SegTerm SegTuple SegB STB :=
  Program.ofEncodedWord STB (encodeAsBits SegB) segTuple fun _ => rfl

/-- Running the program `segTupleProgram` on `t` returns `segTuple t`. -/
@[simp] theorem segTupleProgram_run (t : SegTerm) : segTupleProgram.run t = segTuple t := rfl

/-- The code of a corner from its fields. -/
def segOfTupleProgram : Program SegTuple SegTerm STB SegB :=
  Program.ofEncodedWord SegB (encodeAsBits STB) segOfTuple fun _ => rfl

/-- Running the program `segOfTupleProgram` on `x` returns `segOfTuple x`. -/
@[simp] theorem segOfTupleProgram_run (x : SegTuple) : segOfTupleProgram.run x = segOfTuple x := rfl

/-- The encoding of a dart of a run. -/
abbrev sDB : BitEncoding SegDart := prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB fLsB))

/-- The encoding of the darts of a run. -/
abbrev sDsB : BitEncoding (List SegDart) := listBitEncoding sDB

section Fields

variable {I : Type} {eI : BitEncoding I}

/-- A corner from programs for its fields. -/
def mkSegProgram (s : Program I Bool eI BB) (r out ℓ x yo y : Program I ℕ eI NB) : Program I SegTerm eI SegB :=
  segOfTupleProgram.comp (s.fanout (r.fanout (out.fanout (ℓ.fanout (x.fanout (yo.fanout y))))))

/-- Running the program `mkSegProgram s r out ℓ x yo y` on `i` returns `⟨s.run i, r.run i, out.run i,
ℓ.run i, x.run i, yo.run i, y.run i⟩`. -/
@[simp] theorem mkSegProgram_run (s : Program I Bool eI BB) (r out ℓ x yo y : Program I ℕ eI NB) (i : I) :
    (mkSegProgram s r out ℓ x yo y).run i = ⟨s.run i, r.run i, out.run i, ℓ.run i, x.run i, yo.run i, y.run i⟩ := rfl

variable (t : Program I SegTerm eI SegB)

/-- The shore of a corner. -/
def segShoreProgram : Program I Bool eI BB := (projectFirst BB _).comp (segTupleProgram.comp t)
/-- The leg of a corner. -/
def segRP : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond BB _).comp (segTupleProgram.comp t))
/-- The host ribbon out of a corner. -/
def segOutProgram : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (segTupleProgram.comp t)))
/-- The new leg of a corner. -/
def segℓP : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
  ((projectSecond BB _).comp (segTupleProgram.comp t))))
/-- The new host ribbon of a corner. -/
def segXP : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond BB _).comp (segTupleProgram.comp t)))))
/-- The outer `Y` ribbon of a corner. -/
def segYoProgram : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (segTupleProgram.comp t))))))
/-- The `Y` ribbon written by the junction of a corner. -/
def segYP : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (segTupleProgram.comp t))))))

/-- Running the program `segShoreProgram t` on `i` returns `(t.run i).shore`. -/
@[simp] theorem segShoreProgram_run (i : I) : (segShoreProgram t).run i = (t.run i).shore := rfl
/-- Running the program `segRP t` on `i` returns `(t.run i).r`. -/
@[simp] theorem segRP_run (i : I) : (segRP t).run i = (t.run i).r := rfl
/-- Running the program `segOutProgram t` on `i` returns `(t.run i).out`. -/
@[simp] theorem segOutProgram_run (i : I) : (segOutProgram t).run i = (t.run i).out := rfl
/-- Running the program `segℓP t` on `i` returns `(t.run i).ℓ`. -/
@[simp] theorem segℓP_run (i : I) : (segℓP t).run i = (t.run i).ℓ := rfl
/-- Running the program `segXP t` on `i` returns `(t.run i).x`. -/
@[simp] theorem segXP_run (i : I) : (segXP t).run i = (t.run i).x := rfl
/-- Running the program `segYoProgram t` on `i` returns `(t.run i).yo`. -/
@[simp] theorem segYoProgram_run (i : I) : (segYoProgram t).run i = (t.run i).yo := rfl
/-- Running the program `segYP t` on `i` returns `(t.run i).y`. -/
@[simp] theorem segYP_run (i : I) : (segYP t).run i = (t.run i).y := rfl

end Fields

/-! ## The corners as programs -/

section Corners

variable {I : Type} {eI : BitEncoding I}

/-- The `s`-th new name of the `j`-th corner (`chordFresh`). -/
def chordFreshProgram (base j : Program I ℕ eI NB) (s : ℕ) : Program I ℕ eI NB :=
  addP base (natMulProgram (natProgram 3) (addP (natProgram 2) (addP (natMulProgram (natProgram 5) j) (natProgram s))))

/-- Running the program `chordFreshProgram base j s` on `i` returns `chordFresh (base.run i) (j.run i) s`. -/
@[simp] theorem chordFreshProgram_run (base j : Program I ℕ eI NB) (s : ℕ) (i : I) :
    (chordFreshProgram base j s).run i = chordFresh (base.run i) (j.run i) s := by
  simp only [chordFreshProgram, addP_run, natMulProgram_run, natProgram_run, chordFresh]
  ring

/-- The sum of a list of numbers. -/
def sumNP (l : Program I (List ℕ) eI nsB) : Program I ℕ eI NB := naturalListSum.comp l

/-- Running the program `sumNP l` on `i` returns `(l.run i).sum`. -/
@[simp] theorem sumNP_run (l : Program I (List ℕ) eI nsB) (i : I) : (sumNP l).run i = (l.run i).sum := by
  simp [sumNP]

variable (e : Program I SegDart eI sDB)

/-- The shore of a dart of a run. -/
def sdShoreProgram : Program I Bool eI BB := (projectFirst BB _).comp ((projectSecond NB _).comp e)
/-- The name of a dart of a run. -/
def sdNameProgram : Program I ℕ eI NB := (projectFirst NB fLsB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp e))
/-- The fringe leaves of a dart of a run. -/
def sdFringeProgram : Program I (List FringeLeaf) eI fLsB :=
  (projectSecond NB fLsB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp e))

/-- Running the program `sdShoreProgram e` on `i` returns `(e.run i).2.1`. -/
@[simp] theorem sdShoreProgram_run (i : I) : (sdShoreProgram e).run i = (e.run i).2.1 := rfl
/-- Running the program `sdNameProgram e` on `i` returns `(e.run i).2.2.1`. -/
@[simp] theorem sdNameProgram_run (i : I) : (sdNameProgram e).run i = (e.run i).2.2.1 := rfl
/-- Running the program `sdFringeProgram e` on `i` returns `(e.run i).2.2.2`. -/
@[simp] theorem sdFringeProgram_run (i : I) : (sdFringeProgram e).run i = (e.run i).2.2.2 := rfl

/-- The corner of a dart at an index (`liveTermOf`). -/
def liveTermOfProgram (base j : Program I ℕ eI NB) : Program I SegTerm eI SegB :=
  mkSegProgram (sdShoreProgram e) (chordFreshProgram base j 4) (hostNameProgram (sdNameProgram e)) (legNameProgram (sdNameProgram e)) (chordFreshProgram base j 1)
    (chordFreshProgram base j 2) (chordFreshProgram base j 3)

/-- Running the program `liveTermOfProgram e base j` on `i` returns `liveTermOf (base.run i) (j.run i)
(e.run i)`. -/
@[simp] theorem liveTermOfProgram_run (base j : Program I ℕ eI NB) (i : I) :
    (liveTermOfProgram e base j).run i = liveTermOf (base.run i) (j.run i) (e.run i) := by
  simp [liveTermOfProgram, liveTermOf]

/-- The corner of a fringe leaf at an index (`fringeTerm`). -/
def fringeTermProgram (base j : Program I ℕ eI NB) (f : Program I FringeLeaf eI fLB) : Program I SegTerm eI SegB :=
  mkSegProgram (leafShoreProgram f) (linkEndProgram (leafLegProgram f) (leafLinksProgram f)) (leafHostOutProgram f) (chordFreshProgram base j 0)
    (chordFreshProgram base j 1) (chordFreshProgram base j 2) (chordFreshProgram base j 3)

/-- Running the program `fringeTermProgram base j f` on `i` returns `fringeTerm (base.run i) (j.run i)
(f.run i)`. -/
@[simp] theorem fringeTermProgram_run (base j : Program I ℕ eI NB) (f : Program I FringeLeaf eI fLB) (i : I) :
    (fringeTermProgram base j f).run i = fringeTerm (base.run i) (j.run i) (f.run i) := by
  simp [fringeTermProgram, fringeTerm]

/-- The corners of fringe leaves from an index (`fringeTerms`). -/
def fringeTermsProgram (base j : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB) :
    Program I (List SegTerm) eI segsB :=
  mapWithProgram (enumProgram fs) (fringeTermProgram (inProgram base) (addP (inProgram j) ((projectFirst NB fLB).comp (entProgram _)))
    ((projectSecond NB fLB).comp (entProgram _)))

/-- Running the program `fringeTermsProgram base j fs` on `i` returns `fringeTerms (base.run i) (j.run i)
(fs.run i)`. -/
@[simp] theorem fringeTermsProgram_run (base j : Program I ℕ eI NB) (fs : Program I (List FringeLeaf) eI fLsB) (i : I) :
    (fringeTermsProgram base j fs).run i = fringeTerms (base.run i) (j.run i) (fs.run i) := by
  rw [fringeTerms_eq]
  simp [fringeTermsProgram]

/-- The corners of a dart from an index (`dartTerms`). -/
def dartTermsProgram (base j : Program I ℕ eI NB) : Program I (List SegTerm) eI segsB :=
  consP (liveTermOfProgram e base j) (fringeTermsProgram base (addP j (natProgram 1)) (sdFringeProgram e))

/-- Running the program `dartTermsProgram e base j` on `i` returns `dartTerms (base.run i) (j.run i)
(e.run i)`. -/
@[simp] theorem dartTermsProgram_run (base j : Program I ℕ eI NB) (i : I) :
    (dartTermsProgram e base j).run i = dartTerms (base.run i) (j.run i) (e.run i) := by
  simp [dartTermsProgram, dartTerms]

end Corners

section Run

variable {I : Type} {eI : BitEncoding I}

/-- The numbers of corners of the darts of a run. -/
def segLensProgram (es : Program I (List SegDart) eI sDsB) : Program I (List ℕ) eI nsB :=
  mapWithProgram es (addP (natProgram 1) (lengthProgram (sdFringeProgram (entProgram sDB))))

/-- Running the program `segLensProgram es` on `i` returns `(es.run i).map segLen`. -/
@[simp] theorem segLensProgram_run (es : Program I (List SegDart) eI sDsB) (i : I) :
    (segLensProgram es).run i = (es.run i).map segLen := by
  simp [segLensProgram, segLen]

/-- The index of a dart of a run (`segIdx`). -/
def segIdxProgram (j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) (k : Program I ℕ eI NB) :
    Program I ℕ eI NB :=
  addP j (sumNP (takeP k (segLensProgram es)))

/-- Running the program `segIdxProgram j es k` on `i` returns `segIdx (j.run i) (es.run i) (k.run i)`. -/
@[simp] theorem segIdxProgram_run (j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) (k : Program I ℕ eI NB)
    (i : I) : (segIdxProgram j es k).run i = segIdx (j.run i) (es.run i) (k.run i) := by
  simp [segIdxProgram, segIdx, List.map_take]

/-- **The corners of a run** (`segTermsOf`). -/
def segTermsOfProgram (base j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) :
    Program I (List SegTerm) eI segsB :=
  flatMapWithProgram (enumProgram es) (dartTermsProgram ((projectSecond NB sDB).comp (entProgram _)) (inProgram base)
    (segIdxProgram (inProgram j) (inProgram es) ((projectFirst NB sDB).comp (entProgram _))))

/-- Running the program `segTermsOfProgram base j es` on `i` returns `segTermsOf (base.run i) (j.run i)
(es.run i)`. -/
@[simp] theorem segTermsOfProgram_run (base j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) (i : I) :
    (segTermsOfProgram base j es).run i = segTermsOf (base.run i) (j.run i) (es.run i) := by
  simp [segTermsOfProgram, segTermsOf]

/-- **The leg pairs of a run** (`segPairsOf`). -/
def segPairsOfProgram (base j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) :
    Program I (List (ℕ × ℕ)) eI ribB :=
  mapWithProgram (enumProgram es) ((legNameProgram (sdNameProgram ((projectSecond NB sDB).comp (entProgram _)))).fanout
    (chordFreshProgram (inProgram base) (segIdxProgram (inProgram j) (inProgram es) ((projectFirst NB sDB).comp (entProgram _))) 4))

/-- Running the program `segPairsOfProgram base j es` on `i` returns `segPairsOf (base.run i) (j.run i)
(es.run i)`. -/
@[simp] theorem segPairsOfProgram_run (base j : Program I ℕ eI NB) (es : Program I (List SegDart) eI sDsB) (i : I) :
    (segPairsOfProgram base j es).run i = segPairsOf (base.run i) (j.run i) (es.run i) := by
  simp [segPairsOfProgram, segPairsOf]

/-- **The exchange of the names of the listed pairs** (`pairSwap`), a renaming read with the input. -/
def pairSwapProgram (pairs : Program I (List (ℕ × ℕ)) eI ribB) : RenProgram I eI :=
  let e : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let ps : Program (ℕ × I) (List (ℕ × ℕ)) (prodBitEncoding NB eI) ribB := inProgram pairs
  let sw : Program (ℕ × I) (List (ℕ × ℕ)) (prodBitEncoding NB eI) ribB :=
    mapWithProgram ps (((projectSecond NB NB).comp (entProgram _)).fanout ((projectFirst NB NB).comp (entProgram _)))
  ifProgram (memNP e (mapWithProgram ps ((projectFirst NB NB).comp (entProgram _)))) (lookupDP e ps e)
    (ifProgram (memNP e (mapWithProgram sw ((projectFirst NB NB).comp (entProgram _)))) (lookupDP e sw e) e)

/-- The pair swap sends a first component to its partner, a second component to its partner, and
fixes other names. -/
theorem pairSwap_eq (pairs : List (ℕ × ℕ)) (e : ℕ) :
    pairSwap pairs e = if e ∈ pairs.map Prod.fst then (pairs.lookup e).getD e else
      if e ∈ (pairs.map Prod.swap).map Prod.fst then ((pairs.map Prod.swap).lookup e).getD e else e := by
  unfold pairSwap
  by_cases h₁ : e ∈ pairs.map Prod.fst
  · obtain ⟨b, hb⟩ := lookup_isSome h₁
    rw [hb]
    simp only [h₁, ↓reduceIte, Option.getD_some]
  · rw [lookup_eq_none_of_not_mem pairs e h₁]
    simp only [h₁, ↓reduceIte]
    by_cases h₂ : e ∈ (pairs.map Prod.swap).map Prod.fst
    · obtain ⟨a, ha⟩ := lookup_isSome h₂
      rw [ha]
      simp only [h₂, ↓reduceIte, Option.getD_some]
    · rw [lookup_eq_none_of_not_mem _ e h₂]
      simp only [h₂, ↓reduceIte, Option.getD_none]

/-- Running the program `pairSwapProgram pairs` on `(e, i)` returns `pairSwap (pairs.run i) e`. -/
@[simp] theorem pairSwapProgram_run (pairs : Program I (List (ℕ × ℕ)) eI ribB) (e : ℕ) (i : I) :
    (pairSwapProgram pairs).run (e, i) = pairSwap (pairs.run i) e := by
  rw [pairSwap_eq]
  simp only [pairSwapProgram, ifProgram_run, memNP_run, entProgram_run, mapWithProgram_run, inProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, lookupDP_run]
  have hsw : ((pairs.run i).map fun a => (a.2, a.1)) = (pairs.run i).map Prod.swap := rfl
  rw [hsw]
  split_ifs <;> simp_all

end Run

end CoreProg

end SymPlGH.Record.Direct
