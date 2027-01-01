module

public import SymPlGH.Even.Direct.Core.CoreChordSeg

/-!
# The regions of the move on a chord as programs

Theorem 14.10 and Lemma 14.23: the move on a white bigon read as one chord
replaces its old region, the corners of the rest of the segment (`segCorners`), the COPY nodes and strips of the
chord, its interior and its four corners (`ReplayTable.chordOld`), by the unfolded new region: the COPY nodes without
the deleted roots, the interior reading `e₁` for `u` (`chordInterior`), the surviving `Q`, and for every corner of the
segment a strip, a grouping junction and a corner (`ReplayTable.unfoldNodes`); the ribbons it writes are `w`, the
interior, `c` and the new ribbons of the segment with their addresses (`chordSegFresh`, `unfoldFresh`).

Each of these lists has a closed form in which every corner of a segment reads its predecessor (the first reading the
given start) and, but the last, its own names (`segCorners_eq`, `unfoldNodes_eq`, `unfoldFresh_eq`); with the names of
the chord read off a list of eighteen numbers (`ChordNames`, `namesB`), they are programs on any input
(`segCornersProgram`, `chordOldProgram`, `chordUnfoldedProgram`, `chordSegFreshProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-! ## Closed forms -/

/-- **The corners of a segment in closed form**: every corner reads the host ribbon out of its predecessor, the first
the start. -/
theorem segCorners_eq (L : PhysicalLabels) : ∀ (start : ℕ) (ts : List SegTerm),
    segCorners L start ts = (ts.zip (start :: ts.map SegTerm.out)).map fun p =>
      cornerNode (L.corner p.1.shore) p.1.r p.2 p.1.out
  | _, [] => rfl
  | start, t :: ts => by
    rw [segCorners, segCorners_eq L t.out ts]
    rfl

/-- The host and `Y` ribbons a corner of an unfolded segment reads from its predecessor, the first reading `h` and
`yIn`. -/
def unfoldPrevs (h yIn : ℕ) (ts : List SegTerm) : List (ℕ × ℕ) := (h, yIn) :: ts.map fun t => (t.x, t.y)

/-- The host and `Y` ribbons a corner of an unfolded segment writes, the last writing `b` and `yOut`. -/
def unfoldOwns (b yOut : ℕ) (ts : List SegTerm) : List (ℕ × ℕ) := (ts.map fun t => (t.x, t.y)).dropLast ++ [(b, yOut)]

/-- The strip, the grouping junction and the corner of a corner of an unfolded segment. -/
def unfoldTriple {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) (t : SegTerm)
    (prev own : ℕ × ℕ) : List MacroVertex :=
  [stripNode (T.strip t.shore) t.r prev.2 t.yo t.ℓ, bundleNode e₀ aW t.yo [(own.2, false)],
    cornerNode (T.L.corner t.shore) t.ℓ prev.1 own.1]

/-- The owner pairs of an unfolded chord of at least two segments start with the first segment. -/
theorem unfoldOwns_cons_cons (b yOut : ℕ) (t t' : SegTerm) (ts : List SegTerm) :
    unfoldOwns b yOut (t :: t' :: ts) = (t.x, t.y) :: unfoldOwns b yOut (t' :: ts) := by
  simp [unfoldOwns, List.dropLast_cons_cons]

/-- **The unfolded segment in closed form** (`ReplayTable.unfoldNodes`). -/
theorem unfoldNodes_eq {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
      T.unfoldNodes e₀ aW h yIn b yOut ts = ((ts.zip (unfoldPrevs h yIn ts)).zip (unfoldOwns b yOut ts)).flatMap
        fun p => unfoldTriple T e₀ aW p.1.1 p.1.2 p.2
  | _, _, _, _, [] => rfl
  | h, yIn, b, yOut, [t] => by simp [ReplayTable.unfoldNodes, unfoldPrevs, unfoldOwns, unfoldTriple]
  | h, yIn, b, yOut, t :: t' :: ts => by
    rw [ReplayTable.unfoldNodes, unfoldNodes_eq T e₀ aW t.x t.y b yOut (t' :: ts), unfoldOwns_cons_cons]
    simp [unfoldPrevs, unfoldTriple]

/-- Whether every corner of a segment but the last. -/
def notLasts (ts : List SegTerm) : List Bool := (ts.map fun _ => true).dropLast ++ [false]

/-- The new ribbons of one corner of an unfolded segment with their addresses: the new leg and the outer `Y` ribbon,
and but for the last corner its host ribbon and the ribbon its junction writes. -/
def freshOf (m : Macro) (aW : ℕ) (t : SegTerm) (more : Bool) : List (ℕ × ℕ) :=
  if more then [(t.ℓ, m.address t.r), (t.x, m.address t.x), (t.yo, aW), (t.y, aW)] else
    [(t.ℓ, m.address t.r), (t.yo, aW)]

/-- **The new ribbons of an unfolded segment in closed form** (`unfoldFresh`). -/
theorem unfoldFresh_eq (m : Macro) (aW : ℕ) :
    ∀ ts : List SegTerm, ts ≠ [] → unfoldFresh m aW ts = (ts.zip (notLasts ts)).flatMap fun p => freshOf m aW p.1 p.2
  | [], h => absurd rfl h
  | [t], _ => by simp [unfoldFresh, notLasts, freshOf]
  | t :: t' :: ts, _ => by
    rw [unfoldFresh, unfoldFresh_eq m aW (t' :: ts) (List.cons_ne_nil _ _)]
    have e : notLasts (t :: t' :: ts) = true :: notLasts (t' :: ts) := by
      simp [notLasts, List.dropLast_cons_cons]
    rw [e]
    simp [freshOf]

/-- The erasure of a name from a list, by its position. -/
theorem erase_eq_take_drop (l : List ℕ) (a : ℕ) : l.erase a = l.take (l.idxOf a) ++ l.drop (l.idxOf a + 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = a
    · subst h
      simp
    · have hb : (x == a) = false := beq_false_of_ne h
      rw [List.erase_cons, hb, List.idxOf_cons, hb]
      simp [ih]

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run)

/-! ## The names of a chord as programs -/

/-- **The names of a chord read with the input**: a program for every name. -/
structure NamesP (I : Type) (eI : BitEncoding I) where
  rx : Program I ℕ eI NB
  ry : Program I ℕ eI NB
  lx₁ : Program I ℕ eI NB
  ly₂ : Program I ℕ eI NB
  lx₂ : Program I ℕ eI NB
  ly₁ : Program I ℕ eI NB
  a : Program I ℕ eI NB
  h₁ : Program I ℕ eI NB
  b : Program I ℕ eI NB
  c : Program I ℕ eI NB
  h₂ : Program I ℕ eI NB
  d : Program I ℕ eI NB
  e₁ : Program I ℕ eI NB
  u : Program I ℕ eI NB
  w : Program I ℕ eI NB
  e₃ : Program I ℕ eI NB
  a' : Program I ℕ eI NB
  c' : Program I ℕ eI NB

/-- The names of a chord at an input. -/
def NamesP.run {I : Type} {eI : BitEncoding I} (n : NamesP I eI) (i : I) : ChordNames :=
  ⟨n.rx.run i, n.ry.run i, n.lx₁.run i, n.ly₂.run i, n.lx₂.run i, n.ly₁.run i, n.a.run i, n.h₁.run i, n.b.run i,
    n.c.run i, n.h₂.run i, n.d.run i, n.e₁.run i, n.u.run i, n.w.run i, n.e₃.run i, n.a'.run i, n.c'.run i⟩

/-! ## The regions as programs -/

section Regions

variable {I : Type} {eI : BitEncoding I}

/-- The erasure of a name from a list (`List.erase`). -/
def eraseNP (l : Program I (List ℕ) eI nsB) (a : Program I ℕ eI NB) : Program I (List ℕ) eI nsB :=
  appP (takeP (idxOfProgram a l) l) (dropP (addP (idxOfProgram a l) (natProgram 1)) l)

/-- Running the program `eraseNP l a` on `i` returns `(l.run i).erase (a.run i)`. -/
@[simp] theorem eraseNP_run (l : Program I (List ℕ) eI nsB) (a : Program I ℕ eI NB) (i : I) :
    (eraseNP l a).run i = (l.run i).erase (a.run i) := by
  simp [eraseNP, erase_eq_take_drop]

/-- The renaming of one name by another as a list of one pair (`mergeRename`). -/
theorem mergeRename_single (a b e : ℕ) : mergeRename [(a, b)] e = if e = b then a else e := by
  unfold mergeRename
  by_cases h : e = b
  · subst h
    simp
  · have h' : ¬ b = e := fun h' => h h'.symm
    simp [h, h']

/-- **The corners of a segment** (`segCorners`). -/
def segCornersProgram (C : CoreLabels) (start : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) :
    Program I (List MacroVertex) eI VsB :=
  let t : Program ((SegTerm × ℕ) × I) SegTerm (prodBitEncoding (prodBitEncoding SegB NB) eI) SegB :=
    (projectFirst SegB NB).comp (entProgram _)
  mapWithProgram (zipP 0 ts (consP start (mapWithProgram ts (segOutProgram (entProgram SegB)))))
    (cornerAtShoreProgram C (segShoreProgram t) (segRP t) ((projectSecond SegB NB).comp (entProgram _)) (segOutProgram t))

/-- Running the program `segCornersProgram (ofTable T) start ts` on `i` returns `segCorners T.L (start.run
i) (ts.run i)`. -/
theorem segCornersProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (start : Program I ℕ eI NB)
    (ts : Program I (List SegTerm) eI segsB) (i : I) :
    (segCornersProgram (ofTable T) start ts).run i = segCorners T.L (start.run i) (ts.run i) := by
  rw [segCorners_eq]
  simp [segCornersProgram, cornerAtShoreProgram_run]

/-- **The old region of the chord** (`ReplayTable.chordOld`). -/
def chordOldProgram (C : CoreLabels) (legsX legsY : Program I (List ℕ) eI nsB) (Oold : Program I (List MacroVertex) eI VsB)
    (n : NamesP I eI) : Program I (List MacroVertex) eI VsB :=
  appP (appP (consP (copyNodeProgram C legsX) (consP (copyNodeProgram C legsY) (consP (stripNodeProgram C.stripF n.rx n.e₁ n.u n.lx₁)
    (singleProgram (stripNodeProgram C.stripT n.ly₂ n.w n.e₃ n.ry))))) Oold)
    (consP (cornerNodeProgram C.cornerP n.lx₁ n.a n.h₁) (consP (cornerNodeProgram C.cornerQ n.ly₁ n.h₁ n.b)
      (consP (cornerNodeProgram C.cornerQ n.ly₂ n.c n.h₂) (singleProgram (cornerNodeProgram C.cornerP n.lx₂ n.h₂ n.d)))))

/-- Running the program `chordOldProgram (ofTable T) legsX legsY Oold n` on `i` returns `T.chordOld
(legsX.run i) (legsY.run i) (Oold.run i) (n.run i)`. -/
theorem chordOldProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (legsX legsY : Program I (List ℕ) eI nsB)
    (Oold : Program I (List MacroVertex) eI VsB) (n : NamesP I eI) (i : I) :
    (chordOldProgram (ofTable T) legsX legsY Oold n).run i =
      T.chordOld (legsX.run i) (legsY.run i) (Oold.run i) (n.run i) := by
  have h₁ : (ofTable T).stripF = T.strip false := rfl
  have h₂ : (ofTable T).stripT = T.strip true := rfl
  have h₃ : (ofTable T).cornerP = T.L.corner false := rfl
  have h₄ : (ofTable T).cornerQ = T.L.corner true := rfl
  simp [chordOldProgram, ReplayTable.chordOld, ReplayTable.chordFrame, ReplayTable.chordCorners, copyNodeProgram_run,
    NamesP.run, h₁, h₂, h₃, h₄]

/-- **The interior after the splice** (`chordInterior`): its nodes reading `e₁` for `u`. -/
def chordInteriorProgram (n : NamesP I eI) (Oold : Program I (List MacroVertex) eI VsB) :
    Program I (List MacroVertex) eI VsB :=
  renameNodesProgram.comp (Oold.fanout (singleProgram (n.e₁.fanout n.u)))

/-- Running the program `chordInteriorProgram n Oold` on `i` returns `chordInterior (n.run i) (Oold.run
i)`. -/
theorem chordInteriorProgram_run (n : NamesP I eI) (Oold : Program I (List MacroVertex) eI VsB) (i : I) :
    (chordInteriorProgram n Oold).run i = chordInterior (n.run i) (Oold.run i) := by
  simp only [chordInteriorProgram, Program.comp_run, Program.fanout_run, singleProgram_run, renameNodesProgram_run, chordInterior]
  congr 1
  funext v
  congr 1
  funext e
  rw [mergeRename_single]
  rfl

/-- A corner with its host ribbon out read again as its host ribbon (`SegTerm.xOut`). -/
def xOutProgram (t : Program I SegTerm eI SegB) : Program I SegTerm eI SegB :=
  mkSegProgram (segShoreProgram t) (segRP t) (segOutProgram t) (segℓP t) (segOutProgram t) (segYoProgram t) (segYP t)

/-- Running the program `xOutProgram t` on `i` returns `(t.run i).xOut`. -/
@[simp] theorem xOutProgram_run (t : Program I SegTerm eI SegB) (i : I) : (xOutProgram t).run i = (t.run i).xOut := rfl

/-- **The unfolded segment** (`ReplayTable.unfoldNodes`). -/
def unfoldNodesProgram (C : CoreLabels) (e₀ aW h yIn b yOut : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) :
    Program I (List MacroVertex) eI VsB :=
  let xy : Program (SegTerm × I) (ℕ × ℕ) (prodBitEncoding SegB eI) (prodBitEncoding NB NB) :=
    (segXP (entProgram SegB)).fanout (segYP (entProgram SegB))
  let xys : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)) := mapWithProgram ts xy
  let prevs := consP (h.fanout yIn) xys
  let owns := appP (takeP (subP (lengthProgram xys) (natProgram 1)) xys) (singleProgram (b.fanout yOut))
  let PB := prodBitEncoding (prodBitEncoding SegB (prodBitEncoding NB NB)) (prodBitEncoding NB NB)
  let t : Program ((((SegTerm × (ℕ × ℕ)) × (ℕ × ℕ))) × I) SegTerm (prodBitEncoding PB eI) SegB :=
    (projectFirst SegB _).comp ((projectFirst _ _).comp (entProgram PB))
  let prev : Program ((((SegTerm × (ℕ × ℕ)) × (ℕ × ℕ))) × I) (ℕ × ℕ) (prodBitEncoding PB eI) (prodBitEncoding NB NB) :=
    (projectSecond SegB _).comp ((projectFirst _ _).comp (entProgram PB))
  let own : Program ((((SegTerm × (ℕ × ℕ)) × (ℕ × ℕ))) × I) (ℕ × ℕ) (prodBitEncoding PB eI) (prodBitEncoding NB NB) :=
    (projectSecond _ _).comp (entProgram PB)
  flatMapWithProgram (zipP (0, 0) (zipP (0, 0) ts prevs) owns)
    (consP (stripAtProgram C (segShoreProgram t) (segRP t) ((projectSecond NB NB).comp prev) (segYoProgram t) (segℓP t))
      (consP (bundleNodeProgram (inProgram e₀) (inProgram aW) (segYoProgram t) (singleProgram (portP ((projectSecond NB NB).comp own) false)))
        (singleProgram (cornerAtShoreProgram C (segShoreProgram t) (segℓP t) ((projectFirst NB NB).comp prev)
          ((projectFirst NB NB).comp own)))))

/-- Running the program `unfoldNodesProgram (ofTable T) e₀ aW h yIn b yOut ts` on `i` returns the value of
`T.unfoldNodes` given in the statement. -/
theorem unfoldNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW h yIn b yOut : Program I ℕ eI NB)
    (ts : Program I (List SegTerm) eI segsB) (i : I) :
    (unfoldNodesProgram (ofTable T) e₀ aW h yIn b yOut ts).run i =
      T.unfoldNodes (e₀.run i) (aW.run i) (h.run i) (yIn.run i) (b.run i) (yOut.run i) (ts.run i) := by
  rw [unfoldNodes_eq]
  simp [unfoldNodesProgram, unfoldPrevs, unfoldOwns, unfoldTriple, stripAtProgram_run, cornerAtShoreProgram_run, List.dropLast_eq_take]

/-- Whether every corner of a segment but the last (`notLasts`). -/
def notLastsProgram (ts : Program I (List SegTerm) eI segsB) : Program I (List Bool) eI (listBitEncoding BB) :=
  let tr : Program I (List Bool) eI (listBitEncoding BB) := mapWithProgram ts (constant _ BB true)
  appP (takeP (subP (lengthProgram tr) (natProgram 1)) tr) (singleProgram (constant _ BB false))

/-- Running the program `notLastsProgram ts` on `i` returns `notLasts (ts.run i)`. -/
@[simp] theorem notLastsProgram_run (ts : Program I (List SegTerm) eI segsB) (i : I) :
    (notLastsProgram ts).run i = notLasts (ts.run i) := by
  simp [notLastsProgram, notLasts, List.dropLast_eq_take]

/-- **The new ribbons of an unfolded segment with their addresses** (`unfoldFresh`), the segment not empty. -/
def unfoldFreshProgram (m : Program I Macro eI MB) (aW : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) :
    Program I (List (ℕ × ℕ)) eI ribB :=
  let PB := prodBitEncoding SegB BB
  let t : Program ((SegTerm × Bool) × I) SegTerm (prodBitEncoding PB eI) SegB := (projectFirst SegB BB).comp (entProgram PB)
  let more : Program ((SegTerm × Bool) × I) Bool (prodBitEncoding PB eI) BB := (projectSecond SegB BB).comp (entProgram PB)
  let ad := fun (e : Program ((SegTerm × Bool) × I) ℕ (prodBitEncoding PB eI) NB) => e.fanout (addressProgram (inProgram m) e)
  flatMapWithProgram (zipP false ts (notLastsProgram ts))
    (ifProgram more
      (consP ((segℓP t).fanout (addressProgram (inProgram m) (segRP t))) (consP (ad (segXP t))
        (consP ((segYoProgram t).fanout (inProgram aW)) (singleProgram ((segYP t).fanout (inProgram aW))))))
      (consP ((segℓP t).fanout (addressProgram (inProgram m) (segRP t))) (singleProgram ((segYoProgram t).fanout (inProgram aW)))))

/-- Running the program `unfoldFreshProgram m aW ts` on `i` returns `unfoldFresh (m.run i) (aW.run i)
(ts.run i)`. -/
theorem unfoldFreshProgram_run (m : Program I Macro eI MB) (aW : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB)
    (i : I) (ne : ts.run i ≠ []) : (unfoldFreshProgram m aW ts).run i = unfoldFresh (m.run i) (aW.run i) (ts.run i) := by
  rw [unfoldFresh_eq _ _ _ ne]
  simp only [unfoldFreshProgram, flatMapWithProgram_run, zipP_run, notLastsProgram_run]
  congr 1
  funext p
  obtain ⟨t, more⟩ := p
  cases more <;> simp [freshOf]

/-- **The ribbons the move on a chord writes, with their addresses** (`chordSegFresh`), the segment not empty. -/
def chordSegFreshProgram (m : Program I Macro eI MB) (n : NamesP I eI) (IO : Program I (List ℕ) eI nsB)
    (aW : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) : Program I (List (ℕ × ℕ)) eI ribB :=
  appP (appP (singleProgram (n.w.fanout (addressProgram m n.w))) (mapWithProgram IO ((entProgram NB).fanout (addressProgram (inProgram m) (entProgram NB)))))
    (consP (n.c.fanout (addressProgram m n.c)) (unfoldFreshProgram m aW (mapWithProgram ts (xOutProgram (entProgram SegB)))))

/-- Running the program `chordSegFreshProgram m n IO aW ts` on `i` returns `chordSegFresh (m.run i) (n.run
i) (IO.run i) (aW.run i) (ts.run i)`. -/
theorem chordSegFreshProgram_run (m : Program I Macro eI MB) (n : NamesP I eI) (IO : Program I (List ℕ) eI nsB)
    (aW : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) (i : I) (ne : ts.run i ≠ []) :
    (chordSegFreshProgram m n IO aW ts).run i = chordSegFresh (m.run i) (n.run i) (IO.run i) (aW.run i) (ts.run i) := by
  have ne' : (ts.run i).map SegTerm.xOut ≠ [] := by simpa using ne
  simp only [chordSegFreshProgram, appP_run, singleProgram_run, Program.fanout_run, addressProgram_run, mapWithProgram_run, entProgram_run, inProgram_run,
    consP_run]
  rw [unfoldFreshProgram_run _ _ _ _ (by simpa using ne')]
  simp [chordSegFresh, NamesP.run]

/-- **The unfolded new region of the chord** (`ReplayTable.chordUnfolded`). -/
def chordUnfoldedProgram (C : CoreLabels) (legsX legsY : Program I (List ℕ) eI nsB)
    (Onew : Program I (List MacroVertex) eI VsB) (n : NamesP I eI) (e₀ aW : Program I ℕ eI NB)
    (ts : Program I (List SegTerm) eI segsB) : Program I (List MacroVertex) eI VsB :=
  appP (appP (consP (copyNodeProgram C (eraseNP legsX n.rx)) (singleProgram (copyNodeProgram C (eraseNP legsY n.ry)))) Onew)
    (consP (cornerNodeProgram C.cornerQ n.ly₁ n.c n.b)
      (unfoldNodesProgram C e₀ aW n.a n.w n.c n.e₃ (mapWithProgram ts (xOutProgram (entProgram SegB)))))

/-- Running the program `chordUnfoldedProgram (ofTable T) legsX legsY Onew n e₀ aW ts` on `i` returns the
value of `T.chordUnfolded` given in the statement. -/
theorem chordUnfoldedProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (legsX legsY : Program I (List ℕ) eI nsB) (Onew : Program I (List MacroVertex) eI VsB) (n : NamesP I eI)
    (e₀ aW : Program I ℕ eI NB) (ts : Program I (List SegTerm) eI segsB) (i : I) :
    (chordUnfoldedProgram (ofTable T) legsX legsY Onew n e₀ aW ts).run i =
      T.chordUnfolded (legsX.run i) (legsY.run i) (Onew.run i) (n.run i) (e₀.run i) (aW.run i) (ts.run i) := by
  have h₄ : (ofTable T).cornerQ = T.L.corner true := rfl
  simp [chordUnfoldedProgram, ReplayTable.chordUnfolded, copyNodeProgram_run, unfoldNodesProgram_run, NamesP.run, h₄]

/-- The ribbons summed in the old region (`ChordNames.oldInner`). -/
def oldInnerProgram (n : NamesP I eI) (IO : Program I (List ℕ) eI nsB) : Program I (List ℕ) eI nsB :=
  appP (appP (consP n.w (consP n.lx₁ (consP n.ly₂ (consP n.u (consP n.rx (singleProgram n.ry)))))) IO)
    (consP n.h₁ (singleProgram n.h₂))

/-- Running the program `oldInnerProgram n IO` on `i` returns `(n.run i).oldInner (IO.run i)`. -/
@[simp] theorem oldInnerProgram_run (n : NamesP I eI) (IO : Program I (List ℕ) eI nsB) (i : I) :
    (oldInnerProgram n IO).run i = (n.run i).oldInner (IO.run i) := by
  simp [oldInnerProgram, ChordNames.oldInner, ChordNames.colourSums, NamesP.run]

/-- **The writer of tag 3 on a white bigon read as one chord** (`ReplayTable.tag3WriteChordSeg`). -/
def tag3WriteChordSegProgram (C : CoreLabels) (legsX legsY IO : Program I (List ℕ) eI nsB)
    (Oold : Program I (List MacroVertex) eI VsB) (n : NamesP I eI) (e₀ aW : Program I ℕ eI NB)
    (t₁ : Program I SegTerm eI SegB) (rest : Program I (List SegTerm) eI segsB) (m : Program I Macro eI MB) :
    Program I Macro eI MB :=
  replaceProgram m (appP (segCornersProgram C n.d rest) (chordOldProgram C legsX legsY Oold n))
    (chordUnfoldedProgram C legsX legsY (chordInteriorProgram n Oold) n e₀ aW (consP t₁ rest))
    (appP (mapWithProgram (consP t₁ rest) (segOutProgram (entProgram SegB))) (oldInnerProgram n IO))
    (chordSegFreshProgram m n IO aW (consP t₁ rest))

/-- Running the chord segment writer program returns the chord segment write of the table. -/
theorem tag3WriteChordSegProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (legsX legsY IO : Program I (List ℕ) eI nsB) (Oold : Program I (List MacroVertex) eI VsB) (n : NamesP I eI)
    (e₀ aW : Program I ℕ eI NB) (t₁ : Program I SegTerm eI SegB) (rest : Program I (List SegTerm) eI segsB)
    (m : Program I Macro eI MB) (i : I) :
    (tag3WriteChordSegProgram (ofTable T) legsX legsY IO Oold n e₀ aW t₁ rest m).run i =
      T.tag3WriteChordSeg (legsX.run i) (legsY.run i) (IO.run i) (Oold.run i) (n.run i) (e₀.run i) (aW.run i)
        (t₁.run i) (rest.run i) (m.run i) := by
  have ne : (consP t₁ rest).run i ≠ [] := by simp
  simp only [tag3WriteChordSegProgram, replaceProgram_run, appP_run, segCornersProgram_run, chordOldProgram_run, chordUnfoldedProgram_run,
    chordInteriorProgram_run, mapWithProgram_run, segOutProgram_run, entProgram_run, oldInnerProgram_run, chordSegFreshProgram_run _ _ _ _ _ _ ne,
    consP_run]
  rfl

end Regions

end CoreProg

end SymPlGH.Record.Direct
