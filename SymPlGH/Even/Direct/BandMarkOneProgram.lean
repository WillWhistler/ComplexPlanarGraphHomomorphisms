module

public import SymPlGH.Even.Direct.BandMarkOne
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# Programs of the single-coordinate surgery

See Lemma 14.34.
The programs computing the edits of a band system of `BandSurgery` and `BandMarkOne`: the band covering a coordinate
(`locateProgram`), the split of a band (`splitBandProgram`), the isolation of a coordinate (`isolateProgram`), the marks
cleared (`clearMarksProgram`) and one band marked (`markBandProgram`), two names exchanged on the image line
(`swapImgProgram`), one coordinate marked alone (`markOneProgram`) and two coordinates crossed (`crossTwoProgram`),
each with its run lemma for every system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run entProgram
  entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record

/-- The encoding of a number with a system. -/
abbrev nSysB : BitEncoding (ℕ × System Bool) := prodBitEncoding NB sysB

/-- The encoding of two numbers with a system. -/
abbrev nNSysB : BitEncoding ((ℕ × ℕ) × System Bool) := prodBitEncoding (prodBitEncoding NB NB) sysB

/-! ## Locating a coordinate -/

/-- **The bands covering a coordinate**, input `(x, S)`. -/
def coverListProgram : Program (ℕ × System Bool) (List (ℕ × ℕ)) nSysB (listBitEncoding (prodBitEncoding NB NB)) :=
  let I := nSysB
  let x : Program _ ℕ I NB := projectFirst _ _
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let E := prodBitEncoding NB I
  let j : Program _ ℕ E NB := entProgram NB
  let st : Program _ ℕ E NB := startOnProgram.comp (j.fanout ((inProgram (srcProgram.comp S)).fanout (inProgram S)))
  let len : Program _ ℕ E NB := lenOfProgram.comp (j.fanout (inProgram S))
  let xx : Program _ ℕ E NB := inProgram x
  flatMapWithProgram (srcProgram.comp S)
    (ifProgram (andP (leP st xx) (ltP xx (EvenProg.addP st len))) (EvenProg.singleProgram (j.fanout (EvenProg.subP xx st)))
      (constant E (listBitEncoding (prodBitEncoding NB NB)) []))

/-- Running the program `coverListProgram` on `(x, S)` returns `S.coverList x`. -/
@[simp] theorem coverListProgram_run (x : ℕ) (S : System Bool) : coverListProgram.run (x, S) = S.coverList x := by
  simp only [coverListProgram, flatMapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, srcProgram_run, ifProgram_run, andP_run, leP_run, ltP_run, EvenProg.addP_run, EvenProg.subP_run,
    EvenProg.singleProgram_run, entProgram_run, inProgram_run, startOnProgram_run, lenOfProgram_run, constant_run]
  unfold System.coverList System.srcStart
  congr 1
  funext j
  by_cases h : startOn S.lenOf S.src j ≤ x ∧ x < startOn S.lenOf S.src j + S.lenOf j
  · simp [h]
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

/-- **The band and the offset of a coordinate**, input `(x, S)`. -/
def locateProgram : Program (ℕ × System Bool) (ℕ × ℕ) nSysB (prodBitEncoding NB NB) :=
  EvenProg.getDP (natProgram 0) coverListProgram (0, 0)

/-- Running the program `locateProgram` on `(x, S)` returns `S.locate x`. -/
@[simp] theorem locateProgram_run (x : ℕ) (S : System Bool) : locateProgram.run (x, S) = S.locate x := by
  simp only [locateProgram, EvenProg.getDP_run, natProgram_run, coverListProgram_run]
  rfl

/-! ## Splitting a band and isolating a coordinate -/

/-- **A band split at an offset**, input `((i, t), S)`. -/
def splitBandProgram : Program ((ℕ × ℕ) × System Bool) (System Bool) nNSysB sysB :=
  let I := nNSysB
  let i : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let rv : Program _ Bool I BB := revOfProgram.comp (i.fanout S)
  let mk : Program _ Bool I BB := markOfProgram.comp (i.fanout S)
  let len : Program _ ℕ I NB := lenOfProgram.comp (i.fanout S)
  let N : Program _ ℕ I NB := (lengthFramedList bandB).comp (bandsProgram.comp S)
  let N1 : Program _ ℕ I NB := EvenProg.addP N (natProgram 1)
  let b1 : Program _ (Band Bool) I bandB := t.fanout (rv.fanout mk)
  let b2 : Program _ (Band Bool) I bandB := (EvenProg.subP len t).fanout (rv.fanout mk)
  let E := prodBitEncoding NB I
  let j : Program _ ℕ E NB := entProgram NB
  let hit : Program _ Bool E BB := eqP j (inProgram i)
  let fwd : Program _ (List ℕ) E LNB := EvenProg.consP (inProgram N) (EvenProg.singleProgram (inProgram N1))
  let bwd : Program _ (List ℕ) E LNB := EvenProg.consP (inProgram N1) (EvenProg.singleProgram (inProgram N))
  let src' : Program _ (List ℕ) I LNB := flatMapWithProgram (srcProgram.comp S) (ifProgram hit fwd (EvenProg.singleProgram j))
  let img' : Program _ (List ℕ) I LNB :=
    flatMapWithProgram (imgProgram.comp S) (ifProgram hit (ifProgram (inProgram rv) bwd fwd) (EvenProg.singleProgram j))
  (EvenProg.appP (bandsProgram.comp S) (EvenProg.consP b1 (EvenProg.singleProgram b2))).fanout (src'.fanout img')

/-- Running the program `splitBandProgram` on `((i, t), S)` returns `S.splitBand i t`. -/
@[simp] theorem splitBandProgram_run (i t : ℕ) (S : System Bool) :
    splitBandProgram.run ((i, t), S) = S.splitBand i t := by
  simp only [splitBandProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandsProgram_run, srcProgram_run, imgProgram_run, revOfProgram_run, markOfProgram_run, lenOfProgram_run,
    lengthFramedList_run, EvenProg.appP_run, EvenProg.consP_run, EvenProg.singleProgram_run, EvenProg.addP_run,
    EvenProg.subP_run, natProgram_run, flatMapWithProgram_run, ifProgram_run, eqP, equal_run, entProgram_run, inProgram_run]
  unfold System.splitBand replaceOn
  have hf : ∀ new : List ℕ,
      (fun j => if decide (j = i) = true then new else [j]) = fun j => if j = i then new else [j] := by
    intro new
    funext j
    by_cases h : j = i <;> simp [h]
  simp only [hf]

/-- **A coordinate isolated**, input `(x, S)`: the system and the name of the band of the coordinate. -/
def isolateProgram : Program (ℕ × System Bool) (System Bool × ℕ) nSysB (prodBitEncoding sysB NB) :=
  let I := nSysB
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let i : Program _ ℕ I NB := (projectFirst NB NB).comp locateProgram
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp locateProgram
  let pos : Program _ Bool I BB := ltP (natProgram 0) t
  let S1 : Program _ (System Bool) I sysB := ifProgram pos (splitBandProgram.comp ((i.fanout t).fanout S)) S
  let j : Program _ ℕ I NB := ifProgram pos (EvenProg.addP ((lengthFramedList bandB).comp (bandsProgram.comp S)) (natProgram 1)) i
  let big : Program _ Bool I BB := ltP (natProgram 1) (lenOfProgram.comp (j.fanout S1))
  (ifProgram big (splitBandProgram.comp ((j.fanout (natProgram 1)).fanout S1)) S1).fanout
    (ifProgram big ((lengthFramedList bandB).comp (bandsProgram.comp S1)) j)

/-- Running the program `isolateProgram` on `(x, S)` returns `S.isolate x`. -/
@[simp] theorem isolateProgram_run (x : ℕ) (S : System Bool) : isolateProgram.run (x, S) = S.isolate x := by
  simp only [isolateProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    locateProgram_run, ltP_run, natProgram_run, EvenProg.addP_run, lengthFramedList_run, bandsProgram_run,
    lenOfProgram_run, ifProgram_run, splitBandProgram_run]
  unfold System.isolate
  by_cases h0 : 0 < (S.locate x).2
  · by_cases h1 : 1 < (S.splitBand (S.locate x).1 (S.locate x).2).lenOf (S.bands.length + 1) <;> simp [h0, h1]
  · by_cases h1 : 1 < S.lenOf (S.locate x).1 <;> simp [h0, h1]

/-! ## Marks -/

/-- **The marks cleared**, input `S`. -/
def clearMarksProgram : Program (System Bool) (System Bool) sysB sysB :=
  let E := prodBitEncoding (prodBitEncoding NB bandB) sysB
  let b : Program _ (Band Bool) E bandB := (projectSecond NB bandB).comp (entProgram _)
  let b' : Program _ (Band Bool) E bandB :=
    ((projectFirst NB _).comp b).fanout (((projectFirst BB BB).comp ((projectSecond NB _).comp b)).fanout
      (constant E BB false))
  (mapWithProgram (enumProgram bandsProgram) b').fanout (srcProgram.fanout imgProgram)

/-- Running the program `clearMarksProgram` on `S` returns `S.setMarks (fun _ => true) false`. -/
@[simp] theorem clearMarksProgram_run (S : System Bool) :
    clearMarksProgram.run S = S.setMarks (fun _ => true) false := by
  simp only [clearMarksProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapWithProgram_run, enumProgram_run, bandsProgram_run, srcProgram_run, imgProgram_run, entProgram_run, constant_run]
  unfold System.setMarks
  rw [map_mapIdx_pair]
  rfl

/-- **One band marked**, input `(j, S)`: the mark of the band `j` set. -/
def markBandProgram : Program (ℕ × System Bool) (System Bool) nSysB sysB :=
  let I := nSysB
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let E := prodBitEncoding (prodBitEncoding NB bandB) I
  let k : Program _ ℕ E NB := (projectFirst NB bandB).comp (entProgram _)
  let b : Program _ (Band Bool) E bandB := (projectSecond NB bandB).comp (entProgram _)
  let b' : Program _ (Band Bool) E bandB :=
    ((projectFirst NB _).comp b).fanout (((projectFirst BB BB).comp ((projectSecond NB _).comp b)).fanout
      (ifProgram (eqP k (inProgram (projectFirst NB sysB))) (constant E BB true) ((projectSecond BB BB).comp
        ((projectSecond NB _).comp b))))
  (mapWithProgram (enumProgram (bandsProgram.comp S)) b').fanout ((srcProgram.comp S).fanout (imgProgram.comp S))

/-- Running the program `markBandProgram` on `(j, S)` returns `S.setMarks (fun k => decide (k = j))
true`. -/
@[simp] theorem markBandProgram_run (j : ℕ) (S : System Bool) :
    markBandProgram.run (j, S) = S.setMarks (fun k => decide (k = j)) true := by
  simp only [markBandProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapWithProgram_run, enumProgram_run, bandsProgram_run, srcProgram_run, imgProgram_run, entProgram_run, inProgram_run, constant_run,
    ifProgram_run, eqP_run]
  unfold System.setMarks
  rw [map_mapIdx_pair]
  rfl

/-! ## Exchanging two names on the image line -/

/-- **Two names exchanged on the image line**, input `((a, b), S)`. -/
def swapImgProgram : Program ((ℕ × ℕ) × System Bool) (System Bool) nNSysB sysB :=
  let I := nNSysB
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let b : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let E := prodBitEncoding NB I
  let k : Program _ ℕ E NB := entProgram NB
  let img' : Program _ (List ℕ) I LNB :=
    mapWithProgram (imgProgram.comp S) (ifProgram (eqP k (inProgram a)) (inProgram b) (ifProgram (eqP k (inProgram b)) (inProgram a) k))
  (bandsProgram.comp S).fanout ((srcProgram.comp S).fanout img')

/-- Running the program `swapImgProgram` on `((a, b), S)` returns `S.swapImg a b`. -/
@[simp] theorem swapImgProgram_run (a b : ℕ) (S : System Bool) :
    swapImgProgram.run ((a, b), S) = S.swapImg a b := by
  simp only [swapImgProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapWithProgram_run, bandsProgram_run, srcProgram_run, imgProgram_run, entProgram_run, inProgram_run, ifProgram_run, eqP_run]
  unfold System.swapImg
  refine congrArg (fun l => (S.bands, S.src, l)) (congrArg (fun f => S.img.map f) ?_)
  funext k
  by_cases h1 : k = a
  · simp [h1]
  · by_cases h2 : k = b <;> simp [h1, h2]

/-! ## One marked coordinate and two crossed coordinates -/

/-- **One coordinate marked alone**, input `(c, S)`. -/
def markOneProgram : Program (ℕ × System Bool) (System Bool) nSysB sysB :=
  let I := nSysB
  let c : Program _ ℕ I NB := projectFirst _ _
  let S0 : Program _ (System Bool) I sysB := clearMarksProgram.comp (projectSecond _ _)
  let iso : Program _ (System Bool × ℕ) I (prodBitEncoding sysB NB) := isolateProgram.comp (c.fanout S0)
  markBandProgram.comp (((projectSecond sysB NB).comp iso).fanout ((projectFirst sysB NB).comp iso))

/-- Running the program `markOneProgram` on `(c, S)` returns `S.markOne c`. -/
@[simp] theorem markOneProgram_run (c : ℕ) (S : System Bool) : markOneProgram.run (c, S) = S.markOne c := by
  simp only [markOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    clearMarksProgram_run, isolateProgram_run, markBandProgram_run]
  rfl

/-- **Two coordinates crossed**, input `((c₁, c₂), S)`. -/
def crossTwoProgram : Program ((ℕ × ℕ) × System Bool) (System Bool) nNSysB sysB :=
  let I := nNSysB
  let c₁ : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let c₂ : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  let iso₁ : Program _ (System Bool × ℕ) I (prodBitEncoding sysB NB) := isolateProgram.comp (c₁.fanout S)
  let iso₂ : Program _ (System Bool × ℕ) I (prodBitEncoding sysB NB) :=
    isolateProgram.comp (c₂.fanout ((projectFirst sysB NB).comp iso₁))
  swapImgProgram.comp ((((projectSecond sysB NB).comp iso₁).fanout ((projectSecond sysB NB).comp iso₂)).fanout
    ((projectFirst sysB NB).comp iso₂))

/-- Running the program `crossTwoProgram` on `((c₁, c₂), S)` returns `S.crossTwo c₁ c₂`. -/
@[simp] theorem crossTwoProgram_run (c₁ c₂ : ℕ) (S : System Bool) :
    crossTwoProgram.run ((c₁, c₂), S) = S.crossTwo c₁ c₂ := by
  simp only [crossTwoProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isolateProgram_run, swapImgProgram_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
