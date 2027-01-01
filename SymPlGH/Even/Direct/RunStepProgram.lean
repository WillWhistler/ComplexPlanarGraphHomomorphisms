module

public import SymPlGH.Even.Direct.BandSysProgram
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# A run step as a program

See Lemma 14.34. A sequence of strict wins by the same last band on the same line is performed at once, in
polynomial time. The records of the partial turns (`turnRecsProgram`, `consecMovesProgram`, `negMovesIProgram`), one
step of the marked reduction (`mstepProgram`), the four runs of a winner (`srcRunPosProgram`, `srcRunNegProgram`,
`imgRunPosProgram`, `imgRunNegProgram`) and one run step (`rstepProgram`), each a structured program whose run is the
operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-- The encoding of a system with records. -/
abbrev StepB : BitEncoding (System Bool × List MRecord) := prodBitEncoding sysB (listBitEncoding mrecBits)

/-! ## The records of the partial turns -/

/-- The slice of a band, input `(c, S)`: its start, length and sign. -/
def bandSliceProgram : Program (ℕ × System Bool) (ℕ × ℕ × Bool) (prodBitEncoding NB sysB) SlB :=
  let I := prodBitEncoding NB sysB
  let c : Program _ ℕ I NB := projectFirst _ _
  let S : Program _ (System Bool) I sysB := projectSecond _ _
  (startOnProgram.comp (c.fanout ((srcProgram.comp S).fanout S))).fanout (lenOfProgram.fanout revOfProgram)

/-- Running the program `bandSliceProgram` on `(c, S)` returns `(S.srcStart c, S.lenOf c, S.revOf
c)`. -/
@[simp] theorem bandSliceProgram_run (c : ℕ) (S : System Bool) :
    bandSliceProgram.run (c, S) = (S.srcStart c, S.lenOf c, S.revOf c) := by
  simp only [bandSliceProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    srcProgram_run, startOnProgram_run, lenOfProgram_run, revOfProgram_run]
  rfl

/-- The start of a band on the source line, input `(c, S)`. -/
def srcStartProgram : Program (ℕ × System Bool) ℕ (prodBitEncoding NB sysB) NB :=
  startOnProgram.comp ((projectFirst _ _).fanout ((srcProgram.comp (projectSecond _ _)).fanout (projectSecond NB sysB)))

/-- Running the program `srcStartProgram` on `(c, S)` returns `S.srcStart c`. -/
@[simp] theorem srcStartProgram_run (c : ℕ) (S : System Bool) : srcStartProgram.run (c, S) = S.srcStart c := by
  simp only [srcStartProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    srcProgram_run, startOnProgram_run]
  rfl

/-- The move of a band won, input `(c, S)`. -/
def turnRecProgram : Program (ℕ × System Bool) MRecord (prodBitEncoding NB sysB) mrecBits :=
  moveRecProgram.comp (lenOfProgram.fanout (srcStartProgram.fanout revOfProgram))

/-- Running the program `turnRecProgram` on `(c, S)` returns `turnRec S c`. -/
@[simp] theorem turnRecProgram_run (c : ℕ) (S : System Bool) : turnRecProgram.run (c, S) = turnRec S c := by
  simp only [turnRecProgram, Program.comp_run, Program.fanout_run, lenOfProgram_run, srcStartProgram_run,
    revOfProgram_run, moveRecProgram_run]
  rfl

/-- **The moves of the bands won one by one**, input `(U, S)`. -/
def turnRecsProgram :
    Program (List ℕ × System Bool) (List MRecord) (prodBitEncoding LNB sysB) (listBitEncoding mrecBits) :=
  (mapFramedList turnRecProgram).comp (attachRetainedToFramedList NB sysB)

/-- Running the program `turnRecsProgram` on `(U, S)` returns `U.map (turnRec S)`. -/
@[simp] theorem turnRecsProgram_run (U : List ℕ) (S : System Bool) :
    turnRecsProgram.run (U, S) = U.map (turnRec S) := by
  simp only [turnRecsProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, turnRecProgram_run]

/-- **The moves of a partial image turn**, input `(st, (D, S))`. -/
def consecMovesProgram : Program (ℕ × (List ℕ × System Bool)) (List MRecord)
    (prodBitEncoding NB (prodBitEncoding LNB sysB)) (listBitEncoding mrecBits) :=
  let I := prodBitEncoding NB (prodBitEncoding LNB sysB)
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let t : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let d : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ _)
  let st : Program _ ℕ J NB := (projectFirst NB _).comp (projectSecond _ _)
  let D : Program _ (List ℕ) J LNB := (projectFirst LNB sysB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let S : Program _ (System Bool) J sysB :=
    (projectSecond LNB sysB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let pre : Program _ ℕ J NB := sumLenProgram.comp (((projectFirst _ _).comp ((splitAtFramedList NB).comp
    (t.fanout D))).fanout S)
  let entry : Program _ MRecord J mrecBits :=
    moveRecProgram.comp ((lenOfProgram.comp (d.fanout S)).fanout ((add.comp (st.fanout pre)).fanout
      (constant J BB false)))
  (mapFramedList entry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) I).comp
    (((enumerateFramedList NB).comp ((projectFirst LNB sysB).comp (projectSecond _ _))).fanout (Program.identity I)))

/-- Running the program `consecMovesProgram` on `(st, (D, S))` returns `consecMoves S st D`. -/
@[simp] theorem consecMovesProgram_run (st : ℕ) (D : List ℕ) (S : System Bool) :
    consecMovesProgram.run (st, (D, S)) = consecMoves S st D := by
  simp only [consecMovesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Program.identity_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  rw [consecMoves_eq_mapIdx]
  rw [show (List.map (fun x => _) (D.mapIdx fun i e => (i, e))) = _ from map_mapIdx_pair _ _]
  congr 1
  funext t d
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    splitAtFramedList_run, sumLenProgram_run, lenOfProgram_run, add_run, constant_run, moveRecProgram_run]

/-- **The moves of a reversing image run**, input `(s0, (U, S))`. -/
def negMovesIProgram : Program (ℕ × (List ℕ × System Bool)) (List MRecord)
    (prodBitEncoding NB (prodBitEncoding LNB sysB)) (listBitEncoding mrecBits) :=
  let I := prodBitEncoding NB (prodBitEncoding LNB sysB)
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let t : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let u : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ _)
  let s0 : Program _ ℕ J NB := (projectFirst NB _).comp (projectSecond _ _)
  let U : Program _ (List ℕ) J LNB := (projectFirst LNB sysB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let S : Program _ (System Bool) J sysB :=
    (projectSecond LNB sysB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let suf : Program _ ℕ J NB := sumLenProgram.comp (((projectSecond _ _).comp ((splitAtFramedList NB).comp
    ((add.comp (t.fanout (constant J NB 1))).fanout U))).fanout S)
  let entry : Program _ MRecord J mrecBits :=
    moveRecProgram.comp ((lenOfProgram.comp (u.fanout S)).fanout ((add.comp (s0.fanout suf)).fanout
      (constant J BB true)))
  (mapFramedList entry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) I).comp
    (((enumerateFramedList NB).comp ((projectFirst LNB sysB).comp (projectSecond _ _))).fanout (Program.identity I)))

/-- Running the program `negMovesIProgram` on `(s0, (U, S))` returns `negMovesI S s0 U`. -/
@[simp] theorem negMovesIProgram_run (s0 : ℕ) (U : List ℕ) (S : System Bool) :
    negMovesIProgram.run (s0, (U, S)) = negMovesI S s0 U := by
  simp only [negMovesIProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Program.identity_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  rw [negMovesI_eq_mapIdx]
  rw [show (List.map (fun x => _) (U.mapIdx fun i e => (i, e))) = _ from map_mapIdx_pair _ _]
  congr 1
  funext t u
  simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    splitAtFramedList_run, sumLenProgram_run, lenOfProgram_run, add_run, constant_run, moveRecProgram_run]

/-! ## Lines and one step -/

section Bool

variable {I : Type} {eI : BitEncoding I}

/-- Exclusive or. -/
def xorP (x y : Program I Bool eI BB) : Program I Bool eI BB := ifProgram x (notP y) y

/-- Running the program `xorP x y` on `i` returns `(x.run i ^^ y.run i)`. -/
@[simp] theorem xorProgram_run (x y : Program I Bool eI BB) (i : I) : (xorP x y).run i = (x.run i ^^ y.run i) := by
  unfold xorP
  rw [ifProgram_run, notP_run]
  cases x.run i <;> simp

/-- Or. -/
def orP (x y : Program I Bool eI BB) : Program I Bool eI BB := ifProgram x (constant eI BB true) y

/-- Running the program `orP x y` on `i` returns `(x.run i || y.run i)`. -/
@[simp] theorem orP_run (x y : Program I Bool eI BB) (i : I) : (orP x y).run i = (x.run i || y.run i) := by
  unfold orP
  rw [ifProgram_run, constant_run]
  cases x.run i <;> simp

end Bool

/-- The bit encoding of the input of a line operation. -/
abbrev lineOpB : BitEncoding (ℕ × (ℕ × List ℕ)) := prodBitEncoding NB (prodBitEncoding NB LNB)

/-- The parts of a line around the first occurrence of `a`, cut at `idx + e`. -/
def cutLineProgram (e : ℕ) : Program (ℕ × (ℕ × List ℕ)) (List ℕ × List ℕ) lineOpB (prodBitEncoding LNB LNB) :=
  let I := lineOpB
  let a : Program _ ℕ I NB := projectFirst _ _
  let l : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp (projectSecond _ _)
  (splitAtFramedList NB).comp ((add.comp (((firstIndexFramedList NB).comp (a.fanout l)).fanout
    (constant I NB e))).fanout l)

/-- Running the program `cutLineProgram e` on `(a, (b, l))` returns `(l.take (l.idxOf a + e), l.drop
(l.idxOf a + e))`. -/
@[simp] theorem cutLineProgram_run (e a b : ℕ) (l : List ℕ) :
    (cutLineProgram e).run (a, (b, l)) = (l.take (l.idxOf a + e), l.drop (l.idxOf a + e)) := by
  simp [cutLineProgram, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, add_run, constant_run,
    splitAtFramedList_run]

/-- **Insert `b` just after `a`**, input `(a, (b, l))`. -/
def insertAfterProgram : Program (ℕ × (ℕ × List ℕ)) (List ℕ) lineOpB LNB :=
  let I := lineOpB
  let a : Program _ ℕ I NB := projectFirst _ _
  let b : Program _ ℕ I NB := (projectFirst NB LNB).comp (projectSecond _ _)
  let l : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp (projectSecond _ _)
  let c : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := cutLineProgram 1
  ifProgram (natMemberProgram.comp (a.fanout l)) ((appendFramedList NB).comp (((projectFirst _ _).comp c).fanout
    ((consFramedList NB).comp (b.fanout ((projectSecond _ _).comp c))))) l

/-- Running the program `insertAfterProgram` on `(a, (b, l))` returns `insertAfter a b l`. -/
@[simp] theorem insertAfterProgram_run (a b : ℕ) (l : List ℕ) :
    insertAfterProgram.run (a, (b, l)) = insertAfter a b l := by
  simp only [insertAfterProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    natMemberProgram_run, cutLineProgram_run, appendFramedList_run, consFramedList_run]
  rw [insertAfter_eq_take]
  by_cases h : a ∈ l <;> simp [h]

/-- **Insert `b` just before `a`**, input `(a, (b, l))`. -/
def insertBeforeProgram : Program (ℕ × (ℕ × List ℕ)) (List ℕ) lineOpB LNB :=
  let I := lineOpB
  let a : Program _ ℕ I NB := projectFirst _ _
  let b : Program _ ℕ I NB := (projectFirst NB LNB).comp (projectSecond _ _)
  let l : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp (projectSecond _ _)
  let c : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := cutLineProgram 0
  ifProgram (natMemberProgram.comp (a.fanout l)) ((appendFramedList NB).comp (((projectFirst _ _).comp c).fanout
    ((consFramedList NB).comp (b.fanout ((projectSecond _ _).comp c))))) l

/-- Running the program `insertBeforeProgram` on `(a, (b, l))` returns `insertBefore a b l`. -/
@[simp] theorem insertBeforeProgram_run (a b : ℕ) (l : List ℕ) :
    insertBeforeProgram.run (a, (b, l)) = insertBefore a b l := by
  simp only [insertBeforeProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, natMemberProgram_run, cutLineProgram_run, appendFramedList_run, consFramedList_run,
    Nat.add_zero]
  rw [insertBefore_eq_take]
  by_cases h : a ∈ l <;> simp [h]

/-- **Replace `a` by `b`**, input `(a, (b, l))`. -/
def replaceFirstProgram : Program (ℕ × (ℕ × List ℕ)) (List ℕ) lineOpB LNB :=
  let I := lineOpB
  let a : Program _ ℕ I NB := projectFirst _ _
  let b : Program _ ℕ I NB := (projectFirst NB LNB).comp (projectSecond _ _)
  let l : Program _ (List ℕ) I LNB := (projectSecond NB LNB).comp (projectSecond _ _)
  ifProgram (natMemberProgram.comp (a.fanout l)) ((appendFramedList NB).comp
    (((projectFirst _ _).comp (cutLineProgram 0)).fanout
    ((consFramedList NB).comp (b.fanout ((projectSecond _ _).comp (cutLineProgram 1)))))) l

/-- Running the program `replaceFirstProgram` on `(a, (b, l))` returns `replaceFirst a b l`. -/
@[simp] theorem replaceFirstProgram_run (a b : ℕ) (l : List ℕ) :
    replaceFirstProgram.run (a, (b, l)) = replaceFirst a b l := by
  simp only [replaceFirstProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, natMemberProgram_run, cutLineProgram_run, appendFramedList_run, consFramedList_run,
    Nat.add_zero]
  rw [replaceFirst_eq_take]
  by_cases h : a ∈ l <;> simp [h]

/-- The bit encoding of a system with a marked record. -/
abbrev mStepB : BitEncoding (System Bool × MRecord) := prodBitEncoding sysB mrecBits

/-- **One step of the marked reduction.** -/
def mstepProgram : Program (System Bool) (Option (System Bool × MRecord)) sysB (optionBitEncoding mStepB) :=
  let I := sysB
  let S : Program _ (System Bool) I sysB := Program.identity _
  let a? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp srcProgram
  let b? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp imgProgram
  let a : Program _ ℕ I NB := (optionGetD NB 0).comp a?
  let b : Program _ ℕ I NB := (optionGetD NB 0).comp b?
  let both : Program _ Bool I BB := andP ((optionIsSome NB).comp a?) ((optionIsSome NB).comp b?)
  let la : Program _ ℕ I NB := lenOfProgram.comp (a.fanout S)
  let lb : Program _ ℕ I NB := lenOfProgram.comp (b.fanout S)
  let ra : Program _ Bool I BB := revOfProgram.comp (a.fanout S)
  let rb : Program _ Bool I BB := revOfProgram.comp (b.fanout S)
  let ma : Program _ Bool I BB := markOfProgram.comp (a.fanout S)
  let mb : Program _ Bool I BB := markOfProgram.comp (b.fanout S)
  let srcD : Program _ (List ℕ) I LNB := (dropLastFramedList NB).comp srcProgram
  let imgD : Program _ (List ℕ) I LNB := (dropLastFramedList NB).comp imgProgram
  let sb : Program _ ℕ I NB := srcStartProgram.comp (b.fanout S)
  let rab : Program _ Bool I BB := xorP ra rb
  let mba : Program _ Bool I BB := orP mb ma
  let isoR : Program _ (System Bool × MRecord) I mStepB :=
    (bandsProgram.fanout (srcD.fanout imgD)).fanout (isoRecProgram.comp (la.fanout (ra.fanout ma)))
  let set1 : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    (setFramedList bandB).comp ((a.fanout ((subtract.comp (la.fanout lb)).fanout (ra.fanout ma))).fanout bandsProgram)
  let set2 : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    (setFramedList bandB).comp ((b.fanout (lb.fanout (rab.fanout mba))).fanout set1)
  let img' : Program _ (List ℕ) I LNB :=
    ifProgram ra (insertBeforeProgram.comp (a.fanout (b.fanout imgD))) (insertAfterProgram.comp (a.fanout (b.fanout imgD)))
  let srcW : Program _ (System Bool × MRecord) I mStepB :=
    (set2.fanout (srcProgram.fanout img')).fanout (moveRecProgram.comp (lb.fanout (sb.fanout rb)))
  let set3 : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    (setFramedList bandB).comp ((b.fanout ((subtract.comp (lb.fanout la)).fanout (rb.fanout mb))).fanout bandsProgram)
  let set4 : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    (setFramedList bandB).comp ((a.fanout (la.fanout (rab.fanout mba))).fanout set3)
  let src' : Program _ (List ℕ) I LNB :=
    ifProgram rb (insertBeforeProgram.comp (b.fanout (a.fanout srcD))) (insertAfterProgram.comp (b.fanout (a.fanout srcD)))
  let off : Program _ ℕ I NB := ifProgram rb (constant I NB 0) (subtract.comp (lb.fanout la))
  let imgW : Program _ (System Bool × MRecord) I mStepB :=
    (set4.fanout (src'.fanout imgProgram)).fanout
      (moveRecProgram.comp (la.fanout ((add.comp (sb.fanout off)).fanout rb)))
  let set5 : Program _ (List (Band Bool)) I (listBitEncoding bandB) :=
    (setFramedList bandB).comp ((b.fanout (la.fanout (rab.fanout mba))).fanout bandsProgram)
  let tieR : Program _ (System Bool × MRecord) I mStepB :=
    (set5.fanout (srcD.fanout (replaceFirstProgram.comp (a.fanout (b.fanout imgD))))).fanout
      (moveRecProgram.comp (la.fanout (sb.fanout rb)))
  let res : Program _ (System Bool × MRecord) I mStepB :=
    ifProgram (eqP a b) isoR (ifProgram (ltP lb la) srcW (ifProgram (ltP la lb) imgW tieR))
  ifProgram both ((optionSome mStepB).comp res) (constant I _ none)

/-- Running the program `mstepProgram` on `S` returns `mstep S`. -/
theorem mstepProgram_run (S : System Bool) : mstepProgram.run S = mstep S := by
  simp only [mstepProgram, ifProgram_run, eqP, ltP, andP_run, xorProgram_run, orP_run, Program.comp_run, Program.fanout_run,
    Program.identity_run, srcProgram_run, imgProgram_run, bandsProgram_run, lastOfLineProgram_run, optionGetD_run,
    optionIsSome_run, lenOfProgram_run, revOfProgram_run, markOfProgram_run, dropLastFramedList_run,
    srcStartProgram_run, equal_run, lessThan_run, subtract_run, add_run, constant_run, setFramedList_run,
    insertBeforeProgram_run, insertAfterProgram_run, replaceFirstProgram_run, isoRecProgram_run, moveRecProgram_run,
    optionSome_run]
  unfold mstep
  rcases ha : S.src.getLast? with _ | a <;> rcases hb : S.img.getLast? with _ | b
  · simp
  · simp
  · simp
  · simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some]
    by_cases hab : a = b
    · simp [hab]
    · by_cases h1 : S.lenOf b < S.lenOf a
      · simp [hab, h1]
      · by_cases h2 : S.lenOf a < S.lenOf b
        · simp [hab, h1, h2]
        · simp [hab, h1, h2]

/-! ## The runs -/

/-- The bit encoding of the input of a run. -/
abbrev runInB : BitEncoding (System Bool × ℕ) := prodBitEncoding sysB NB

/-- **A source run of a band keeping its order**, input `(S, a)`. -/
def srcRunPosProgram : Program (System Bool × ℕ) (System Bool × List MRecord) runInB StepB :=
  let I := runInB
  let S : Program _ (System Bool) I sysB := projectFirst _ _
  let a : Program _ ℕ I NB := projectSecond _ _
  let img : Program _ (List ℕ) I LNB := imgProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (img.fanout a)
  let sl : Program _ ℕ I NB := sumLenProgram.comp (C.fanout S)
  let la : Program _ ℕ I NB := lenOfProgram.comp (a.fanout S)
  let k : Program _ ℕ I NB := batchKProgram.comp (sl.fanout la)
  let pl : Program _ ℕ I NB := subtract.comp (la.fanout (multiplication.comp (k.fanout sl)))
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (pl.fanout (C.fanout S))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (pl.fanout (sumLenProgram.comp (U.fanout S)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (a.fanout img)).fanout img))
  let img' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (pre.fanout ((consFramedList NB).comp
    (a.fanout ((appendFramedList NB).comp (U.fanout V)))))
  let kpos : Program _ Bool I BB := ltP (constant I NB 0) k
  let bands' : Program _ (List (Band Bool)) I (listBitEncoding bandB) := turnBandsProgram.comp (S.fanout
    (((a.fanout L).fanout ((constant I BB false).fanout (constant I BB false))).fanout (kpos.fanout (C.fanout U))))
  let slices : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) :=
    (mapFramedList bandSliceProgram).comp ((attachRetainedToFramedList NB sysB).comp (C.fanout S))
  let recs : Program _ (List MRecord) I (listBitEncoding mrecBits) := (appendFramedList mrecBits).comp
    ((turnRecsProgram.comp (U.fanout S)).fanout (ifProgram kpos ((singletonFramedList mrecBits).comp
      (batchRecProgram.comp (k.fanout slices))) (constant I _ [])))
  (bands'.fanout ((srcProgram.comp S).fanout img')).fanout recs

/-- Running the program `srcRunPosProgram` on `(S, a)` returns `srcRunPos S a`. -/
theorem srcRunPosProgram_run (S : System Bool) (a : ℕ) : srcRunPosProgram.run (S, a) = srcRunPos S a := by
  simp only [srcRunPosProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgProgram_run, srcProgram_run, afterOfProgram_run, sumLenProgram_run, lenOfProgram_run, batchKProgram_run,
    multiplication_run, subtract_run, trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run,
    appendFramedList_run, consFramedList_run, ltP, lessThan_run, constant_run, turnBandsProgram_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, turnRecsProgram_run, ifProgram_run,
    singletonFramedList_run, batchRecProgram_run]
  unfold srcRunPos posSplit posLen sufLen
  rw [turnSys_eq]
  have hsl : (Function.comp bandSliceProgram.run fun entry => (entry, S)) =
      fun c => (S.srcStart c, S.lenOf c, S.revOf c) := by
    funext c
    simp only [Function.comp_apply, bandSliceProgram_run]
  rw [hsl]
  by_cases hk : 0 < batchK ((afterOf S.img a).map S.lenOf).sum (S.lenOf a) <;> simp [hk]

/-- **A source run of a reversing band**, input `(S, a)`. -/
def srcRunNegProgram : Program (System Bool × ℕ) (System Bool × List MRecord) runInB StepB :=
  let I := runInB
  let S : Program _ (System Bool) I sysB := projectFirst _ _
  let a : Program _ ℕ I NB := projectSecond _ _
  let img : Program _ (List ℕ) I LNB := imgProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (img.fanout a)
  let la : Program _ ℕ I NB := lenOfProgram.comp (a.fanout S)
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (la.fanout (C.fanout S))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (la.fanout (sumLenProgram.comp (U.fanout S)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (a.fanout img)).fanout img))
  let img' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (((appendFramedList NB).comp
    (pre.fanout ((reverseFramedList NB).comp U))).fanout ((consFramedList NB).comp (a.fanout V)))
  let bands' : Program _ (List (Band Bool)) I (listBitEncoding bandB) := turnBandsProgram.comp (S.fanout
    (((a.fanout L).fanout ((constant I BB true).fanout (constant I BB true))).fanout
      ((constant I BB false).fanout ((constant I LNB []).fanout U))))
  (bands'.fanout ((srcProgram.comp S).fanout img')).fanout (turnRecsProgram.comp (U.fanout S))

/-- A disjunction with a false conjunct is the second disjunct. -/
theorem cond_false_nil (U : List ℕ) :
    (fun i => (false && decide (i ∈ ([] : List ℕ))) || decide (i ∈ U)) = fun i => decide (i ∈ U) := by
  funext i
  simp

/-- Running the program `srcRunNegProgram` on `(S, a)` returns `srcRunNeg S a`. -/
theorem srcRunNegProgram_run (S : System Bool) (a : ℕ) : srcRunNegProgram.run (S, a) = srcRunNeg S a := by
  simp only [srcRunNegProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgProgram_run, srcProgram_run, afterOfProgram_run, sumLenProgram_run, lenOfProgram_run, subtract_run,
    trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run, appendFramedList_run,
    consFramedList_run, reverseFramedList_run, constant_run, turnBandsProgram_run, turnRecsProgram_run,
    cond_false_nil]
  unfold srcRunNeg negSplit
  rw [turnSysN_eq]

/-- **An image run of a band keeping its order**, input `(S, b)`. -/
def imgRunPosProgram : Program (System Bool × ℕ) (System Bool × List MRecord) runInB StepB :=
  let I := runInB
  let S : Program _ (System Bool) I sysB := projectFirst _ _
  let b : Program _ ℕ I NB := projectSecond _ _
  let src : Program _ (List ℕ) I LNB := srcProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (src.fanout b)
  let sl : Program _ ℕ I NB := sumLenProgram.comp (C.fanout S)
  let lb : Program _ ℕ I NB := lenOfProgram.comp (b.fanout S)
  let k : Program _ ℕ I NB := batchKProgram.comp (sl.fanout lb)
  let pl : Program _ ℕ I NB := subtract.comp (lb.fanout (multiplication.comp (k.fanout sl)))
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (pl.fanout (C.fanout S))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (pl.fanout (sumLenProgram.comp (U.fanout S)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (b.fanout src)).fanout src))
  let src' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (pre.fanout ((consFramedList NB).comp
    (b.fanout ((appendFramedList NB).comp (U.fanout V)))))
  let kpos : Program _ Bool I BB := ltP (constant I NB 0) k
  let bands' : Program _ (List (Band Bool)) I (listBitEncoding bandB) := turnBandsProgram.comp (S.fanout
    (((b.fanout L).fanout ((constant I BB false).fanout (constant I BB false))).fanout (kpos.fanout (C.fanout U))))
  let st : Program _ ℕ I NB := add.comp ((sumLenProgram.comp (pre.fanout S)).fanout L)
  let sb : Program _ ℕ I NB := srcStartProgram.comp (b.fanout S)
  let bslice : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (singletonFramedList SlB).comp
    ((add.comp (sb.fanout pl)).fanout (sl.fanout (constant I BB false)))
  let recs : Program _ (List MRecord) I (listBitEncoding mrecBits) := (appendFramedList mrecBits).comp
    ((consecMovesProgram.comp (st.fanout (U.fanout S))).fanout (ifProgram kpos ((singletonFramedList mrecBits).comp
      (batchRecProgram.comp (k.fanout bslice))) (constant I _ [])))
  (bands'.fanout (src'.fanout (imgProgram.comp S))).fanout recs

/-- Running the program `imgRunPosProgram` on `(S, b)` returns `imgRunPos S b`. -/
theorem imgRunPosProgram_run (S : System Bool) (b : ℕ) : imgRunPosProgram.run (S, b) = imgRunPos S b := by
  simp only [imgRunPosProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgProgram_run, srcProgram_run, afterOfProgram_run, sumLenProgram_run, lenOfProgram_run, batchKProgram_run,
    multiplication_run, subtract_run, trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run,
    appendFramedList_run, consFramedList_run, ltP, lessThan_run, constant_run, turnBandsProgram_run, add_run,
    srcStartProgram_run, consecMovesProgram_run, ifProgram_run, singletonFramedList_run, batchRecProgram_run]
  unfold imgRunPos posSplit posLen sufLen
  rw [turnSysI_eq]
  by_cases hk : 0 < batchK ((afterOf S.src b).map S.lenOf).sum (S.lenOf b) <;> simp [hk]

/-- **An image run of a reversing band**, input `(S, b)`. -/
def imgRunNegProgram : Program (System Bool × ℕ) (System Bool × List MRecord) runInB StepB :=
  let I := runInB
  let S : Program _ (System Bool) I sysB := projectFirst _ _
  let b : Program _ ℕ I NB := projectSecond _ _
  let src : Program _ (List ℕ) I LNB := srcProgram.comp S
  let C : Program _ (List ℕ) I LNB := afterOfProgram.comp (src.fanout b)
  let lb : Program _ ℕ I NB := lenOfProgram.comp (b.fanout S)
  let sp : Program _ (List ℕ × List ℕ) I (prodBitEncoding LNB LNB) := trailSplitProgram.comp (lb.fanout (C.fanout S))
  let V : Program _ (List ℕ) I LNB := (projectFirst _ _).comp sp
  let U : Program _ (List ℕ) I LNB := (projectSecond _ _).comp sp
  let L : Program _ ℕ I NB := subtract.comp (lb.fanout (sumLenProgram.comp (U.fanout S)))
  let pre : Program _ (List ℕ) I LNB := (projectFirst _ _).comp ((splitAtFramedList NB).comp
    (((firstIndexFramedList NB).comp (b.fanout src)).fanout src))
  let src' : Program _ (List ℕ) I LNB := (appendFramedList NB).comp (((appendFramedList NB).comp
    (pre.fanout ((reverseFramedList NB).comp U))).fanout ((consFramedList NB).comp (b.fanout V)))
  let bands' : Program _ (List (Band Bool)) I (listBitEncoding bandB) := turnBandsProgram.comp (S.fanout
    (((b.fanout L).fanout ((constant I BB true).fanout (constant I BB true))).fanout
      ((constant I BB false).fanout ((constant I LNB []).fanout U))))
  (bands'.fanout (src'.fanout (imgProgram.comp S))).fanout
    (negMovesIProgram.comp ((sumLenProgram.comp (pre.fanout S)).fanout (U.fanout S)))

/-- Running the program `imgRunNegProgram` on `(S, b)` returns `imgRunNeg S b`. -/
theorem imgRunNegProgram_run (S : System Bool) (b : ℕ) : imgRunNegProgram.run (S, b) = imgRunNeg S b := by
  simp only [imgRunNegProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    imgProgram_run, srcProgram_run, afterOfProgram_run, sumLenProgram_run, lenOfProgram_run, subtract_run,
    trailSplitProgram_run, firstIndexFramedList_run, splitAtFramedList_run, appendFramedList_run,
    consFramedList_run, reverseFramedList_run, constant_run, turnBandsProgram_run, negMovesIProgram_run,
    cond_false_nil]
  unfold imgRunNeg negSplit
  rw [turnSysNI_eq]

/-! ## One run step -/

/-- The bit encoding of an optional system with records. -/
abbrev oStepB : BitEncoding (Option (System Bool × List MRecord)) := optionBitEncoding StepB

/-- The step of the marked reduction with its record in a list. -/
def mstepListProgram : Program (System Bool) (Option (System Bool × List MRecord)) sysB oStepB :=
  let I := sysB
  optCase mstepProgram (((([], [], []) : System Bool), MRecord.iso 0 false false))
    ((optionSome StepB).comp (((projectFirst sysB mrecBits).comp (projectFirst _ _)).fanout
      ((singletonFramedList mrecBits).comp ((projectSecond sysB mrecBits).comp (projectFirst mStepB I)))))
    (constant I _ none)

/-- Running the program `mstepListProgram` on `S` returns `(mstep S).map fun x => (x.1, [x.2])`. -/
theorem mstepListProgram_run (S : System Bool) : mstepListProgram.run S = (mstep S).map fun x => (x.1, [x.2]) := by
  unfold mstepListProgram
  rw [optCase_run, mstepProgram_run]
  cases mstep S with
  | none => rfl
  | some x =>
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        singletonFramedList_run, optionSome_run, Option.map_some]

/-- **One run step.** -/
def rstepProgram : Program (System Bool) (Option (System Bool × List MRecord)) sysB oStepB :=
  let I := sysB
  let S : Program _ (System Bool) I sysB := Program.identity _
  let a? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp srcProgram
  let b? : Program _ (Option ℕ) I (optionBitEncoding NB) := lastOfLineProgram.comp imgProgram
  let a : Program _ ℕ I NB := (optionGetD NB 0).comp a?
  let b : Program _ ℕ I NB := (optionGetD NB 0).comp b?
  let both : Program _ Bool I BB := andP ((optionIsSome NB).comp a?) ((optionIsSome NB).comp b?)
  let la : Program _ ℕ I NB := lenOfProgram.comp (a.fanout S)
  let lb : Program _ ℕ I NB := lenOfProgram.comp (b.fanout S)
  let ra : Program _ Bool I BB := revOfProgram.comp (a.fanout S)
  let rb : Program _ Bool I BB := revOfProgram.comp (b.fanout S)
  let ne : Program _ Bool I BB := notP (eqP a b)
  let r1 : Program _ (System Bool × List MRecord) I StepB :=
    ifProgram ra (srcRunNegProgram.comp (S.fanout a)) (srcRunPosProgram.comp (S.fanout a))
  let r2 : Program _ (System Bool × List MRecord) I StepB :=
    ifProgram rb (imgRunNegProgram.comp (S.fanout b)) (imgRunPosProgram.comp (S.fanout b))
  ifProgram both (ifProgram (andP ne (ltP lb la)) ((optionSome StepB).comp r1)
    (ifProgram (andP ne (ltP la lb)) ((optionSome StepB).comp r2) mstepListProgram)) mstepListProgram

/-- Running the program `rstepProgram` on `S` returns `rstep S`. -/
theorem rstepProgram_run (S : System Bool) : rstepProgram.run S = rstep S := by
  simp only [rstepProgram, ifProgram_run, eqP, ltP, andP_run, notP_run, Program.comp_run, Program.fanout_run,
    Program.identity_run, srcProgram_run, imgProgram_run, lastOfLineProgram_run, optionGetD_run, optionIsSome_run,
    lenOfProgram_run, revOfProgram_run, equal_run, lessThan_run, optionSome_run, srcRunNegProgram_run,
    srcRunPosProgram_run, imgRunNegProgram_run, imgRunPosProgram_run, mstepListProgram_run]
  unfold rstep
  rcases ha : S.src.getLast? with _ | a <;> rcases hb : S.img.getLast? with _ | b
  · simp
  · simp
  · simp
  · simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some]
    by_cases hab : a = b
    · simp [hab]
    · by_cases h1 : S.lenOf b < S.lenOf a
      · simp [hab, h1]
      · by_cases h2 : S.lenOf a < S.lenOf b
        · simp [hab, h1, h2]
        · simp [hab, h1, h2]

/-- The state of the reduction: the system and the records so far. -/
abbrev RedB : BitEncoding (System Bool × List MRecord) := StepB

/-- The step of the reduction on its state. -/
def rstepS (x : (System Bool × List MRecord) × Unit) : System Bool × List MRecord := rstepT x.1

/-- One run step on a state of the reduction, as a program. -/
def rstepClient0 : Program ((System Bool × List MRecord) × Unit) (System Bool × List MRecord)
    (prodBitEncoding RedB unitBitEncoding) RedB :=
  let I := prodBitEncoding RedB unitBitEncoding
  let st : Program _ (System Bool × List MRecord) I RedB := projectFirst _ _
  let S : Program _ (System Bool) I sysB := (projectFirst sysB _).comp st
  let acc : Program _ (List MRecord) I (listBitEncoding mrecBits) := (projectSecond sysB _).comp st
  optCase (rstepProgram.comp S) ((([], [], []) : System Bool), [])
    (((projectFirst sysB _).comp (projectFirst StepB I)).fanout ((appendFramedList mrecBits).comp
      (((projectSecond sysB _).comp (projectFirst StepB I)).fanout (acc.comp (projectSecond StepB I)))))
    st

/-- Running the program `rstepClient0` on `x` returns `rstepS x`. -/
theorem rstepClient0_run (x : (System Bool × List MRecord) × Unit) : rstepClient0.run x = rstepS x := by
  obtain ⟨⟨S, acc⟩, u⟩ := x
  unfold rstepClient0
  rw [optCase_run]
  simp only [Program.comp_run, projectFirst_run, rstepProgram_run]
  unfold rstepS rstepT
  cases rstep S with
  | none => rfl
  | some y =>
      simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appendFramedList_run]

/-- **One run step on a state of the reduction**, its run the step. -/
def rstepClient : Program ((System Bool × List MRecord) × Unit) (System Bool × List MRecord)
    (prodBitEncoding RedB unitBitEncoding) RedB :=
  rstepClient0.transport rstepS rstepClient0_run

end SymPlGH.Record.Direct.CompileProg
