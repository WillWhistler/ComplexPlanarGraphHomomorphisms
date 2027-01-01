module

public import SymPlGH.Even.Direct.IdWordProgram
public import SymPlGH.Algorithm.Bands.RunsForms
public import SymPlGH.Complexity.Structured.FramedListNatMember
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# Marked band systems as programs

See Section 14 (the interval calculation). The bit encoding of a marked band
system (`sysB`), and the operations of a run step on it as structured programs: the length, sign and mark of a band
(`lenOfProgram`, `revOfProgram`, `markOfProgram`), the last band of a line (`lastOfLineProgram`), sums of lengths
and starts (`sumLenProgram`, `startOnProgram`), the bands after a band (`afterOfProgram`), the trailing part taken by
a winner by a threaded fold (`trailSplitProgram`), the number of whole turns (`batchKProgram`), the bands of a turn
(`turnBandsProgram`) and the records (`moveRecProgram`, `batchRecProgram`, `isoRecProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-! ## The encoding -/

/-- The bit encoding of a marked band. -/
abbrev bandB : BitEncoding (Band Bool) := prodBitEncoding NB (prodBitEncoding BB BB)

/-- **The bit encoding of a marked band system**: the bands, the source line and the image line. -/
abbrev sysB : BitEncoding (System Bool) := prodBitEncoding (listBitEncoding bandB) (prodBitEncoding LNB LNB)

/-- The bands of a system. -/
def bandsProgram : Program (System Bool) (List (Band Bool)) sysB (listBitEncoding bandB) := projectFirst _ _

/-- The source line of a system. -/
def srcProgram : Program (System Bool) (List ℕ) sysB LNB := (projectFirst LNB LNB).comp (projectSecond _ _)

/-- The image line of a system. -/
def imgProgram : Program (System Bool) (List ℕ) sysB LNB := (projectSecond LNB LNB).comp (projectSecond _ _)

/-- Running the program `bandsProgram` on `S` returns `S.bands`. -/
@[simp] theorem bandsProgram_run (S : System Bool) : bandsProgram.run S = S.bands := rfl
/-- Running the program `srcProgram` on `S` returns `S.src`. -/
@[simp] theorem srcProgram_run (S : System Bool) : srcProgram.run S = S.src := rfl
/-- Running the program `imgProgram` on `S` returns `S.img`. -/
@[simp] theorem imgProgram_run (S : System Bool) : imgProgram.run S = S.img := rfl

/-! ## Bands -/

/-- The band at an index, input `(i, S)`. -/
def bandAtProgram : Program (ℕ × System Bool) (Band Bool) (prodBitEncoding NB sysB) bandB :=
  (selectFramedListGetD bandB (0, false, false)).comp
    ((projectFirst _ _).fanout (bandsProgram.comp (projectSecond _ _)))

/-- Running the program `bandAtProgram` on `(i, S)` returns `S.bands[i]?.getD (0, false, false)`. -/
theorem bandAtProgram_run (i : ℕ) (S : System Bool) :
    bandAtProgram.run (i, S) = S.bands[i]?.getD (0, false, false) := by
  simp [bandAtProgram, Program.comp_run, Program.fanout_run, selectFramedListGetD_run]

/-- The length of a band is read from its entry, with a zero default. -/
theorem lenOf_eq_getD (S : System Bool) (i : ℕ) : S.lenOf i = (S.bands[i]?.getD (0, false, false)).1 := by
  unfold System.lenOf
  cases S.bands[i]? <;> rfl

/-- The reversal flag of a band is read from its entry, with a false default. -/
theorem revOf_eq_getD (S : System Bool) (i : ℕ) : S.revOf i = (S.bands[i]?.getD (0, false, false)).2.1 := by
  unfold System.revOf
  cases S.bands[i]? <;> rfl

/-- The mark of a band is read from its entry, with a false default. -/
theorem markOf_eq_getD (S : System Bool) (i : ℕ) : S.markOf i = (S.bands[i]?.getD (0, false, false)).2.2 := by
  unfold System.markOf System.fnOf
  cases S.bands[i]? <;> rfl

/-- **The length of a band**, input `(i, S)`. -/
def lenOfProgram : Program (ℕ × System Bool) ℕ (prodBitEncoding NB sysB) NB := (projectFirst NB _).comp bandAtProgram

/-- **The sign of a band**, input `(i, S)`. -/
def revOfProgram : Program (ℕ × System Bool) Bool (prodBitEncoding NB sysB) BB :=
  (projectFirst BB BB).comp ((projectSecond NB _).comp bandAtProgram)

/-- **The mark of a band**, input `(i, S)`. -/
def markOfProgram : Program (ℕ × System Bool) Bool (prodBitEncoding NB sysB) BB :=
  (projectSecond BB BB).comp ((projectSecond NB _).comp bandAtProgram)

/-- Running the program `lenOfProgram` on `(i, S)` returns `S.lenOf i`. -/
@[simp] theorem lenOfProgram_run (i : ℕ) (S : System Bool) : lenOfProgram.run (i, S) = S.lenOf i := by
  simp only [lenOfProgram, Program.comp_run, bandAtProgram_run, projectFirst_run, lenOf_eq_getD]

/-- Running the program `revOfProgram` on `(i, S)` returns `S.revOf i`. -/
@[simp] theorem revOfProgram_run (i : ℕ) (S : System Bool) : revOfProgram.run (i, S) = S.revOf i := by
  simp only [revOfProgram, Program.comp_run, bandAtProgram_run, projectFirst_run, projectSecond_run, revOf_eq_getD]

/-- Running the program `markOfProgram` on `(i, S)` returns `S.markOf i`. -/
@[simp] theorem markOfProgram_run (i : ℕ) (S : System Bool) : markOfProgram.run (i, S) = S.markOf i := by
  simp only [markOfProgram, Program.comp_run, bandAtProgram_run, projectSecond_run, markOf_eq_getD]

/-! ## Lines -/

/-- **The last band of a line.** -/
def lastOfLineProgram : Program (List ℕ) (Option ℕ) LNB (optionBitEncoding NB) :=
  ifProgram (eqP (lengthFramedList NB) (constant LNB NB 0)) (constant LNB (optionBitEncoding NB) none)
    ((optionSome NB).comp ((selectFramedListGetD NB 0).comp ((subtract.comp ((lengthFramedList NB).fanout
      (constant LNB NB 1))).fanout (Program.identity LNB))))

/-- Running the program `lastOfLineProgram` on `l` returns `l.getLast?`. -/
@[simp] theorem lastOfLineProgram_run (l : List ℕ) : lastOfLineProgram.run l = l.getLast? := by
  rw [getLast?_eq_getD]
  simp only [lastOfLineProgram, ifProgram_run, eqP, Program.comp_run, Program.fanout_run, lengthFramedList_run, constant_run,
    equal_run, optionSome_run, selectFramedListGetD_run, subtract_run, Program.identity_run,
    List.getD_eq_getElem?_getD]
  by_cases h : l.length = 0 <;> simp [h]

/-- **The total length of a list of bands**, input `(l, S)`. -/
def sumLenProgram : Program (List ℕ × System Bool) ℕ (prodBitEncoding LNB sysB) NB :=
  naturalListSum.comp ((mapFramedList lenOfProgram).comp (attachRetainedToFramedList NB sysB))

/-- Running the program `sumLenProgram` on `(l, S)` returns `(l.map S.lenOf).sum`. -/
@[simp] theorem sumLenProgram_run (l : List ℕ) (S : System Bool) : sumLenProgram.run (l, S) = (l.map S.lenOf).sum := by
  simp only [sumLenProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    naturalListSum_run]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, lenOfProgram_run]

/-- **The start of a band on a line**, input `(i, (l, S))`. -/
def startOnProgram : Program (ℕ × (List ℕ × System Bool)) ℕ (prodBitEncoding NB (prodBitEncoding LNB sysB)) NB :=
  let I := prodBitEncoding NB (prodBitEncoding LNB sysB)
  let i : Program _ ℕ I NB := projectFirst _ _
  let l : Program _ (List ℕ) I LNB := (projectFirst _ _).comp (projectSecond _ _)
  let S : Program _ (System Bool) I sysB := (projectSecond _ _).comp (projectSecond _ _)
  let idx : Program _ ℕ I NB := (firstIndexFramedList NB).comp (i.fanout l)
  sumLenProgram.comp (((projectFirst _ _).comp ((splitAtFramedList NB).comp (idx.fanout l))).fanout S)

/-- Running the program `startOnProgram` on `(i, (l, S))` returns `startOn S.lenOf l i`. -/
@[simp] theorem startOnProgram_run (i : ℕ) (l : List ℕ) (S : System Bool) :
    startOnProgram.run (i, (l, S)) = startOn S.lenOf l i := by
  simp only [startOnProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, splitAtFramedList_run, sumLenProgram_run]
  rw [startOn_eq_sum]

/-- **The bands after a band on a line**, input `(l, a)`. -/
def afterOfProgram : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding LNB NB) LNB :=
  let I := prodBitEncoding LNB NB
  let l : Program _ (List ℕ) I LNB := projectFirst _ _
  let a : Program _ ℕ I NB := projectSecond _ _
  let idx : Program _ ℕ I NB := add.comp (((firstIndexFramedList NB).comp (a.fanout l)).fanout (constant I NB 1))
  (projectSecond _ _).comp ((splitAtFramedList NB).comp (idx.fanout l))

/-- Running the program `afterOfProgram` on `(l, a)` returns `afterOf l a`. -/
@[simp] theorem afterOfProgram_run (l : List ℕ) (a : ℕ) : afterOfProgram.run (l, a) = afterOf l a := by
  simp only [afterOfProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, add_run, constant_run, splitAtFramedList_run]
  rfl

/-- **The number of whole turns**, input `(s, l)`. -/
def batchKProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  let I := prodBitEncoding NB NB
  let s : Program _ ℕ I NB := projectFirst _ _
  let l : Program _ ℕ I NB := projectSecond _ _
  ifProgram (ltP s l) ((projectFirst NB NB).comp (naturalDivMod.comp ((subtract.comp (l.fanout (constant I NB 1))).fanout s)))
    (constant I NB 0)

/-- Running the program `batchKProgram` on `(s, l)` returns `batchK s l`. -/
@[simp] theorem batchKProgram_run (s l : ℕ) : batchKProgram.run (s, l) = batchK s l := by
  simp only [batchKProgram, ifProgram_run, ltP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lessThan_run, naturalDivMod_run, subtract_run, constant_run]
  unfold batchK
  by_cases h : s < l <;> simp [h]

/-! ## The trailing part taken by a winner -/

/-- The bit encoding of the trail state together with the band system. -/
abbrev trStB : BitEncoding ((ℕ × List ℕ × Bool) × System Bool) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding LNB BB)) sysB

/-- The step of the trailing part, the system carried. -/
def trailStepS (x : ((ℕ × List ℕ × Bool) × System Bool) × ℕ) : (ℕ × List ℕ × Bool) × System Bool :=
  (trailStep x.1.2.lenOf x.1.1 x.2, x.1.2)

/-- One band of the trailing part, as a program. -/
def trailClient0 : Program (((ℕ × List ℕ × Bool) × System Bool) × ℕ) ((ℕ × List ℕ × Bool) × System Bool)
    (prodBitEncoding trStB NB) trStB :=
  let I := prodBitEncoding trStB NB
  let L : Program _ ℕ I NB := (projectFirst NB _).comp ((projectFirst _ sysB).comp (projectFirst _ _))
  let T : Program _ (List ℕ) I LNB := (projectFirst LNB BB).comp ((projectSecond NB _).comp
    ((projectFirst _ sysB).comp (projectFirst _ _)))
  let f : Program _ Bool I BB := (projectSecond LNB BB).comp ((projectSecond NB _).comp
    ((projectFirst _ sysB).comp (projectFirst _ _)))
  let S : Program _ (System Bool) I sysB := (projectSecond _ sysB).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := projectSecond _ _
  let lx : Program _ ℕ I NB := lenOfProgram.comp (x.fanout S)
  let take' : Program _ (ℕ × List ℕ × Bool) I (prodBitEncoding NB (prodBitEncoding LNB BB)) :=
    (subtract.comp (L.fanout lx)).fanout
      (((appendFramedList NB).comp (T.fanout ((singletonFramedList NB).comp x))).fanout
      (constant I BB true))
  let stop : Program _ (ℕ × List ℕ × Bool) I (prodBitEncoding NB (prodBitEncoding LNB BB)) :=
    L.fanout (T.fanout (constant I BB false))
  (ifProgram (andP f (ltP lx L)) take' stop).fanout S

/-- Running the program `trailClient0` on `x` returns `trailStepS x`. -/
theorem trailClient0_run (x : ((ℕ × List ℕ × Bool) × System Bool) × ℕ) : trailClient0.run x = trailStepS x := by
  obtain ⟨⟨⟨L, T, f⟩, S⟩, y⟩ := x
  simp only [trailClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
    andP_run, ltP, lessThan_run, lenOfProgram_run, subtract_run, appendFramedList_run, singletonFramedList_run,
    constant_run]
  unfold trailStepS trailStep
  rfl

/-- **One band of the trailing part**, its run the step. -/
def trailClient : Program (((ℕ × List ℕ × Bool) × System Bool) × ℕ) ((ℕ × List ℕ × Bool) × System Bool)
    (prodBitEncoding trStB NB) trStB :=
  trailClient0.transport trailStepS trailClient0_run

/-- Folding the trail step of the program form agrees with the trail step on band lengths and keeps
the system. -/
theorem foldl_trailStepS (S : System Bool) : ∀ (R : List ℕ) (st : ℕ × List ℕ × Bool),
    R.foldl (fun s e => trailStepS (s, e)) (st, S) = (R.foldl (trailStep S.lenOf) st, S)
  | [], _ => rfl
  | x :: R, st => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_trailStepS S R]
      rfl

/-- Folding the trail step does not increase the counter and extends the trail by a prefix of the
input. -/
theorem foldl_trailStep_shape (len : ℕ → ℕ) : ∀ (R : List ℕ) (st : ℕ × List ℕ × Bool),
    (R.foldl (trailStep len) st).1 ≤ st.1 ∧ ∃ k, (R.foldl (trailStep len) st).2.1 = st.2.1 ++ R.take k
  | [], st => ⟨le_rfl, 0, by simp⟩
  | x :: R, st => by
      rw [List.foldl_cons]
      by_cases hc : (st.2.2 && decide (len x < st.1)) = true
      · have e : trailStep len st x = (st.1 - len x, st.2.1 ++ [x], true) := by simp [trailStep, hc]
        obtain ⟨h1, k, h2⟩ := foldl_trailStep_shape len R (trailStep len st x)
        rw [e] at h1 h2 ⊢
        exact ⟨by simp only at h1; omega, k + 1, by
          rw [h2, List.take_succ_cons, List.append_assoc, List.singleton_append]⟩
      · have e : trailStep len st x = (st.1, st.2.1, false) := by
          unfold trailStep
          rw [ite_eq_right hc]
        rw [e, foldl_trailStep_stop]
        exact ⟨le_rfl, 0, by simp⟩

/-- The bit size of a trail state with its band system is the sum of the sizes of its components
    with their framing bits. -/
theorem trStB_size (st : (ℕ × List ℕ × Bool) × System Bool) :
    trStB.size st =
      2 * (2 * natBitEncoding.size st.1.1 + 1 + (2 * LNB.size st.1.2.1 + 1 + 1)) + 1 + sysB.size st.2 := by
  simp only [prodBitEncoding_size, boolBitEncoding_size]

/-- The intermediate states of the trail fold are bounded by a monomial in the input size. -/
theorem trail_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound trStB NB trailStepS (monomialMajorant 4 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding trStB NB).size (st, entries) =
      2 * trStB.size st + 1 + (listBitEncoding NB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding trStB NB).size (st, entries) = n at hin ⊢
  obtain ⟨st0, S⟩ := st
  have run : TM2ThreadedListFold.stateAfter trailStepS (st0, S) consumed =
      (consumed.foldl (trailStep S.lenOf) st0, S) := foldl_trailStepS S consumed st0
  rw [run]
  obtain ⟨h1, k, h2⟩ := foldl_trailStep_shape S.lenOf consumed st0
  generalize consumed.foldl (trailStep S.lenOf) st0 = fin at h1 h2 ⊢
  have hs0 := trStB_size (st0, S)
  have hs1 := trStB_size (fin, S)
  simp only at hs0 hs1
  have hL := natBitEncoding_size_mono h1
  have hT : LNB.size fin.2.1 + 2 = LNB.size st0.2.1 + LNB.size (consumed.take k) := by
    rw [h2]; exact listBitEncoding_size_append NB _ _
  have hc1 : LNB.size (consumed.take k) ≤ LNB.size consumed := listBitEncoding_size_take_le NB _ _
  have hc2 : LNB.size consumed ≤ LNB.size entries := by
    have e : consumed = entries.take consumed.length := by rw [hsplit]; simp
    rw [e]
    exact listBitEncoding_size_take_le NB _ _
  have hin' : (listBitEncoding NB).size entries = LNB.size entries := rfl
  rw [monomialMajorant_eval, pow_one]
  omega

/-- **The trailing part taken by a winner of length `L` from the end of a line**, input `(L, (C, S))`. -/
def trailSplitProgram : Program (ℕ × (List ℕ × System Bool)) (List ℕ × List ℕ)
    (prodBitEncoding NB (prodBitEncoding LNB sysB)) (prodBitEncoding LNB LNB) :=
  let I := prodBitEncoding NB (prodBitEncoding LNB sysB)
  let L : Program _ ℕ I NB := projectFirst _ _
  let C : Program _ (List ℕ) I LNB := (projectFirst _ _).comp (projectSecond _ _)
  let S : Program _ (System Bool) I sysB := (projectSecond _ _).comp (projectSecond _ _)
  let R : Program _ (List ℕ) I LNB := (reverseFramedList NB).comp C
  let init : Program _ ((ℕ × List ℕ × Bool) × System Bool) I trStB :=
    (L.fanout ((constant I LNB []).fanout (constant I BB true))).fanout S
  let fin : Program _ ((ℕ × List ℕ × Bool) × System Bool) I trStB :=
    (threadedListFold trStB NB trailClient 4 1 trail_prefixBound).comp (init.fanout R)
  let t : Program _ (List ℕ) I LNB :=
    (projectFirst LNB BB).comp ((projectSecond NB _).comp ((projectFirst _ sysB).comp fin))
  ((reverseFramedList NB).comp ((projectSecond _ _).comp ((splitAtFramedList NB).comp
    (((lengthFramedList NB).comp t).fanout R)))).fanout ((reverseFramedList NB).comp t)

/-- Running the program `trailSplitProgram` on `(L, (C, S))` returns `trailSplit S.lenOf L C`. -/
@[simp] theorem trailSplitProgram_run (L : ℕ) (C : List ℕ) (S : System Bool) :
    trailSplitProgram.run (L, (C, S)) = trailSplit S.lenOf L C := by
  rw [trailSplit_eq]
  have hfold : ∀ (x : (ℕ × List ℕ × Bool) × System Bool) (R : List ℕ),
      (threadedListFold trStB NB trailClient 4 1 trail_prefixBound).run (x, R) =
        R.foldl (fun s e => trailStepS (s, e)) x := fun _ _ => rfl
  simp only [trailSplitProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, reverseFramedList_run, hfold, foldl_trailStepS, splitAtFramedList_run, lengthFramedList_run]

/-! ## The bands of a turn -/

/-- The context of a turn: the winner, its new length, its new sign, the flip of the turned bands, the condition
`(f ∧ i ∈ X) ∨ i ∈ Y`, and the mark of the winner. -/
abbrev TurnCtx := ((ℕ × ℕ) × (Bool × Bool)) × ((Bool × (List ℕ × List ℕ)) × Bool)

/-- The bit encoding of the turn context. -/
abbrev turnCtxB : BitEncoding TurnCtx :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding BB BB))
    (prodBitEncoding (prodBitEncoding BB (prodBitEncoding LNB LNB)) BB)

/-- One band of a turn, input `((i, band), context)`. -/
def turnEntryProgram : Program ((ℕ × Band Bool) × TurnCtx) (Band Bool)
    (prodBitEncoding (prodBitEncoding NB bandB) turnCtxB) bandB :=
  let I := prodBitEncoding (prodBitEncoding NB bandB) turnCtxB
  let i : Program _ ℕ I NB := (projectFirst NB bandB).comp (projectFirst _ _)
  let bnd : Program _ (Band Bool) I bandB := (projectSecond NB bandB).comp (projectFirst _ _)
  let c1 : Program _ ((ℕ × ℕ) × (Bool × Bool)) I _ := (projectFirst _ _).comp (projectSecond _ _)
  let c2 : Program _ ((Bool × (List ℕ × List ℕ)) × Bool) I _ := (projectSecond _ _).comp (projectSecond _ _)
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp c1)
  let L : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ _).comp c1)
  let ρa : Program _ Bool I BB := (projectFirst BB BB).comp ((projectSecond _ _).comp c1)
  let fl : Program _ Bool I BB := (projectSecond BB BB).comp ((projectSecond _ _).comp c1)
  let f : Program _ Bool I BB := (projectFirst BB _).comp ((projectFirst _ _).comp c2)
  let X : Program _ (List ℕ) I LNB :=
    (projectFirst LNB LNB).comp ((projectSecond BB _).comp ((projectFirst _ _).comp c2))
  let Y : Program _ (List ℕ) I LNB :=
    (projectSecond LNB LNB).comp ((projectSecond BB _).comp ((projectFirst _ _).comp c2))
  let ma : Program _ Bool I BB := (projectSecond _ _).comp c2
  let len : Program _ ℕ I NB := (projectFirst NB _).comp bnd
  let rv : Program _ Bool I BB := (projectFirst BB BB).comp ((projectSecond NB _).comp bnd)
  let mk : Program _ Bool I BB := (projectSecond BB BB).comp ((projectSecond NB _).comp bnd)
  let cond : Program _ Bool I BB :=
    ifProgram (andP f (natMemberProgram.comp (i.fanout X))) (constant I BB true) (natMemberProgram.comp (i.fanout Y))
  let setA : Program _ (Band Bool) I bandB := L.fanout (ρa.fanout ma)
  let modB : Program _ (Band Bool) I bandB :=
    len.fanout ((ifProgram fl (notP rv) rv).fanout (ifProgram mk (constant I BB true) ma))
  ifProgram (eqP i a) setA (ifProgram cond modB bnd)

/-- Running the turn entry program returns the entry of the turned band, the moved bands with
toggled flags, or the old band. -/
theorem turnEntryProgram_run (i : ℕ) (bnd : Band Bool) (a L : ℕ) (ρa fl f : Bool) (X Y : List ℕ) (ma : Bool) :
    turnEntryProgram.run ((i, bnd), (((a, L), (ρa, fl)), ((f, (X, Y)), ma))) =
      if i = a then (L, ρa, ma) else
        if (f && decide (i ∈ X)) || decide (i ∈ Y) then (bnd.1, bnd.2.1 ^^ fl, bnd.2.2 || ma) else bnd := by
  obtain ⟨l, r, m⟩ := bnd
  simp only [turnEntryProgram, ifProgram_run, eqP, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, andP_run, natMemberProgram_run, constant_run, notP_run]
  by_cases hi : i = a
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases f <;> cases fl <;> cases m <;> simp

/-- **The bands of a turn**, input `(T, context)` with the condition `(f ∧ i ∈ X) ∨ i ∈ Y`. -/
def turnBandsProgram : Program (System Bool × (((ℕ × ℕ) × (Bool × Bool)) × (Bool × (List ℕ × List ℕ))))
    (List (Band Bool)) (prodBitEncoding sysB (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB)
      (prodBitEncoding BB BB)) (prodBitEncoding BB (prodBitEncoding LNB LNB)))) (listBitEncoding bandB) :=
  let I := prodBitEncoding sysB (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB)
      (prodBitEncoding BB BB)) (prodBitEncoding BB (prodBitEncoding LNB LNB)))
  let T : Program _ (System Bool) I sysB := projectFirst _ _
  let c1 : Program _ ((ℕ × ℕ) × (Bool × Bool)) I _ := (projectFirst _ _).comp (projectSecond _ _)
  let c2 : Program _ (Bool × (List ℕ × List ℕ)) I _ := (projectSecond _ _).comp (projectSecond _ _)
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp c1)
  let ma : Program _ Bool I BB := markOfProgram.comp (a.fanout T)
  let ctx : Program _ TurnCtx I turnCtxB := c1.fanout (c2.fanout ma)
  (mapFramedList turnEntryProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB bandB) turnCtxB).comp
    (((enumerateFramedList bandB).comp (bandsProgram.comp T)).fanout ctx))

/-- Running the program `turnBandsProgram` on `(T, (((a, L), (ρa, fl)), (f, (X, Y))))` returns
`turnBands T a L ρa fl (fun i => (f && decide (i ∈ X)) || decide (i ∈ Y))`. -/
@[simp] theorem turnBandsProgram_run (T : System Bool) (a L : ℕ) (ρa fl f : Bool) (X Y : List ℕ) :
    turnBandsProgram.run (T, (((a, L), (ρa, fl)), (f, (X, Y)))) =
      turnBands T a L ρa fl (fun i => (f && decide (i ∈ X)) || decide (i ∈ Y)) := by
  simp only [turnBandsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    bandsProgram_run, enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    markOfProgram_run]
  rw [show ((turnEntryProgram.run ∘ fun entry => (entry, (((a, L), (ρa, fl)), ((f, (X, Y)), T.markOf a)))) :
      ℕ × Band Bool → Band Bool) = fun e => turnEntryProgram.run (e, (((a, L), (ρa, fl)), ((f, (X, Y)),
        T.markOf a))) from rfl, map_mapIdx_pair]
  unfold turnBands
  congr 1
  funext i bnd
  rw [turnEntryProgram_run]

/-! ## Records -/

/-- **A move record**, input `(l, s, ρ)`. -/
def moveRecProgram : Program (ℕ × ℕ × Bool) MRecord SlB mrecBits :=
  let I := SlB
  let code : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) I mRCB :=
    (constant I NB 1).fanout ((projectFirst _ _).fanout (((projectFirst NB BB).comp (projectSecond _ _)).fanout
      (((projectSecond NB BB).comp (projectSecond _ _)).fanout ((constant I BB false).fanout
        (constant I (listBitEncoding SlB) [])))))
  Structured.Program.ofEncodedWord mrecBits ((encodeAsBits mRCB).comp code) (fun x => .move x.1 x.2.1 x.2.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `moveRecProgram` on `(l, s, ρ)` returns `.move l s ρ`. -/
@[simp] theorem moveRecProgram_run (l s : ℕ) (ρ : Bool) : moveRecProgram.run (l, s, ρ) = .move l s ρ := rfl

/-- **A batch record**, input `(k, slices)`. -/
def batchRecProgram : Program (ℕ × List (ℕ × ℕ × Bool)) MRecord (prodBitEncoding NB (listBitEncoding SlB)) mrecBits :=
  let I := prodBitEncoding NB (listBitEncoding SlB)
  let code : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) I mRCB :=
    (constant I NB 2).fanout ((projectFirst _ _).fanout ((constant I NB 0).fanout ((constant I BB false).fanout
      ((constant I BB false).fanout (projectSecond _ _)))))
  Structured.Program.ofEncodedWord mrecBits ((encodeAsBits mRCB).comp code) (fun x => .batch x.1 x.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `batchRecProgram` on `(k, sl)` returns `.batch k sl`. -/
@[simp] theorem batchRecProgram_run (k : ℕ) (sl : List (ℕ × ℕ × Bool)) : batchRecProgram.run (k, sl) = .batch k sl :=
  rfl

/-- **An isolation record**, input `(w, ρ, m)`. -/
def isoRecProgram : Program (ℕ × Bool × Bool) MRecord (prodBitEncoding NB (prodBitEncoding BB BB)) mrecBits :=
  let I := prodBitEncoding NB (prodBitEncoding BB BB)
  let code : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) I mRCB :=
    (constant I NB 0).fanout ((projectFirst _ _).fanout ((constant I NB 0).fanout
      (((projectFirst BB BB).comp (projectSecond _ _)).fanout (((projectSecond BB BB).comp (projectSecond _ _)).fanout
        (constant I (listBitEncoding SlB) [])))))
  Structured.Program.ofEncodedWord mrecBits ((encodeAsBits mRCB).comp code) (fun x => .iso x.1 x.2.1 x.2.2)
    fun x => by
      simp only [Program.comp_run, encodeAsBits_run, code, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run]
      rfl

/-- Running the program `isoRecProgram` on `(w, ρ, m)` returns `.iso w ρ m`. -/
@[simp] theorem isoRecProgram_run (w : ℕ) (ρ m : Bool) : isoRecProgram.run (w, ρ, m) = .iso w ρ m := rfl

end SymPlGH.Record.Direct.CompileProg
