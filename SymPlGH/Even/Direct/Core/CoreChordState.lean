module

public import SymPlGH.Even.Direct.Core.CoreChordWrite
public import SymPlGH.Even.Direct.Core.CoreNesting
public import SymPlGH.Even.Direct.FreshBase

/-!
# The move of tag 3 on a white bigon read as one chord, on the replay state, as a program

Theorem 14.10 and Lemma 14.23: the move on a chord names its new ribbons
above the fresh base of the state (`MacroState.freshBase`, three times one more than the largest name of the drawing
and of the record, plus two) and appends to the record a continuation of the whole word of `e₃` onto every new `Y`
ribbon (`ReplayTable.tag3StateChord`), keeping the strand starts and the probes and taking the nesting record of the
new drawing.

The largest name is the maximum of a list, a bounded fold whose state is one of its entries (`listMaxProgram`), so the fresh
base is a program (`freshBaseProgram`); the length of the word of `e₃` is read off the lengths of all words of the program
(`wordLensProgram`, `macroWord_length`), and the new `Y` ribbons off the corners of the segment (`chordNewYs`). So the move on
the replay state is one program (`chordStateProgram`, `chordStateProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run leP leP_run boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-! ## The fresh base of a state -/

/-- Folding `max` from `a` gives the maximum of `a` and the list. -/
theorem foldl_max_eq (a : ℕ) : ∀ l : List ℕ, l.foldl max a = max a (l.foldr max 0)
  | [] => by simp
  | x :: l => by
    rw [List.foldl_cons, foldl_max_eq (max a x) l, List.foldr_cons]
    omega

/-- The maximum of a list from `a` is `a` or one of its entries. -/
theorem foldl_max_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl max a ∈ a :: l
  | [], a => List.mem_singleton_self a
  | x :: l, a => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (foldl_max_mem l (max a x)) with h | h
    · rw [h]
      rcases max_choice a x with h' | h'
      · rw [h']
        exact List.mem_cons_self
      · rw [h']
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- One step of the maximum of a list, the client of the fold. -/
def maxStepProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  ifProgram (leP (projectFirst NB NB) (projectSecond NB NB)) (projectSecond NB NB) (projectFirst NB NB)

/-- Running the program `maxStepProgram` on `(a, x)` returns `max a x`. -/
theorem maxStepProgram_run (a x : ℕ) : maxStepProgram.run (a, x) = max a x := by
  simp only [maxStepProgram, ifProgram_run, leP_run, projectFirst_run, projectSecond_run]
  by_cases h : a ≤ x
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- **The largest entry of a list of numbers** (`0` for the empty list), a bounded fold whose state is one of the
entries. -/
def listMaxProgram {I : Type} {eI : BitEncoding I} (l : Program I (List ℕ) eI nsB) : Program I ℕ eI NB :=
  (boundedFold NB NB maxStepProgram 0 1 1).comp ((constant _ NB 0).fanout l)

/-- Running the program `listMaxProgram l` on `i` returns `(l.run i).foldr max 0`. -/
theorem listMaxProgram_run {I : Type} {eI : BitEncoding I} (l : Program I (List ℕ) eI nsB) (i : I) :
    (listMaxProgram l).run i = (l.run i).foldr max 0 := by
  simp only [listMaxProgram, Program.comp_run, Program.fanout_run, constant_run]
  have e : (fun s x => maxStepProgram.run (s, x)) = max := by
    funext s x
    exact maxStepProgram_run s x
  rw [boundedFold_run, e, foldl_max_eq]
  · simp
  intro consumed remaining hsplit
  rw [stateAfter, e, pow_one, one_mul]
  have hs : (prodBitEncoding NB (listBitEncoding NB)).size (0, l.run i) =
      2 * NB.size 0 + 1 + (listBitEncoding NB).size (l.run i) := prodBitEncoding_size _ _ _
  rcases List.mem_cons.mp (foldl_max_mem consumed 0) with h | h
  · rw [h]
    omega
  · have hx : consumed.foldl max 0 ∈ l.run i := by
      rw [hsplit]
      exact List.mem_append_left _ h
    have := elementSize_le_listBitEncodingSize NB hx
    omega

/-- The names of the ribbons of the intervals of a wiring record (`recordNames`). -/
def recordNamesProgram {I : Type} {eI : BitEncoding I}
    (r : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits)) : Program I (List ℕ) eI nsB :=
  flatMapWithProgram r (mapWithProgram ((projectSecond NB _).comp (entProgram wiringEventBits))
    ((projectFirst NB _).comp (entProgram (prodBitEncoding NB (prodBitEncoding NB NB)))))

/-- Running the program `recordNamesProgram r` on `i` returns `recordNames (r.run i)`. -/
@[simp] theorem recordNamesProgram_run {I : Type} {eI : BitEncoding I}
    (r : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits)) (i : I) :
    (recordNamesProgram r).run i = recordNames (r.run i) := by
  simp [recordNamesProgram, recordNames]

/-- **The fresh base of a state** (`MacroState.freshBase`). -/
def freshBaseProgram {I : Type} {eI : BitEncoding I} (s : Program I MacroState eI MSB) : Program I ℕ eI NB :=
  addP (natMulProgram (natProgram 3) (addP (listMaxProgram (appP (mapWithProgram (ribsProgram ((projectFirst MB _).comp s))
    ((projectFirst NB NB).comp (entProgram _)))
    (recordNamesProgram ((projectFirst (listBitEncoding wiringEventBits) _).comp ((projectSecond MB _).comp s)))))
    (natProgram 1))) (natProgram 2)

/-- Running the program `freshBaseProgram s` on `i` returns `(s.run i).freshBase`. -/
@[simp] theorem freshBaseProgram_run {I : Type} {eI : BitEncoding I} (s : Program I MacroState eI MSB) (i : I) :
    (freshBaseProgram s).run i = (s.run i).freshBase := by
  simp [freshBaseProgram, MacroState.freshBase, MacroState.nameBound, listMaxProgram_run]

/-! ## The move on a chord on the replay state -/

/-- **The input of the move on a chord on the replay state**: the state, the table of drawing data, the context, the
four `Y` ribbons `e₁`, `u`, `w`, `e₃`, the internal ribbons and the interior. -/
abbrev ChSIn := MacroState × (DataTab × (ChordCtx × ((ℕ × (ℕ × (ℕ × ℕ))) × (List ℕ × List MacroVertex))))

/-- The encoding of the input of the move on a chord on the replay state. -/
abbrev chSInB : BitEncoding ChSIn :=
  prodBitEncoding MSB (prodBitEncoding dTB (prodBitEncoding chCB (prodBitEncoding
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) (prodBitEncoding nsB VsB))))

/-- **The move of tag 3 on a white bigon read as one chord, on the replay state, as a program**
(`ReplayTable.tag3StateChord`): the move on the drawing above the fresh base of the state, a continuation of the whole
word of `e₃` onto every new `Y` ribbon appended to the record, the strand starts and probes kept, the nesting record of
the new drawing. -/
def chordStateProgram (C : CoreLabels) : Program ChSIn MacroState chSInB MSB :=
  let s : Program ChSIn MacroState chSInB MSB := projectFirst MSB _
  let r := (projectSecond MSB _).comp (Program.identity chSInB)
  let m : Program ChSIn Macro chSInB MB := (projectFirst MB _).comp s
  let t : Program ChSIn DataTab chSInB dTB := (projectFirst dTB _).comp r
  let r₂ := (projectSecond dTB _).comp r
  let ctx : Program ChSIn ChordCtx chSInB chCB := (projectFirst chCB _).comp r₂
  let r₃ := (projectSecond chCB _).comp r₂
  let y4 := (projectFirst _ _).comp r₃
  let e₃ : Program ChSIn ℕ chSInB NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp y4))
  let io : Program ChSIn (List ℕ) chSInB nsB := (projectFirst nsB VsB).comp ((projectSecond _ _).comp r₃)
  let oo : Program ChSIn (List MacroVertex) chSInB VsB := (projectSecond nsB VsB).comp ((projectSecond _ _).comp r₃)
  let w : Program ChSIn ChWIn chSInB chWInB :=
    m.fanout (t.fanout (ctx.fanout (y4.fanout (io.fanout (oo.fanout (freshBaseProgram s))))))
  let m' : Program ChSIn Macro chSInB MB := (chordWriteProgram C).comp w
  let seg := cwSegProgram w
  let ys : Program ChSIn (List ℕ) chSInB nsB :=
    appP (mapWithProgram seg (segYoProgram (entProgram SegB))) (mapWithProgram (takeP (subP (lengthProgram seg) (natProgram 1)) seg) (segYP (entProgram SegB)))
  let len : Program ChSIn ℕ chSInB NB := getDP (addressProgram m e₃) (wordLensProgram.comp (wordsP m)) 0
  let wiring : Program ChSIn (List WiringEvent) chSInB (listBitEncoding wiringEventBits) :=
    (projectFirst _ _).comp ((projectSecond MB _).comp s)
  let rest₄ := (projectSecond _ _).comp ((projectSecond MB _).comp s)
  m'.fanout ((appP wiring (contEventsProgram e₃ len ys)).fanout (((projectFirst _ _).comp rest₄).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp rest₄)).fanout (nestingOfProgram.comp m'))))

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The program of the move on a chord on the replay state computes it**, with the drawing data of the table. -/
theorem chordStateProgram_run (M : LiveMap) (d : ℕ) (s : MacroState) (t : DataTab) (e₁ u w e₃ : ℕ) (IO : List ℕ)
    (Oold : List MacroVertex) :
    (chordStateProgram (ofTable T)).run (s, (t, (chordCtx M d, ((e₁, u, w, e₃), (IO, Oold))))) =
      T.tag3StateChord M (toClear s.1 t).hostIn (toClear s.1 t).root (toClear s.1 t).legs (toClear s.1 t).fringe d e₁
        u w e₃ IO Oold s := by
  have hw := chordWriteProgram_run T M d s.1 t e₁ u w e₃ IO Oold s.freshBase
  unfold chordStateProgram ReplayTable.tag3StateChord
  simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, Program.identity_run,
    freshBaseProgram_run, hw, appP_run, contEventsProgram_run, getDP_run, addressProgram_run, wordLensProgram_run, wordsP_run,
    mapWithProgram_run, segYoProgram_run, segYP_run, entProgram_run, takeP_run, subP_run, lengthProgram_run, natProgram_run, nestingOfProgram_run]
  rw [cwSegProgram_run _ M d _ rfl, macroWord_length]
  simp [chordNewYs, segYs, List.dropLast_eq_take]

end SymPlGH.Record.Direct.CoreProg
