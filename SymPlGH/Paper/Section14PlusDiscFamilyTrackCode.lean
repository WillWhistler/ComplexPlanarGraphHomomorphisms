module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrack
public import SymPlGH.Paper.Section14PlusDiscFamilyCupTickCode

/-!
# Tracking the displacement of positions through insertion

Each step follows the empty cup through the same prefix tokens and emits
the path fragment and action selected by the current cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run
  orBP orBP_run andBP andBP_run notP notP_run isNatProgram isNatProgram_run appP appP_run)
open CupBodyCode

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)

section Fragment

variable (n : Program I ℕ eI NB) (t : Program I (DTok P) eI (dtokBits P))
    (r : Program I (List (DTok P)) eI (dtoksBits P))

/-- The contribution of the current token, testing the next token at the
right endpoint of a leg. -/
def cupFragmentP : Program I CupTrace eI cupTraceB :=
  let tag := (projectFirst NB _).comp t
  let y := getDP (constant eI NB 0) r cupBlank
  let ytag := (projectFirst NB _).comp y
  let a := sWLenP lens (firstWord t)
  let test := isNatProgram tag
  let stop := fun k => constant eI cupTraceB ([], k)
  let path := fun p => constant eI cupTraceB (p, 0)
  let interior :=
    ifProgram (test 0) (stop 0)
      (ifProgram (test 1) (path [Step.compR])
        (ifProgram (test 2) (path wrapStepsT)
          (ifProgram (test 3) (stop 2)
            (ifProgram (test 4) (path [Step.compL]) (path [Step.compR, Step.tens_l])))))
  let disc := ifProgram (isNatProgram n 0) (stop 0)
    (ifProgram (leP (frontLen t) n) (stop 1) interior)
  let cut := orBP (ltP n a) (andBP (equal.comp (n.fanout a)) (notP (isNatProgram ytag 7)))
  let body := ifProgram (test 6) (stop 4)
    (ifProgram (test 7)
      (ifProgram (leP n (frontLen y)) (path [Step.tens_l]) (path [Step.tens_r]))
      (ifProgram cut (stop 3) (path [Step.tens_r])))
  ifProgram (ltP tag (constant eI NB 6)) disc body

private theorem cupFragment_test (p : Program I ℕ eI NB) (k : ℕ) (x : I) :
    (isNatProgram p k).run x = true ↔ p.run x = k := by
  rw [isNatProgram_run, decide_eq_true_eq]

theorem cupFragmentP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupFragmentP lens n t r).run x = cupFragment Cat ws (n.run x) (t.run x) (r.run x) := by
  simp only [cupFragmentP, cupFragment, ifProgram_run, cupFragment_test, frontLen_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, getDP_run, constant_run,
    ltP_run, leP_run, orBP_run, andBP_run, notP_run, equal_run,
    sWLenP_run ws lens (firstWord t) x hl, firstWord_run, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h : (t.run x).1 < 6
  · by_cases hlen : (t.run x).2.2.2.2 ≤ n.run x <;> simp [h, hlen]
  · simp [h, isNatProgram_run]

end Fragment

variable (s : Program I (TrackedScan P) eI (trackedScanB P))

/-- Keep the terminal state unchanged. On a nonempty suffix perform one
empty-cup tick, append its path fragment and retain its action. -/
def trackedTickP : Program I (TrackedScan P) eI (trackedScanB P) :=
  let c := (projectFirst (cupScanB P) cupTraceB).comp s
  let trace := (projectSecond (cupScanB P) cupTraceB).comp s
  let cursor := (projectSecond (dtoksBits P) _).comp c
  let rest := (projectFirst (dtoksBits P) NB).comp cursor
  let n := (projectSecond (dtoksBits P) NB).comp cursor
  let t := getDP (constant eI NB 0) rest cupBlank
  let r := dropP (constant eI NB 1) rest
  let z := cupFragmentP lens n t r
  let path := projectFirst stepsBits NB
  let next := (appP (path.comp trace) (path.comp z)).fanout ((projectSecond stepsBits NB).comp z)
  ifProgram (isNatProgram (lengthProgram rest) 0) s
    ((cupTickP W lens (constant eI swBits []) c).fanout next)

theorem trackedTickP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (trackedTickP W lens s).run x = trackedTick Cat ws (s.run x) := by
  simp only [trackedTickP, ifProgram_run, cupFragment_test, lengthProgram_run, appP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    cupTickP_run Cat ws W lens _ _ x hw hl, cupFragmentP_run Cat ws lens _ _ _ x hl,
    dropP_run, getDP_run, trackedTick]
  cases (s.run x).1.2.1 with
  | nil => rfl
  | cons t r =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero]

end SymPlGH.Paper.Section14Record
