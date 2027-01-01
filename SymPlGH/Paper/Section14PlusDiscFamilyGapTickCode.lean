module

public import SymPlGH.Paper.Section14PlusDiscFamilyGapTest
public import SymPlGH.Paper.Section14PlusDiscFamilyCupTickCode

/-! Testing placeability at the next token of a symbolic cup insertion. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run leP leP_run
  orBP orBP_run andBP andBP_run addP addP_run isNatProgram isNatProgram_run)
open CupBodyCode

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)

section Test

variable (n : Program I ℕ eI NB) (t : Program I (DTok P) eI (dtokBits P))
    (r : Program I (List (DTok P)) eI (dtoksBits P))

/-- Endpoints always pass. At an interior cut check the two margins of a
wrap, the midpoint of a bend, or the front length of the next token. -/
def gapPassP : Program I Bool eI BB :=
  let tag := (projectFirst NB _).comp t
  let strs := (projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp t)
  let m := sWLenP lens (getDP (constant eI NB 1) strs [])
  let f := frontLen t
  let y := getDP (constant eI NB 0) r cupBlank
  let pass := constant eI BB true
  ifProgram (orBP (isNatProgram n 0) (leP f n)) pass
    (ifProgram (isNatProgram tag 2) (andBP (leP m n) (leP (addP n m) f))
      (ifProgram (isNatProgram tag 3) (equal.comp (n.fanout m))
        (ifProgram (isNatProgram tag 5) (leP n (frontLen y)) pass)))

private theorem gapPass_test (p : Program I ℕ eI NB) (k : ℕ) (x : I) :
    (isNatProgram p k).run x = true ↔ p.run x = k := by
  rw [isNatProgram_run, decide_eq_true_eq]

theorem gapPassP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (gapPassP lens n t r).run x = gapPass Cat ws (n.run x) (t.run x) (r.run x) := by
  simp only [gapPassP, gapPass, ifProgram_run, gapPass_test, frontLen_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, constant_run, leP_run, orBP_run, andBP_run, equal_run, addP_run,
    sWLenP_run ws lens _ x hl, Bool.or_eq_true]
  by_cases h : (t.run x).2.2.2.2 ≤ n.run x <;> simp [h]

end Test

variable (s : Program I (GapScan P) eI (gapScanB P))

/-- On a nonempty suffix advance the empty cup and conjoin the new test
with the placeability flag accumulated on the path. -/
def gapTickP : Program I (GapScan P) eI (gapScanB P) :=
  let c := (projectFirst (cupScanB P) BB).comp s
  let ok := (projectSecond (cupScanB P) BB).comp s
  let cursor := (projectSecond (dtoksBits P) _).comp c
  let rest := (projectFirst (dtoksBits P) NB).comp cursor
  let n := (projectSecond (dtoksBits P) NB).comp cursor
  let t := getDP (constant eI NB 0) rest cupBlank
  let r := dropP (constant eI NB 1) rest
  ifProgram (isNatProgram (lengthProgram rest) 0) s
    ((cupTickP W lens (constant eI swBits []) c).fanout (andBP ok (gapPassP lens n t r)))

theorem gapTickP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (gapTickP W lens s).run x = gapTick Cat ws (s.run x) := by
  simp only [gapTickP, ifProgram_run, gapPass_test, lengthProgram_run, andBP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    cupTickP_run Cat ws W lens _ _ x hw hl, gapPassP_run Cat ws lens _ _ _ x hl,
    dropP_run, getDP_run, gapTick]
  cases (s.run x).1.2.1 with
  | nil => rfl
  | cons t r =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero]

end SymPlGH.Paper.Section14Record
