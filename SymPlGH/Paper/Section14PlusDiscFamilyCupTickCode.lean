module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupMove
public import SymPlGH.Paper.Section14PlusDiscFamilyInteriorCode
public import SymPlGH.Paper.Section14PlusDiscFamilyBodyCode

/-! One step of cup insertion on the prefix encoding of a symbolic disc. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run
  orBP orBP_run isNatProgram isNatProgram_run appP appP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (X : Program I (List SItem) eI swBits)

section Edit

variable (n : Program I ℕ eI NB) (t : Program I (DTok P) eI (dtokBits P))
    (r : Program I (List (DTok P)) eI (dtoksBits P))

/-- Tags below six encode discs. For these the endpoint test comes before
the descent into the interior. Higher tags are handled as body tokens. -/
def cupEditP : Program I (CupScan P) eI (cupScanB P) :=
  let tag := (projectFirst NB _).comp t
  let width := CupBodyCode.frontLen t
  ifProgram (ltP tag (constant eI NB 6))
    (ifProgram (orBP (isNatProgram n 0) (leP width n))
      (cupRimP lens X n t r) (cupInteriorP W lens X n t r))
    (cupBodyEditP W lens X n t r)

theorem cupEditP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupEditP W lens X n t r).run x = cupEdit Cat ws (X.run x) (n.run x) (t.run x) (r.run x) := by
  simp only [cupEditP, cupEdit, ifProgram_run, ltP_run, leP_run, isNatProgram_run,
    orBP_run, Bool.or_eq_true, decide_eq_true_eq, constant_run, Program.comp_run, projectFirst_run,
    CupBodyCode.frontLen_run, cupRimP_run Cat ws lens X n t r x hl,
    cupInteriorP_run Cat ws W lens X n t r x hw hl, cupBodyEditP_run Cat ws W lens X n t r x hw hl]
  by_cases hb : (t.run x).1 < 6
  · by_cases hc : (t.run x).2.2.2.2 ≤ n.run x <;> simp [hb, hc]
  · simp [hb]

end Edit

variable (s : Program I (CupScan P) eI (cupScanB P))

/-- Stop on an empty suffix. Otherwise append the output of the first
token's edit and retain its new unread suffix and cut. -/
def cupTickP : Program I (CupScan P) eI (cupScanB P) :=
  let out := (projectFirst (dtoksBits P) _).comp s
  let cursor := (projectSecond (dtoksBits P) _).comp s
  let rest := (projectFirst (dtoksBits P) NB).comp cursor
  let n := (projectSecond (dtoksBits P) NB).comp cursor
  let t := getDP (constant eI NB 0) rest cupBlank
  let r := dropP (constant eI NB 1) rest
  let e := cupEditP W lens X n t r
  ifProgram (isNatProgram (lengthProgram rest) 0) s
    ((appP out ((projectFirst (dtoksBits P) _).comp e)).fanout ((projectSecond (dtoksBits P) _).comp e))

theorem cupTickP_run (x : I) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (cupTickP W lens X s).run x = cupTick Cat ws (X.run x) (s.run x) := by
  simp only [cupTickP, ifProgram_run, isNatProgram_run, lengthProgram_run, decide_eq_true_eq,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, appP_run,
    cupEditP_run Cat ws W lens X _ _ _ x hw hl, getDP_run, dropP_run, constant_run]
  unfold cupTick
  cases (s.run x).2.1 with
  | nil => rfl
  | cons y ys =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero]


end SymPlGH.Paper.Section14Record
