module

public import SymPlGH.Paper.Section14PlusDiscCOff
public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The operation on the stack of frames as a program (proof of Lemma 14.36)

* `coEntB`, `coFrameB`, `coStateB`, `coOpB`: the encodings of the entries, frames, stacks and operations;
* `coStepP`, `coStepP_run`: **one operation on the stack, as a program**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run appP appP_run addP addP_run
  isNatProgram isNatProgram_run singleProgram singleProgram_run)

/-! ## Encodings -/

/-- An entry of a table. -/
abbrev coEntB : BitEncoding COffEnt := prodBitEncoding stepsBits (prodBitEncoding NB NB)

/-- A frame. -/
abbrev coFrameB : BitEncoding COffFrame := prodBitEncoding NB (listBitEncoding coEntB)

/-- A stack of frames. -/
abbrev coStateB : BitEncoding (List COffFrame) := listBitEncoding coFrameB

/-- An operation. -/
abbrev coOpB : BitEncoding COffOp := prodBitEncoding NB NB

/-! ## The pieces of the step -/

section Pieces

variable {I : Type} {eI : BitEncoding I}

/-- The entries moved into an arm, as a program. -/
def coShiftP (s : Step) (k : Program I ℕ eI NB) (l : Program I (List COffEnt) eI (listBitEncoding coEntB)) :
    Program I (List COffEnt) eI (listBitEncoding coEntB) :=
  let e := entProgram (eI := eI) coEntB
  let path := (projectFirst stepsBits _).comp e
  let off := (projectFirst NB NB).comp ((projectSecond stepsBits _).comp e)
  let sub := (projectSecond NB NB).comp ((projectSecond stepsBits _).comp e)
  mapWithProgram l ((consP (constant _ stepBits s) path).fanout ((addP off (inProgram k)).fanout sub))

theorem coShiftP_run (s : Step) (k : Program I ℕ eI NB) (l : Program I (List COffEnt) eI (listBitEncoding coEntB))
    (x : I) : (coShiftP s k l).run x = (l.run x).map (coShift s (k.run x)) := by
  simp only [coShiftP, mapWithProgram_run, Program.fanout_run, consP_run, Program.comp_run, constant_run,
    projectFirst_run, projectSecond_run, entProgram_run, addP_run, inProgram_run]
  rfl

/-- The frame of a leaf, as a program. -/
def coLeafP (n : Program I ℕ eI NB) : Program I COffFrame eI coFrameB :=
  n.fanout (singleProgram ((constant _ stepsBits []).fanout ((natProgram 0).fanout n)))

theorem coLeafP_run (n : Program I ℕ eI NB) (x : I) : (coLeafP n).run x = coLeaf (n.run x) := by
  simp only [coLeafP, Program.fanout_run, singleProgram_run, constant_run, natProgram_run]
  rfl

/-- The frame of a composition or tensor product of two frames, as a program. -/
def coJoinP (sl sr : Step) (F G : Program I COffFrame eI coFrameB) : Program I COffFrame eI coFrameB :=
  let f1 := (projectFirst NB _).comp F
  let g1 := (projectFirst NB _).comp G
  let f2 := (projectSecond NB _).comp F
  let g2 := (projectSecond NB _).comp G
  let a := addP (addP (natProgram 1) f1) g1
  a.fanout (consP ((constant _ stepsBits []).fanout ((natProgram 0).fanout a))
    (appP (coShiftP sl (natProgram 1) f2) (coShiftP sr (addP (natProgram 1) f1) g2)))

theorem coJoinP_run (sl sr : Step) (F G : Program I COffFrame eI coFrameB) (x : I) :
    (coJoinP sl sr F G).run x = coJoin sl sr (F.run x) (G.run x) := by
  simp only [coJoinP, Program.fanout_run, consP_run, appP_run, coShiftP_run, addP_run, natProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, constant_run]
  rfl

end Pieces

/-! ## The step -/

/-- **One operation on the stack, as a program.** -/
def coStepP : Program (List COffFrame × COffOp) (List COffFrame) (prodBitEncoding coStateB coOpB) coStateB :=
  let st := projectFirst coStateB coOpB
  let op := projectSecond coStateB coOpB
  let tag := (projectFirst NB NB).comp op
  let num := (projectSecond NB NB).comp op
  let f := getDP (natProgram 0) st coNil
  let g := getDP (natProgram 0) (dropP (natProgram 1) st) coNil
  let rest := dropP (natProgram 2) st
  ifProgram (isNatProgram tag 0) (consP (coLeafP num) st) <|
  ifProgram (isNatProgram tag 1) (consP (coJoinP .compL .compR f g) rest) <|
  ifProgram (isNatProgram tag 2) (consP (coJoinP .tens_l .tens_r f g) rest) <|
  ifProgram (isNatProgram tag 3) (consP g (consP f rest)) st

private theorem coTag_true {I : Type} {eI : BitEncoding I} (k : Program I ℕ eI NB) (n : ℕ) (x : I) :
    (isNatProgram k n).run x = true ↔ k.run x = n := by
  rw [isNatProgram_run, decide_eq_true_iff]

theorem coStepP_run (s : List COffFrame) (o : COffOp) : coStepP.run (s, o) = coStep s o := by
  have hhead (l : List COffFrame) : l.getD 0 coNil = l.headD coNil := by cases l <;> rfl
  have htail (l : List COffFrame) : l.drop 2 = l.tail.tail := by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  simp only [coStepP, coStep, ifProgram_run, coTag_true, consP_run, coLeafP_run, coJoinP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, getDP_run, dropP_run, natProgram_run, hhead, htail, List.drop_one]

end SymPlGH.Paper.Section14Record
