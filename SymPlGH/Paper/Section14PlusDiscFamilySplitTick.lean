module

public import SymPlGH.Paper.Section14PlusDiscFamilySplitCursor

/-! A single descent step for the split of a symbolic string, as a program. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run leP leP_run subP subP_run
  notP notP_run isNatProgram isNatProgram_run singleProgram singleProgram_run appP appP_run)

section Part

variable {I : Type} {eI : BitEncoding I}
    (i z : Program I ℕ eI NB) (b : Program I Bool eI BB)

/-- Retain a child only if it is earlier than its parent. -/
def splitPartIfP : Program I (List (ℕ × Bool)) eI RB :=
  ifProgram (ltP z i) (singleProgram (z.fanout b)) (constant _ RB [])

theorem splitPartIfP_run (x : I) :
    (splitPartIfP i z b).run x = partIf (i.run x) (z.run x) (b.run x) := by
  simp only [splitPartIfP, partIf, ifProgram_run, ltP_run, singleProgram_run, Program.fanout_run,
    constant_run, decide_eq_true_eq]

end Part

/-- Read the children in the order of the oriented port. -/
def childPortsP : Program (WordProgram × ℕ × Bool) (List (ℕ × Bool)) (prodBitEncoding programBits PB) RB :=
  let w := projectFirst programBits PB
  let q := projectSecond programBits PB
  let i := (projectFirst NB BB).comp q
  let b := (projectSecond NB BB).comp q
  let code := wordNodeCodeProgram.comp (getDP i w .empty)
  let tag := (projectFirst NB _).comp code
  let xy := (projectSecond NB _).comp code
  let x := (projectFirst NB NB).comp xy
  let y := (projectSecond NB NB).comp xy
  let l := splitPartIfP i x b
  let r := splitPartIfP i y b
  ifProgram (isNatProgram tag 3) (ifProgram b (appP r l) (appP l r))
    (ifProgram (isNatProgram tag 4) (splitPartIfP i x (notP b)) (singleProgram q))

theorem childPortsP_run (W : WordProgram) (q : ℕ × Bool) :
    childPortsP.run (W, q) = childPorts W q := by
  obtain ⟨i, b⟩ := q
  simp only [childPortsP, childPorts, ifProgram_run, isNatProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, wordNodeCodeProgram_run, getDP_run, appP_run,
    splitPartIfP_run, notP_run, singleProgram_run]
  cases W.getD i .empty with
  | empty => rfl
  | letter _ o => cases o <;> rfl
  | cat _ _ => cases b <;> rfl
  | dual _ => rfl

/-- Transfer a completed port, stop, or descend. Test the length before the zero
distance so that a leading empty port is transferred even at distance zero. -/
def splitTickP : Program (SplitCursor × WordProgram × List ℕ) SplitCursor
    (prodBitEncoding splitCursorB splitSourceB) splitCursorB :=
  let s := projectFirst splitCursorB splitSourceB
  let src := projectSecond splitCursorB splitSourceB
  let w := (projectFirst programBits LNB).comp src
  let lens := (projectSecond programBits LNB).comp src
  let n := (projectFirst NB _).comp s
  let ports := (projectSecond NB _).comp s
  let rest := (projectFirst RB RB).comp ports
  let done := (projectSecond RB RB).comp ports
  let q := getDP (natProgram 0) rest (0, false)
  let tail := dropP (natProgram 1) rest
  let m := getDP ((projectFirst NB BB).comp q) lens 0
  let move := (subP n m).fanout (tail.fanout (appP done (singleProgram q)))
  let down := n.fanout ((appP (childPortsP.comp (w.fanout q)) tail).fanout done)
  ifProgram (isNatProgram (lengthProgram rest) 0) s
    (ifProgram (leP m n) move (ifProgram (isNatProgram n 0) s down))

theorem splitTickP_run (s : SplitCursor) (W : WordProgram) (lens : List ℕ) :
    splitTickP.run (s, W, lens) = splitTick W lens s := by
  obtain ⟨n, rest, done⟩ := s
  simp only [splitTickP, ifProgram_run, isNatProgram_run, lengthProgram_run, leP_run,
    subP_run, appP_run, singleProgram_run, getDP_run, natProgram_run, dropP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    childPortsP_run, decide_eq_true_eq]
  cases rest with
  | nil => rfl
  | cons q tail =>
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero, splitTick]
    cases n <;> rfl

end SymPlGH.Paper.Section14Record
