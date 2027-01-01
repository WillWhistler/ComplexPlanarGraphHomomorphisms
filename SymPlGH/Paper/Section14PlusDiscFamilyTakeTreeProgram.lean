module

public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTree
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-! Computing the prefix split of a list of symbolic tree tokens. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (subP subP_run addP addP_run orBP orBP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}

def dTreeArityP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let eq := isNatProgram i
  let unary := orBP (eq 0) (orBP (eq 4) (orBP (eq 5) (eq 8)))
  let binary := orBP (eq 1) (orBP (eq 2) (orBP (eq 7) (orBP (eq 11) (eq 12))))
  ifProgram unary (constant eI NB 1) (ifProgram binary (constant eI NB 2) (constant eI NB 0))

private theorem dTreeArityP_run (i : Program I ℕ eI NB) (x : I) :
    (dTreeArityP i).run x = dTreeArity (i.run x) := by
  simp only [dTreeArityP, dTreeArity, ifProgram_run, orBP_run, isNatProgram_run, constant_run,
    Bool.or_eq_true, decide_eq_true_eq]

abbrev dTreeStateBits := prodBitEncoding NB NB

def dTreeStepP : Program ((ℕ × ℕ) × DTok P) (ℕ × ℕ)
    (prodBitEncoding dTreeStateBits (dtokBits P)) dTreeStateBits :=
  let s := projectFirst dTreeStateBits (dtokBits P)
  let a := (projectFirst NB NB).comp s
  let b := (projectSecond NB NB).comp s
  let tok := projectSecond dTreeStateBits (dtokBits P)
  let tag := (projectFirst NB _).comp tok
  let one := constant _ NB 1
  ifProgram (isNatProgram a 0) s ((addP (subP a one) (dTreeArityP tag)).fanout (addP b one))

private theorem dTreeStepP_run (s : ℕ × ℕ) (t : DTok P) : dTreeStepP.run (s,t) = dTreeStep s t := by
  simp only [dTreeStepP, dTreeStep, ifProgram_run, isNatProgram_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, addP_run, subP_run,
    dTreeArityP_run, constant_run]
  split_ifs <;> simp_all

/-- Each counter increases by at most one. The first coordinate is framed twice. -/
private theorem dTreeStep_size (s : ℕ × ℕ) (t : DTok P) :
    dTreeStateBits.size (dTreeStep s t) ≤ dTreeStateBits.size s + 3 := by
  rw [dTreeStep]
  split
  · omega
  · have har : dTreeArity t.1 ≤ 2 := by unfold dTreeArity; split_ifs <;> decide
    have h₁ : NB.size (s.1 - 1 + dTreeArity t.1) ≤ NB.size s.1 + 1 :=
      (natBitEncoding_size_mono (show s.1 - 1 + dTreeArity t.1 ≤ s.1 + 1 by omega)).trans
        (natBitEncoding_size_succ_le _)
    have h₂ : NB.size (s.2 + 1) ≤ NB.size s.2 + 1 := natBitEncoding_size_succ_le _
    simp only [dTreeStateBits, prodBitEncoding_size]
    omega

def dTreeFoldP : Program ((ℕ × ℕ) × List (DTok P)) (ℕ × ℕ)
    (prodBitEncoding dTreeStateBits (dtoksBits P)) dTreeStateBits :=
  linFold dTreeStateBits (dtokBits P) dTreeStepP 0 3 (by
    intro s t
    rw [dTreeStepP_run, zero_mul, Nat.add_zero]
    exact dTreeStep_size s t)

private theorem dTreeFoldP_run (s : ℕ × ℕ) (ts : List (DTok P)) :
    dTreeFoldP.run (s,ts) = ts.foldl dTreeStep s := by
  simp only [dTreeFoldP, linFold_run, dTreeStepP_run]

variable (ts : Program I (List (DTok P)) eI (dtoksBits P))

/-- Compute the first tree length in one fold, then split at that position. -/
def takeDTreesP : Program I (List (DTok P) × List (DTok P)) eI (prodBitEncoding (dtoksBits P) (dtoksBits P)) :=
  let s := dTreeFoldP.comp ((constant eI dTreeStateBits (1,0)).fanout ts)
  let n := (projectSecond NB NB).comp s
  (takeP n ts).fanout (dropP n ts)

theorem takeDTreesP_run (x : I) : (takeDTreesP ts).run x = takeDTrees (ts.run x) := by
  simp only [takeDTreesP, takeDTrees, Program.fanout_run, takeP_run, dropP_run, Program.comp_run,
    constant_run, dTreeFoldP_run, projectSecond_run]


end SymPlGH.Paper.Section14Record
