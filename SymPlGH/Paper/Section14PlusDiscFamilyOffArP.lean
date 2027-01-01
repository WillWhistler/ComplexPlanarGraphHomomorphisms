module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14PlusDiscFamilyOffPorts
public import SymPlGH.Paper.Section14PlusDiscFamilyOffCross

/-! # Arity programs for port strings and crossings

Evaluate the arities from binary counts. The empty string cases are
explicit, so none of these programs needs a positivity assumption.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run subP subP_run)

variable {I : Type} {eI : BitEncoding I} (nP mP : Program I ℕ eI NB)

def coIdArP : Program I ℕ eI NB :=
  ifProgram (isNatProgram nP 0) (natProgram 1)
    (subP (natMulProgram (natProgram 2) nP) (natProgram 1))

def coCupArP : Program I ℕ eI NB :=
  ifProgram (isNatProgram nP 0) (natProgram 1)
    (subP (natMulProgram (natProgram 20) nP) (natProgram 5))

def coCapArP : Program I ℕ eI NB :=
  ifProgram (isNatProgram nP 0) (natProgram 1)
    (subP (addP (natMulProgram (natMulProgram (natProgram 2) nP) nP)
      (natMulProgram (natProgram 14) nP)) (natProgram 1))

@[simp] theorem coIdArP_run (x : I) : (coIdArP nP).run x = coIdAr (nP.run x) := by
  simp only [coIdArP, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, natMulProgram_run,
    decide_eq_true_eq, coIdAr]

@[simp] theorem coCupArP_run (x : I) : (coCupArP nP).run x = coCupAr (nP.run x) := by
  simp only [coCupArP, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, natMulProgram_run,
    decide_eq_true_eq, coCupAr]

@[simp] theorem coCapArP_run (x : I) : (coCapArP nP).run x = coCapAr (nP.run x) := by
  simp only [coCapArP, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, addP_run,
    natMulProgram_run, decide_eq_true_eq, coCapAr]

def coIdSumP : Program I ℕ eI NB :=
  let k := subP nP (natProgram 1)
  ifProgram (isNatProgram nP 0) (natProgram 0) (addP (natProgram 1) (natMulProgram k k))

def coLeftArP : Program I ℕ eI NB :=
  addP (addP (addP (natProgram 1) (natMulProgram (natProgram 12) nP))
    (natMulProgram (natProgram 6) mP)) (coIdSumP nP)

def coRightArP : Program I ℕ eI NB :=
  addP (addP (addP (natProgram 1) (natMulProgram (natProgram 32) nP))
    (natMulProgram (natProgram 30) mP)) (coIdSumP nP)

def coDualArP : Program I ℕ eI NB :=
  addP (addP (coLeftArP nP mP) (natMulProgram (natProgram 2) (coIdArP nP))) (natProgram 42)

@[simp] theorem coIdSumP_run (x : I) : (coIdSumP nP).run x = coIdSum (nP.run x) := by
  simp only [coIdSumP, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, addP_run,
    natMulProgram_run, decide_eq_true_eq, coIdSum]

@[simp] theorem coLeftArP_run (x : I) : (coLeftArP nP mP).run x = coLeftAr (nP.run x) (mP.run x) := by
  simp only [coLeftArP, addP_run, natProgram_run, natMulProgram_run, coIdSumP_run, coLeftAr]

@[simp] theorem coRightArP_run (x : I) : (coRightArP nP mP).run x = coRightAr (nP.run x) (mP.run x) := by
  simp only [coRightArP, addP_run, natProgram_run, natMulProgram_run, coIdSumP_run, coRightAr]

@[simp] theorem coDualArP_run (x : I) : (coDualArP nP mP).run x = coDualAr (nP.run x) (mP.run x) := by
  simp only [coDualArP, addP_run, natProgram_run, natMulProgram_run, coLeftArP_run, coIdArP_run, coDualAr]


end SymPlGH.Paper.Section14Composite
