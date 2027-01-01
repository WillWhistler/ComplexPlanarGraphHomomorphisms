module

public import SymPlGH.Paper.Section14PlusWrapSplitProgram

/-! Enumerating the gaps at both operands of every map composition. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run)

variable {I : Type} {eI : BitEncoding I}
    (exprs : Program I (List ENode) eI (listBitEncoding enodeBits))
    (get : Program (ℕ × I) (List ℕ) (prodBitEncoding NB eI) LNB)

/-- Visit all expression nodes in order. At a composition, concatenate the
gaps in the first target with those in the second target. -/
def gapBaseP : Program I (List ℕ) eI LNB :=
  let n := getDP (entProgram NB) (inProgram exprs) (.cup 0)
  let arg := fun k => get.comp ((numP n k).fanout (projectSecond NB eI))
  flatMapWithProgram ((idxsProgram enodeBits).comp exprs)
    (ifProgram (isNatProgram (enodeTagP n) 12) (appP (arg 0) (arg 1))
      (constant (prodBitEncoding NB eI) LNB []))

theorem gapBaseP_run (x : I) :
    (gapBaseP exprs get).run x =
      (List.range (exprs.run x).length).flatMap fun i =>
        match (exprs.run x)[i]? with
        | some (ENode.mcomp a b) => get.run (a, x) ++ get.run (b, x)
        | _ => [] := by
  simp only [gapBaseP, flatMapWithProgram_run, Program.comp_run, idxsProgram_run,
    ifProgram_run, isNatProgram_run, enodeTagP, enodeFieldsP_run, projectFirst_run, getDP_run,
    entProgram_run, inProgram_run, appP_run, Program.fanout_run, numP_run, projectSecond_run,
    constant_run, List.getD_eq_getElem?_getD]
  congr 1
  funext i
  cases h : (exprs.run x)[i]? with
  | none => rfl
  | some e => cases e <;> rfl


end SymPlGH.Paper.Section14Composite
