module

public import SymPlGH.Paper.Section14PlusWrapOwnProgram
public import SymPlGH.Paper.Section14PlusWrapSlot

/-! Updating the occurrence and its slot queries when descending through a flattened node. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
open SymPlGH.Paper.Section14Record (aoKey)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (consP consP_run addP addP_run subP subP_run)

/-- Descend to child address `X` through slot `c` of a flattened concatenation at address `i`. -/
def catAddressP : Program ((ℕ × ℕ) × ℕ × Occ) (ℕ × Occ)
    (prodBitEncoding (prodBitEncoding NB NB) OccB) OccB :=
  let xc := projectFirst (prodBitEncoding NB NB) OccB
  let X := (projectFirst NB NB).comp xc
  let c := (projectSecond NB NB).comp xc
  let ia := projectSecond (prodBitEncoding NB NB) OccB
  let i := (projectFirst _ _).comp ia
  let a := (projectSecond _ _).comp ia
  let t := addP (subP i (natProgram 2)) c
  let s := consP (i.fanout c) ((projectFirst _ _).comp a)
  X.fanout ((consP (t.fanout (natProgram 0)) s).fanout ((projectSecond _ _).comp a))

theorem catAddressP_run (X c i : ℕ) (a : Occ) :
    catAddressP.run ((X, c), i, a) = (X, catAddress i c a) := by
  simp only [catAddressP, catAddress, partOcc, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, consP_run, addP_run, subP_run, natProgram_run]

/-- Descend to child address `X` of a flattened dual at address `i`. -/
def dualAddressP : Program (ℕ × ℕ × Occ) (ℕ × Occ) (prodBitEncoding NB OccB) OccB :=
  let X := projectFirst NB OccB
  let ia := projectSecond NB OccB
  let i := (projectFirst _ _).comp ia
  let a := (projectSecond _ _).comp ia
  let t := subP i (natProgram 1)
  let s := consP (i.fanout (natProgram 0)) ((projectFirst _ _).comp a)
  X.fanout ((consP (t.fanout (natProgram 0)) s).fanout ((projectSecond _ _).comp a))

theorem dualAddressP_run (X i : ℕ) (a : Occ) :
    dualAddressP.run (X, i, a) = (X, dualAddress i a) := by
  simp only [dualAddressP, dualAddress, partOcc, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, consP_run, subP_run, natProgram_run]

variable (Sl : Type) [Fintype Sl]

theorem catAddressAoKeyP_run (X c i : ℕ) (a : Occ) :
    ((occAoKeyP Sl).comp catAddressP).run ((X, c), i, a) = aoKey (X, catAddress i c a) := by
  rw [Program.comp_run, catAddressP_run, occAoKeyP_run]

theorem dualAddressAoKeyP_run (X i : ℕ) (a : Occ) :
    ((occAoKeyP Sl).comp dualAddressP).run (X, i, a) = aoKey (X, dualAddress i a) := by
  rw [Program.comp_run, dualAddressP_run, occAoKeyP_run]

end SymPlGH.Paper.Section14Composite
