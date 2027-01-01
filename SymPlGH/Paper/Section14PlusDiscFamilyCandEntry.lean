module

public import SymPlGH.Paper.Section14PlusDiscFamilyCandPaths
public import SymPlGH.Paper.Section14PlusDiscFamilyCandIndex

/-! Candidate rows on the input of the actual fold-entry converter (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run getDP getDP_run ltP ltP_run)

abbrev C1CandIn (P : PlusData) (Ω I : Type) := (ℕ × (DiscEntry P × Ω)) × I
abbrev c1CandBits (P : PlusData) (Ω : Type) [Fintype Ω] {I : Type} (eI : BitEncoding I) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits P) (finTypeBits Ω))) eI

section Convert
variable {P : PlusData} {I Ω H : Type} [Fintype Ω] [Fintype H] {eI : BitEncoding I}
    {B n N Dn : ℕ} {eA : BitEncoding (ArrBItems n N Dn)}
    (ep : Program I (List (DiscEntry P × (H × Fin B))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits P) (finTypeBits (H × Fin B)))))
    (aP : Program (C1CandIn P (H × Fin B) I) (ArrBItems n N Dn) (c1CandBits P (H × Fin B) eI) eA)

abbrev c1CandEntryP : Program (C1CandIn P Ω I) (DiscEntry P) (c1CandBits P Ω eI) (discEntryBits P) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

abbrev c1CandParentP : Program (C1CandIn P Ω I) ℕ (c1CandBits P Ω eI) NB :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The unmodified slots indexed by hole and block, also used by the piece program. -/
abbrev c1CandRowP := rawC1RowP (inProgram ep) (rawC1PathsP c1CandEntryP aP)

/-- Raw rows of the converter, to be guarded only at the direction-code read. -/
abbrev c1CandRowsP (r : ℕ) := rawC1RowsP (inProgram ep) (rawC1PathsP c1CandEntryP aP) r

theorem c1CandRowsP_run (r : ℕ) (y : C1CandIn P (H × Fin B) I) :
    (c1CandRowsP ep aP r).run y = List.replicate r ((c1CandRowP ep aP).run y) :=
  rawC1RowsP_run _ _ _ _

theorem c1CandRowsP_safe (r : ℕ) (y : C1CandIn P (H × Fin B) I) (v : Fin r) :
    ((safeC1RowsP c1CandParentP (c1CandRowsP ep aP r)).run y).getD v.val [] =
      safeC1Row y.1.1 ((c1CandRowP ep aP).run y) :=
  rawC1RowsP_safe _ _ _ _ _ _

end Convert

section Dir
variable {I : Type} {eI : BitEncoding I} (B r : ℕ)
    (baseP : Program I ℕ eI NB) (candP : Program I (List ℕ) eI (listBitEncoding NB))

/-- Raw direction index for the triple (hole, block, direction) of a symbolic piece.
A missing slot uses the caller's cutoff as a failing row index. -/
def rawC1DirP (stopP : Program I ℕ eI NB) :
    Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) eI) NB :=
  let triple := entProgram (eI := eI) (prodBitEncoding NB (prodBitEncoding NB NB))
  let j := (projectFirst _ _).comp triple
  let tail := (projectSecond _ _).comp triple
  let b := (projectFirst _ _).comp tail
  let k := (projectSecond _ _).comp tail
  let slot := addP (natMulProgram j (natProgram B)) b
  let row := ifProgram (ltP slot (lengthProgram (inProgram candP)))
    (getDP slot (inProgram candP) 0) (inProgram stopP)
  addP (addP (safeC1CutP r (inProgram baseP) row) (natProgram 1)) k

theorem rawC1DirP_run (stopP : Program I ℕ eI NB) (y : I) (j : ℕ) (b : Fin B) (κ : Fin r)
    {u : ℕ} (h : (candP.run y)[j * B + b.val]? = some u) :
    (rawC1DirP B r baseP candP stopP).run ((j,b.val,κ.val), y) = plusDirIdx (baseP.run y) u κ := by
  have hl := (List.getElem?_eq_some_iff.mp h).choose
  simp only [rawC1DirP, addP_run, safeC1CutP_run, inProgram_run, ifProgram_run, ltP_run,
    lengthProgram_run, getDP_run, natMulProgram_run, natProgram_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, List.getD_eq_getElem?_getD, h, Option.getD_some, plusDirIdx]
  simp [hl]

end Dir


end SymPlGH.Paper.Section14Record
