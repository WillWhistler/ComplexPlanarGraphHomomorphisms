module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffWeight
public import SymPlGH.Paper.Section14PlusExpCoords

/-!
# The weight of a compressed local expression, as a program (Lemma 14.36)

The program `coLocalP` sums the weights of the tokens of a compressed local expression at the given port lengths
(`coLocalP_run`), token by token (`coLocalTokenP_run`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run
  natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run orBP orBP_run)

variable {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI (listBitEncoding NB))

def coLocalTokenP : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB :=
  let tag := (projectFirst NB _).comp (entProgram (eI := eI) ctokenBits)
  let special := orBP (isNatProgram tag 2) (orBP (isNatProgram tag 4) (isNatProgram tag 5))
  ifProgram (isNatProgram tag 1) (natProgram 2)
    (ifProgram special (coLWProgram lensP)
      (ifProgram (isNatProgram tag 7) (natProgram 3) (natProgram 1)))

theorem coLocalTokenP_run (t : CToken) (x : I) :
    (coLocalTokenP lensP).run (t,x) = ecW (coLW (lensP.run x)) t := by
  have htag (k : Program (CToken × I) ℕ (prodBitEncoding ctokenBits eI) NB) (m : ℕ) :
      (isNatProgram k m).run (t,x) = true ↔ k.run (t,x) = m := by
    rw [isNatProgram_run, decide_eq_true_iff]
  simp only [coLocalTokenP, ecW, ifProgram_run, orBP_run, Bool.or_eq_true, htag, coLWProgram_run,
    natProgram_run, Program.comp_run, projectFirst_run, entProgram_run]

variable {n : ℕ} {S : CouponSignature n} (eP : Program I (CExpr S) eI compressBits)

/-- Sum the token weights of a compressed local expression, using the given port lengths. -/
def coLocalP : Program I ℕ eI NB :=
  let toks := castP (listBitEncoding ctokenBits) eP (fun x => (eP.run x).tokens) (fun _ => rfl)
  naturalListSum.comp (mapWithProgram toks (coLocalTokenP lensP))

@[simp] theorem coLocalP_run (x : I) :
    (coLocalP lensP eP).run x = ecAr (coLW (lensP.run x)) (eP.run x) := by
  simp only [coLocalP, Program.comp_run, naturalListSum_run, mapWithProgram_run,
    coLocalTokenP_run, ecAr, ecArT]
  rfl

end SymPlGH.Paper.Section14Composite
