module

public import SymPlGH.Problem.EdgeScaledFiniteQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.LocalProgramBridge

/-!
# Costed cancellation of a computable input scalar

The scalar may depend on the whole public graph. Its exact field value
is supplied by a standard-TM2 program; division additionally requires
nonvanishing on every promised input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev InputScaledFiniteQuery.FieldBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding
open InputScaledFiniteQuery

def fieldMultiplyProgram (F : ExactFieldPresentation) :
    Program (F.K × F.K) F.K
      (SymPlGH.prodBitEncoding (FieldBits F) (FieldBits F))
      (FieldBits F) := by
  let E := FieldBits F
  let L := BitEncoding.ofLocal (SymPlGH.prodBitEncoding E E)
  let V := numberFieldEncoding F.planarHomBasis
  have hfirst : FP L V (Prod.fst : F.K × F.K → F.K) :=
    (FP.ofLocalProgram (projectFirst E E)).transportOutput
      (by intro _; rfl)
  have hsecond : FP L V (Prod.snd : F.K × F.K → F.K) :=
    (FP.ofLocalProgram (projectSecond E E)).transportOutput
      (by intro _; rfl)
  exact Program.ofPolytime _ _ _
    ((hfirst.pair hsecond).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication
        F.planarHomBasis))

@[simp] theorem fieldMultiplyProgram_run
    (F : ExactFieldPresentation) (pair : F.K × F.K) :
    (fieldMultiplyProgram F).run pair = pair.1 * pair.2 := rfl

def fieldDivideProgram (F : ExactFieldPresentation) :
    Program (F.K × F.K) F.K
      (SymPlGH.prodBitEncoding (FieldBits F) (FieldBits F))
      (FieldBits F) := by
  let E := FieldBits F
  let L := BitEncoding.ofLocal (SymPlGH.prodBitEncoding E E)
  let V := numberFieldEncoding F.planarHomBasis
  have hfirst : FP L V (Prod.fst : F.K × F.K → F.K) :=
    (FP.ofLocalProgram (projectFirst E E)).transportOutput
      (by intro _; rfl)
  have hsecond : FP L V (Prod.snd : F.K × F.K → F.K) :=
    (FP.ofLocalProgram (projectSecond E E)).transportOutput
      (by intro _; rfl)
  exact Program.ofPolytime _ _ _
    ((hfirst.pair hsecond).comp
      (PlanarHom.FixedFieldArithmetic.fp_division
        F.planarHomBasis))

@[simp] theorem fieldDivideProgram_run
    (F : ExactFieldPresentation) (pair : F.K × F.K) :
    (fieldDivideProgram F).run pair = pair.1 / pair.2 := rfl

end SymPlGH.GHStatement
