module

public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeFactor
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Query recovery by one-shore degree factors

The incidence writer produces unary degrees whose total size is
bounded by the input graph. The local exact-field program is run at
every left vertex. Both field products and recovery use the same
fixed number-field encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

abbrev TwoSortedOneShoreDegreeProgram.BasisBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding
open TwoSortedOneShoreDegreeProgram

abbrev TwoSortedOneShoreDegreeProgram.ValueBits (F : ExactFieldPresentation) :=
  valueBitEncoding F.toValueCodecPresentation

def leftLocalScalarProgram (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) :
    Program ℕ F.K SymPlGH.unaryNatBitEncoding (ValueBits F) :=
  (SymPlGH.GHStatement.ghFieldAnswerToPublic F).comp
    ((PlanarHom.SourceUnaryRecode.fp_recode.comp hs).toLocalProgram (BasisBits F) (fun _ => rfl))

/-- Evaluate a costed local factor at every actual left degree. -/
def leftDegreeProductProgram (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) :
    Program PlaneInput F.K publicInputBits (ValueBits F) :=
  let degreesBits := SymPlGH.listBitEncoding SymPlGH.unaryNatBitEncoding
  let degrees := (projectFirst degreesBits degreesBits).comp OneClassIsingGrid.unaryDegreeRowsProgram
  let values := (mapFramedList (leftLocalScalarProgram F s hs)).comp degrees
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp values

set_option backward.isDefEq.respectTransparency false in
/-- The program computes the left degree product. -/
@[simp] theorem leftDegreeProductProgram_run (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) (graph : PlaneInput) :
    (leftDegreeProductProgram F s hs).run graph = leftDegreeProduct s graph := by
  simp only [leftDegreeProductProgram, Program.comp_run, projectFirst_run,
    OneClassIsingGrid.unaryDegreeRowsProgram_run, mapFramedList_run, List.map_ofFn,
    bitizedFieldListProductProgram_run, List.prod_ofFn, leftDegreeProduct]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- One unchanged typed graph query. The validated division program
returns zero at a zero denominator, as does the value identity. -/
def leftDegreeFactorFiniteQuery (F : ExactFieldPresentation)
    (s t : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s)
    (ht : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) t)
    (source target : PlaneInput → F.K)
    (hvalue : ∀ graph, source graph = if leftDegreeProduct t graph = 0 then 0
      else leftDegreeProduct s graph / leftDegreeProduct t graph * target graph) :
    StructuredFiniteQuery publicInputBits publicInputBits (ValueBits F) (ValueBits F)
      source target := by
  let I := publicInputBits
  let V := ValueBits F
  let scalarS := leftDegreeProductProgram F s hs
  let scalarT := leftDegreeProductProgram F t ht
  let factors := (scalarS.fanout scalarT).comp (projectFirst I V)
  let ratio := (bitizedFieldDivisionProgram F.toValueCodecPresentation).comp factors
  let recover := (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    (ratio.fanout (projectSecond I V))
  let reduction : ProgramRecovery I I V V source target := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro graph
      simp only [recover, ratio, factors, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, Program.identity_run,
        bitizedFieldMultiplicationProgram_run,
        scalarS, scalarT, leftDegreeProductProgram_run]
      change leftDegreeProduct s graph / leftDegreeProduct t graph * target graph = source graph
      rw [hvalue graph]
      by_cases zero : leftDegreeProduct t graph = 0
      · rw [ite_eq_left zero, zero, div_zero, zero_mul]
      · rw [ite_eq_right zero]
  }
  exact reduction.toStructuredFiniteQuery 0

end SymPlGH.TwoSorted
