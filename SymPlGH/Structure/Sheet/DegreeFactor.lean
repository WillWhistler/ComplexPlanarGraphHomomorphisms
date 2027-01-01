module

public import SymPlGH.Structure.Sheet.Translation
public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeProgram

/-!
# Query recovery by degree factors on both shores

Corollary 4.6 and Theorem 25.5, sorted mode: the translation formula multiplies a
two-sorted value by one local scalar at every left vertex and one at every
right vertex, read at the degrees. One unchanged typed query and an exact
multiplication by the two degree products recover the value. The right
product is the left one of `leftDegreeProductProgram` read on the right
degree list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open PlanarHom.Complexity
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

abbrev BasisBits_degreeFactor (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

abbrev ValueBits_degreeFactor (F : ExactFieldPresentation) :=
  valueBitEncoding F.toValueCodecPresentation

def localScalarProgram (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) :
    Program ℕ F.K SymPlGH.unaryNatBitEncoding (ValueBits_degreeFactor F) :=
  (SymPlGH.GHStatement.ghFieldAnswerToPublic F).comp
    ((PlanarHom.SourceUnaryRecode.fp_recode.comp hs).toLocalProgram (BasisBits_degreeFactor F) (fun _ => rfl))

/-- Evaluate a costed local factor at every right degree and multiply. -/
def rightDegreeProductProgram (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) :
    Program PlaneInput F.K publicInputBits (ValueBits_degreeFactor F) :=
  let degreesBits := SymPlGH.listBitEncoding SymPlGH.unaryNatBitEncoding
  let degrees := (projectSecond degreesBits degreesBits).comp OneClassIsingGrid.unaryDegreeRowsProgram
  let values := (mapFramedList (localScalarProgram F s hs)).comp degrees
  (bitizedFieldListProductProgram F.toValueCodecPresentation).comp values

set_option backward.isDefEq.respectTransparency false in
/-- Running `rightDegreeProductProgram` on `graph` returns `rightDegreeProduct s graph`. -/
@[simp] theorem rightDegreeProductProgram_run (F : ExactFieldPresentation) (s : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s) (graph : PlaneInput) :
    (rightDegreeProductProgram F s hs).run graph = rightDegreeProduct s graph := by
  simp only [rightDegreeProductProgram, Program.comp_run, projectSecond_run,
    OneClassIsingGrid.unaryDegreeRowsProgram_run, mapFramedList_run, List.map_ofFn,
    bitizedFieldListProductProgram_run, List.prod_ofFn, rightDegreeProduct]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- One unchanged typed query; the source is the target times the product of
`s` over the left degrees and of `u` over the right degrees. -/
def twoShoreDegreeFactorFiniteQuery (F : ExactFieldPresentation) (s u : ℕ → F.K)
    (hs : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) s)
    (hu : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) u)
    (source target : PlaneInput → F.K)
    (hvalue : ∀ graph, source graph =
      leftDegreeProduct s graph * rightDegreeProduct u graph * target graph) :
    StructuredFiniteQuery publicInputBits publicInputBits (ValueBits_degreeFactor F) (ValueBits_degreeFactor F)
      source target := by
  let I := publicInputBits
  let V := ValueBits_degreeFactor F
  let scalarS := leftDegreeProductProgram F s hs
  let scalarU := rightDegreeProductProgram F u hu
  let factor := (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    ((scalarS.fanout scalarU).comp (projectFirst I V))
  let recover := (bitizedFieldMultiplicationProgram F.toValueCodecPresentation).comp
    (factor.fanout (projectSecond I V))
  let reduction : ProgramRecovery I I V V source target := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro graph
      simp only [recover, factor, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, Program.identity_run,
        bitizedFieldMultiplicationProgram_run,
        scalarS, scalarU, leftDegreeProductProgram_run, rightDegreeProductProgram_run]
      exact (hvalue graph).symm
  }
  exact reduction.toStructuredFiniteQuery 0

end SymPlGH.Structure
