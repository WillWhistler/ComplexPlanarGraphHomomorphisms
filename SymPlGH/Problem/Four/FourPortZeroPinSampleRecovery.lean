module

public import SymPlGH.Problem.Four.FourPortZeroPinRecovery
public import SymPlGH.Problem.RootPrefixFromPowerProgram
public import SymPlGH.Statement.LagrangeSamplePolynomialCorrect
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import PlanarHom.SourceListRecode

/-!
# Recover the two-symbol source value from point samples

The samples are the normalized values of the powered pinning polynomial.
Interpolation and root extraction execute in the original fixed field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Statement SymPlGH.Problem.CSP
open SymPlGH.Bridge.PlanarHomFieldAnswerRecode SymPlGH.Bridge.PlanarHomFieldAnswerReverse
open PlanarHom.Complexity PlanarHom.CoefficientListAlgebra
open PlanarHom.Boolean (Cube)
open Polynomial

variable (P : Presentation 2) {d : ℕ} (basis : Module.Basis (Fin d) ℚ P.K)

abbrev FourPortZeroPinSampleRecovery.Fields := listBitEncoding P.bitEncoding
open FourPortZeroPinSampleRecovery
abbrev FourPortZeroPinSampleRecovery.Samples := prodBitEncoding (Fields P) (Fields P)
abbrev Control_fourPortZeroPinSampleRecovery := prodBitEncoding unaryNatBitEncoding (listBitEncoding unitBitEncoding)
abbrev FourPortZeroPinSampleRecovery.Initial := prodBitEncoding P.bitEncoding Control_fourPortZeroPinSampleRecovery

/-- Interpolate a materialized point-sample row and apply the fixed-power
coefficient recurrence with the supplied constant and coefficient bound. -/
def zeroPinSampleRecoveryProgram (exponent : ℕ) :
    Program ((P.K × (ℕ × List Unit)) × (List P.K × List P.K)) P.K
      (prodBitEncoding (Initial P) (Samples P)) P.bitEncoding := by
  let E := numberFieldEncoding basis
  let read := presentation_to_source_basis_fp P basis (LinearMap.id : P.K →ₗ[ℚ] P.K)
  let toSource := Program.ofPolytime P.bitEncoding E.toFinEncoding id read
  let listSource := (PlanarHom.SourceListRecode.program E).comp (mapFramedList toSource)
  let samples := projectSecond (Initial P) (Samples P)
  let start := projectFirst (Initial P) (Samples P)
  let power := listSource.comp (P.lagrangeSamplePolynomialProgram.comp samples)
  let rootConstant := toSource.comp ((projectFirst P.bitEncoding Control_fourPortZeroPinSampleRecovery).comp start)
  let localPair := prodBitEncoding E.list.toFinEncoding E.toFinEncoding
  let source := PlanarHom.Complexity.BitEncoding.ofLocal localPair
  have first : FP source E.list Prod.fst :=
    (FP.ofLocalProgram (projectFirst E.list.toFinEncoding E.toFinEncoding)).transportOutput (fun _ => rfl)
  have second : FP source E Prod.snd :=
    (FP.ofLocalProgram (projectSecond E.list.toFinEncoding E.toFinEncoding)).transportOutput (fun _ => rfl)
  let initialPair := Program.ofPolytime localPair (E.list.prod E).toFinEncoding id
    ((first.pair second).congr (fun _ => rfl))
  let controls := (projectSecond P.bitEncoding Control_fourPortZeroPinSampleRecovery).comp start
  let root := (rootPrefixFromPowerProgram basis exponent).comp
    ((initialPair.comp (power.fanout rootConstant)).fanout controls)
  let output := Program.ofPolytime E.toFinEncoding P.bitEncoding id
    (source_to_presentation_bits basis P (LinearMap.id : P.K →ₗ[ℚ] P.K))
  exact output.comp root

/-- Zero-pin sample recovery takes the root prefix from the power of the Lagrange sample polynomial
    through the nodes and values, with constant `c` and the given bits and ticks. -/
@[simp] theorem zeroPinSampleRecoveryProgram_run (exponent : ℕ) (c : P.K) (bits : ℕ) (ticks : List Unit)
    (nodes values : List P.K) :
    (zeroPinSampleRecoveryProgram P basis exponent).run ((c,bits,ticks),(nodes,values)) =
      (rootPrefixFromPowerProgram basis exponent).run
        ((P.lagrangeSamplePolynomialProgram.run (nodes,values),c),(bits,ticks)) := by
  change (rootPrefixFromPowerProgram basis exponent).run
    (((P.lagrangeSamplePolynomialProgram.run (nodes,values)).map id,c),(bits,ticks)) = _
  rw [List.map_id]

end SymPlGH.SheetSelector
