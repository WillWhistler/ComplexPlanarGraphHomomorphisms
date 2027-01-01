module

public import SymPlGH.Problem.EdgeScale
public import SymPlGH.Problem.SelectorPresentation
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# One-query reductions for an edge-scaled GH value

The query is the same official plane graph. Recovery reads the source
graph's edge count and multiplies or divides the exact oracle answer by
the fixed field scalar to that count. Both recovery directions are
standard polynomial-time bit programs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

private theorem fp_pairEdgePower {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : PlaneGraphInput × P.field.K =>
        scalar ^ pair.1.val.edges.length) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let L := BitEncoding.ofLocal (SymPlGH.prodBitEncoding
    publicInputBits.toFinEncoding F.toFinEncoding)
  have hsource : FP L publicInputBits
      (Prod.fst : PlaneGraphInput × P.field.K → PlaneGraphInput) :=
    (FP.ofLocalProgram
      (projectFirst publicInputBits.toFinEncoding F.toFinEncoding)).transportOutput
        (fun _ => rfl)
  exact (hsource.comp fp_publicEdgeCount).comp
    (PlanarHom.FixedPowerMachines.fp_power
      P.field.planarHomBasis scalar)

private theorem fp_pairAnswer {q : ℕ} (P : Presentation q) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (Prod.snd : PlaneGraphInput × P.field.K → P.field.K) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  exact (FP.ofLocalProgram
    (projectSecond publicInputBits.toFinEncoding F.toFinEncoding)).transportOutput
      (fun _ => rfl)

theorem fp_pairEdgeMultiply {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : PlaneGraphInput × P.field.K =>
        scalar ^ pair.1.val.edges.length * pair.2) :=
  ((fp_pairEdgePower P scalar).pair (fp_pairAnswer P)).comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication
      P.field.planarHomBasis)
theorem fp_pairEdgeDivide {q : ℕ} (P : Presentation q)
    (scalar : P.field.K) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : PlaneGraphInput × P.field.K =>
        pair.2 / scalar ^ pair.1.val.edges.length) :=
  ((fp_pairAnswer P).pair (fp_pairEdgePower P scalar)).comp
    (PlanarHom.FixedFieldArithmetic.fp_division
      P.field.planarHomBasis)


/-- One fixed-field query reduces the scaled value to the original
value, with multiplication in the recovery program. -/
def edgeScaledToOriginalProgramRecovery {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (f g : PlaneGraphInput → P.field.K)
    (hvalue : ∀ input,
      f input = scalar ^ input.val.edges.length * g input) :
    ProgramRecovery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding f g := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let query := Program.ofPolytime publicInputBits.toFinEncoding
    publicInputBits.toFinEncoding
    (id : PlaneGraphInput → PlaneGraphInput)
    (fp_id publicInputBits)
  let recover := Program.ofPolytime
    (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding F.toFinEncoding)
    F.toFinEncoding
    (fun pair : PlaneGraphInput × P.field.K =>
      scalar ^ pair.1.val.edges.length * pair.2)
    (fp_pairEdgeMultiply P scalar)
  exact {
    transformProgram := query
    recoverProgram := recover
    correct := fun input => (hvalue input).symm
  }

/-- If the scalar is nonzero, one fixed-field query also reduces the
original value to the scaled value by division. -/
def originalToEdgeScaledProgramRecovery {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (hscalar : scalar ≠ 0)
    (f g : PlaneGraphInput → P.field.K)
    (hvalue : ∀ input,
      f input = scalar ^ input.val.edges.length * g input) :
    ProgramRecovery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding g f := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let query := Program.ofPolytime publicInputBits.toFinEncoding
    publicInputBits.toFinEncoding
    (id : PlaneGraphInput → PlaneGraphInput)
    (fp_id publicInputBits)
  let recover := Program.ofPolytime
    (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding F.toFinEncoding)
    F.toFinEncoding
    (fun pair : PlaneGraphInput × P.field.K =>
      pair.2 / scalar ^ pair.1.val.edges.length)
    (fp_pairEdgeDivide P scalar)
  refine {
    transformProgram := query
    recoverProgram := recover
    correct := ?_
  }
  intro input
  change f input / scalar ^ input.val.edges.length = g input
  rw [hvalue input]
  exact mul_div_cancel_left₀ (g input)
    (pow_ne_zero _ hscalar)

/-- The two physical single-query reductions in the structured
finite-query currency used by adaptive oracle composition. -/
def edgeScaledToOriginalStructuredFiniteQuery {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (f g : PlaneGraphInput → P.field.K)
    (hvalue : ∀ input,
      f input = scalar ^ input.val.edges.length * g input) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding f g :=
  (edgeScaledToOriginalProgramRecovery P scalar f g hvalue).toStructuredFiniteQuery 0

/-- The one-query reduction from the original value to the edge-scaled value. -/
def originalToEdgeScaledStructuredFiniteQuery {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (hscalar : scalar ≠ 0)
    (f g : PlaneGraphInput → P.field.K)
    (hvalue : ∀ input,
      f input = scalar ^ input.val.edges.length * g input) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding g f :=
  (originalToEdgeScaledProgramRecovery P scalar hscalar f g hvalue).toStructuredFiniteQuery 0

end SymPlGH.GHStatement
