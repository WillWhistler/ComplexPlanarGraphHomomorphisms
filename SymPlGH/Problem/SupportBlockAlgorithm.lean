module

public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.SupportBlockTractability
public import PlanarHom.TractableBlockComposition

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Public planar GH evaluation from numerical support blocks

The source support-block theorem evaluates each connected graph component by
adding the values of the fixed matrix's numerical support blocks, then
multiplies over graph components. This module transports its physical
polynomial-time evaluator to the public plane-multigraph statement. The
block algorithms use the same exact number-field presentation as the public
matrix, and need only work on connected planar inputs.
-/

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open Classical

/-- The same transfer when each support-block evaluator is supplied on all
planar inputs. This is convenient for terminal algorithms whose source
contract does not single out connected graphs. -/
theorem supportBlocks_hasPolynomialTimeAlgorithm
    {q : ℕ} (P : Presentation q)
    (blocks : ∀ c :
      (PlanarHom.RootedRestriction.colorSupport
        P.interaction.table P.interaction.symmetric).ConnectedComponent,
      letI : DecidablePred (fun a : Fin q => a ∈ c.supp) :=
        Classical.decPred _;
      (MixedCode.evaluationProblem
        P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j : c.supp =>
          P.interaction.table i.val j.val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ : c.supp => (1 : P.field.K))).InFP) :
    HasPolynomialTimeAlgorithm P := by
  apply hasPolynomialTimeAlgorithm_of_planarHomMixed_source P
  let M : Matrix (Fin q) (Fin q) P.field.K :=
    P.interaction.table
  let w : Fin q → P.field.K := fun _ => 1
  have source := PlanarHom.RootedRestriction.supportBlocks_inFP
    P.field.planarHomBasis M P.interaction.symmetric w blocks
  exact source

/-- A fixed partition of the colour domain into zero-crossing blocks gives
the same public FP closure. The partition may refine the numerical support
components; empty fibres contribute zero on nonempty connected graphs.
The component and field operations are performed by source-paid machines. -/
theorem fibers_hasPolynomialTimeAlgorithm
    {q : ℕ} (P : Presentation q)
    {B : Type} [Fintype B] (block : Fin q → B)
    (hzero : ∀ i j, block i ≠ block j →
      P.interaction.table i j = 0)
    (algorithms : ∀ b : B,
      letI : DecidablePred (fun i : Fin q => block i = b) :=
        Classical.decPred _;
      (MixedCode.evaluationProblem
        P.field.planarHomBasis
        (fun _ : Fin 1 => fun i j : {i // block i = b} =>
          P.interaction.table i.val j.val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ : {i // block i = b} => (1 : P.field.K))).InFP) :
    HasPolynomialTimeAlgorithm P := by
  apply hasPolynomialTimeAlgorithm_of_planarHomMixed_source P
  let M : Matrix (Fin q) (Fin q) P.field.K :=
    P.interaction.table
  let w : Fin q → P.field.K := fun _ => 1
  have source := PlanarHom.TractableBlockComposition.fibers_inFP
    P.field.planarHomBasis block M P.interaction.symmetric
    hzero w algorithms
  exact source

end SymPlGH.GHStatement
