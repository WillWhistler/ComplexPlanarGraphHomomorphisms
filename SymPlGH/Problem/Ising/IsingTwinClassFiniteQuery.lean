module

public import SymPlGH.Problem.Ising.IsingTwinClassSums
public import SymPlGH.Problem.UniformColourPullback
public import SymPlGH.Problem.Twin.TwinSandwichReduction
public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import PlanarHom.OracleReductionComposition
public import PlanarHom.PromisedSharpPHardness
public import SymPlGH.Problem.Source.SourceTypedGadgetBatch
public import PlanarHom.EdgeSubstitutionReduction
/-!
# Structured finite queries for the Ising twin-class quotient

The common fibre size pays one scalar factor per original vertex.
The resulting lifted edge table is the signature of the ordered
twin-indicator sandwich. Both stages keep the original field basis.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PairProjectionMachines
open SymPlGH.Reduction.Exact

/-- Recover the quotient value from one unchanged mixed plane query
to the uniformly pulled-back colour palette. -/
def uniformColourPullbackStructuredFiniteQuery
    {C D K : Type} [Fintype C] [Fintype D] [Field K] [Algebra ℚ K] {dimension b : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (projection : C → D)
    (m : ℕ) (positive : 0 < m) (fibres : ∀ d, Nat.card {c : C // projection c = d} = m)
    (Y : Fin b → Matrix D D K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation Y (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  have power : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => (m : K) ^ pair.1.vertices) :=
    ((fp_fst encoding field.list).comp fp_vertices).comp (PlanarHom.FixedPowerMachines.fp_power basis (m : K))
  have answer : FP (encoding.prod field.list) field (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  have divide : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => pair.2.sum / (m : K) ^ pair.1.vertices) :=
    (answer.pair power).comp (PlanarHom.FixedFieldArithmetic.fp_division basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field (PlanarValid b 0) (PlanarValid b 0)
    (totalEvaluation Y (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (totalEvaluation (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (fun g => [g]) (fun g answers => answers.sum / (m : K) ^ g.vertices)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding) divide
  · intro g plane query member
    obtain rfl := List.mem_singleton.mp member
    exact plane
  · intro g plane
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ plane.1, totalEvaluation_valid _ _ _ _ plane.1,
      evaluate_uniformColourPullback g plane.1 projection m fibres Y]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.IsingTwin

open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact

variable {C D K : Type} [Fintype C] [Fintype D] [Field K] [Algebra ℚ K] {dimension n : ℕ}

end SymPlGH.IsingTwin
