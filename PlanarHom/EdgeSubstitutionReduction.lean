module

public import PlanarHom.EdgeGadgetNetworkReduction
public import PlanarHom.HeterogeneousGraphReduction
public import PlanarHom.MaterializedFieldListMachines

/-!
# Costed ordinary planar edge-gadget substitution

This module packages the Apache 2.0 PlanarHom edge-substitution
semantics, geometry and fixed-network compiler already copied into
this repository.

Every target edge occurrence is replaced by its fixed two-terminal
template. The compiler preserves isolates and unary occurrences,
sums every private vertex, and preserves ordinary planarity.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EdgeSubstitution

open Classical
open Complexity
open Complexity.MixedCode
open FixedGadgetNetwork
open Complexity.PairProjectionMachines

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension bt ut : ℕ}

/-- Fixed finite planar edge templates give a charged one-query
reduction on the exact mixed-code promise. -/
noncomputable def fixedFamilyReduction
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ts : List Template)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (ht : ∀ t ∈ ts, t.code.Valid bt ut)
    (hb : ∀ t ∈ ts, t.boundary = 2)
    (hp : ∀ t (h : t ∈ ts),
      TwoTerminal.PlanarEdgeGadget
        (t.edgeGadget (hb t h) (ht t h))) :
    PromisePolyTimeTuringReduction
      (MixedCode.evaluationProblem basis
        (interactions ts M U) U (fun _ => 1))
      (MixedCode.evaluationProblem basis M U (fun _ => 1)) := by
  let prepare : MixedCode → Bits × List MixedCode :=
    fun g => ([], [substitute ts g])
  let recover : Bits × List K → K := fun p => p.2.sum
  have hprepare : FP MixedCode.encoding
      (BitEncoding.bits.prod MixedCode.encoding.list) prepare :=
    (fp_const MixedCode.encoding BitEncoding.bits []).pair
      (((fp_substitute ts).pair
        (fp_const MixedCode.encoding MixedCode.encoding.list [])).comp
          (ListMutationMachines.fp_cons MixedCode.encoding))
  have hrecover : FP
      (BitEncoding.bits.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis) recover :=
    (fp_snd BitEncoding.bits
      (numberFieldEncoding basis).list).comp
        (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply MixedCode.planarReductionOfHeterogeneousPipeline basis
    BitEncoding.bits (interactions ts M U) U (fun _ => 1)
    M U (fun _ => 1) prepare recover hprepare hrecover
  · intro g hg query hquery
    obtain rfl := List.mem_singleton.mp hquery
    exact substitute_planarValid ts ht hb hp g hg
  · intro g hg
    simp only [prepare, recover, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U (fun _ => 1) _
      (substitute_valid ts ht hb g hg.1)]
    exact evaluate_substitute ts ht hb g hg.1 M U

end PlanarHom.EdgeSubstitution
