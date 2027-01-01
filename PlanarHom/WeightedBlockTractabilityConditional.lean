/-
Adapted from `planar-homomorphisms-lean/PlanarHom/WeightedBlockTractabilityConditional.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.WeightedPositiveBlockSource
public import PlanarHom.BipartiteRankTwoTractabilitySourceConditional

/-! original-field sufficiency for the exact weighted block predicate.
The only external premise is primitive positive Ising FP. Actual color, tensor,
field-descent, rank-one, bipartite, and input-component machines are composed. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Classical
namespace PlanarHom.WeightedBlockTractability
open Complexity Complexity.MixedCode Structures BooleanTensorEasyAssembly
variable {C : Type} [Fintype C] {dimension : ℕ}

theorem allowedWeightedBlock_inFP_of_ising (hIsing : PositiveIsingFoundation)
    (K₀ : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K₀]
    (basis : Module.Basis (Fin dimension) ℚ K₀) (M : Matrix C C K₀) (w : C → K₀)
    (h : AllowedWeightedBlock (fun i j=>(M i j:ℝ)) (fun i=>(w i:ℝ))) :
    (evaluationProblem basis (fun _:Fin 1=>M) (fun u:Fin 0=>u.elim0) w).InFP := by
  cases h with
  | zero e hz hw =>
    have hm : M=0 := by
      funext i j
      exact Subtype.ext (hz i j)
    let f : C ≃ Fin 1 := e.trans (Equiv.ofUnique Unit (Fin 1))
    have hf := color_inFP basis f (fun _ _ : Fin 1=>(0:K₀)*(0:K₀)) (fun i=>w (f.symm i))
      (RankOneEvaluationMachine.evaluation_inFP basis (fun _:Fin 1=>(0:K₀)) (fun i=>w (f.symm i)))
    have hz : (fun _ : Fin 1 => fun _ _ : C => (0 : K₀)) =
        (fun _ : Fin 1 => (0 : Matrix C C K₀)) := by
      funext _ i j
      rfl
    simp only [zero_mul] at hf
    rw [hz] at hf
    simpa only [hm,zero_mul,f.symm_apply_apply,Matrix.zero_apply] using hf
  | positive k d hk a mass ρ ha hmass hρ e hm hw =>
    apply source_positive_block_inFP_of_ising hIsing K₀ basis M w ⟨0,hk⟩ e a mass ha ρ
      (fun r=>(hρ r).1) _ hw
    ext i j
    change (M (e.symm i) (e.symm j) : ℝ) = _
    simpa only [e.apply_symm_apply] using hm (e.symm i) (e.symm j)
  | bipartite k l d hk hl a massX b massY ρ ha hb hmx hmy hρ e hm hw =>
    apply BipartiteRankTwoTractability.source_weighted_ising_tensor_inFP_of_ising
      hIsing K₀ basis M w ⟨0,hk⟩ ⟨0,hl⟩ e a ha b hb ρ (fun r=>(hρ r).1) massX massY _ hw
    ext i j
    have h := hm (e.symm i) (e.symm j)
    simp only [Matrix.reindex,Matrix.submatrix_apply,e.apply_symm_apply] at h ⊢
    exact h

theorem weightedClass_inFP_of_ising (hIsing : PositiveIsingFoundation)
    (K₀ : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K₀]
    (basis : Module.Basis (Fin dimension) ℚ K₀) (M : Matrix C C K₀) (w : C → K₀)
    (h : WeightedClass (fun i j=>(M i j:ℝ)) (fun i=>(w i:ℝ))) :
    (evaluationProblem basis (fun _:Fin 1=>M) (fun u:Fin 0=>u.elim0) w).InFP := by
  have hs : ∀i j,(M i j:ℝ)=(M j i:ℝ) :=
    Structures.NonnegativeClass.symmetric (Structures.WeightedClass.unweighted h)
  obtain ⟨t,block,honto,hzero,hforms⟩ := h
  letI : DecidableEq (Fin t) := Classical.decEq _
  have hsK : ∀i j,M i j=M j i := fun i j=>Subtype.ext (hs i j)
  have hzK : ∀i j,block i≠block j→M i j=0 := fun i j hij=>Subtype.ext (hzero i j hij)
  apply TractableBlockComposition.fibers_inFP basis block M hsK hzK w
  intro r
  exact allowedWeightedBlock_inFP_of_ising hIsing K₀ basis
    (fun i j : {i // block i=r}=>M i.val j.val) (fun i=>w i.val) (hforms r)

end PlanarHom.WeightedBlockTractability
