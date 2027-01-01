/-
Adapted from `planar-homomorphisms-lean/PlanarHom/MixedEvaluationPromises.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.RawPartitionOutputBounds
public import PlanarHom.MixedEvaluationProblem
public import PlanarHom.PrescribedDomainTyping

/-! The ordinary raw-code planar mixed-evaluation promise, and its exact
prescribed-domain restriction. All successful alternate encodings are admitted. -/

@[expose] public section

namespace PlanarHom.Complexity.MixedCode
noncomputable section
open Classical
variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension binaryTypes unaryTypes : ℕ}

theorem evaluationProblem_output_bound (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K) :
    ∃p : Polynomial ℕ,∀bits,(evaluationProblem basis M U w).valid bits→
      ((evaluationProblem basis M U w).value bits).length≤p.eval bits.length:=by
  obtain ⟨p,hp⟩:=PlanarHom.PartitionOutputBounds.exists_polynomial_raw_mixed_evaluation_length_bound basis M U w
  refine ⟨p,?_⟩
  intro bits h
  obtain ⟨g,hd,hg⟩:=h
  change (evaluationValue basis M U w bits).length≤_
  rw [evaluationValue_decode basis M U w bits g hd hg.1]
  exact hp bits g hg.1 hd

/-- Same raw values, restricted to exactly the allowed prescribed-domain input
representation. Reserved indicators encode metadata, not newly available labels. -/
def domainEvaluationProblem {domainTypes : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K)
    (D : Fin domainTypes→Set C)
    (B : Fin binaryTypes→Fin domainTypes→Fin domainTypes→Prop)
    (T : Fin unaryTypes→Fin domainTypes→Prop) : PromiseProblem:=
  ⟨PlanarHom.PrescribedDomains.EncodedInput B T,
    evaluationValue basis M (PlanarHom.PrescribedDomains.extendedUnaries U D) w⟩

theorem domainEvaluationProblem_output_bound {domainTypes : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin binaryTypes→Matrix C C K) (U : Fin unaryTypes→C→K) (w : C→K)
    (D : Fin domainTypes→Set C)
    (B : Fin binaryTypes→Fin domainTypes→Fin domainTypes→Prop)
    (T : Fin unaryTypes→Fin domainTypes→Prop) :
    ∃p : Polynomial ℕ,∀bits,(domainEvaluationProblem basis M U w D B T).valid bits→
      ((domainEvaluationProblem basis M U w D B T).value bits).length≤p.eval bits.length:=by
  obtain ⟨p,hp⟩:=evaluationProblem_output_bound basis M (PlanarHom.PrescribedDomains.extendedUnaries U D) w
  exact ⟨p,fun bits h=>hp bits h.planarInput⟩

end
end PlanarHom.Complexity.MixedCode
