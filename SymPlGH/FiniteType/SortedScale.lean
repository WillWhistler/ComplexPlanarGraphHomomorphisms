module

public import SymPlGH.FiniteType.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Scaling keeps sorted finite raw type

Section 16: every sorted marked tensor of `μ • B` is `μ^{|E|}` times
the tensor of `B` on the same graph (`typedBoundaryGraphValue_smul`), so a nonzero scalar keeps sorted
finite raw type (`sortedFRT_smul`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped Classical Matrix

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- Scaling the tables scales the graph value by the scalar to the number of edges. -/
theorem typedBoundaryGraphValue_smul {C S I V E : Type} [Fintype C] [Fintype I] [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (D : Matrix C C K) (μ : K) (tag : C → S)
    (sort : I ⊕ V → S) (x : I → C) :
    typedBoundaryGraphValue G (fun _ => μ • D) tag sort x =
      μ ^ Fintype.card E * typedBoundaryGraphValue G (fun _ => D) tag sort x := by
  rw [typedBoundaryGraphValue_eq_taggedSum, typedBoundaryGraphValue_eq_taggedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  ring

/-- Doubling commutes with scaling. -/
theorem doubleTable_smul (B : Matrix L R K) (μ : K) : doubleTable (μ • B) = μ • doubleTable B := by
  simp only [doubleTable, Matrix.transpose_smul, Matrix.fromBlocks_smul, smul_zero]

/-- Every sorted marked tensor of `μ • B` is a power of `μ` times one of `B`. -/
theorem sortedMarkedTensors_smul (B : Matrix L R K) (μ : K) {m : ℕ} (word : Fin m → Fin 2)
    {f : (Fin m → L ⊕ R) → K} (hf : f ∈ sortedMarkedTensors (μ • B) word) :
    ∃ k : ℕ, ∃ g ∈ sortedMarkedTensors B word, f = μ ^ k • g := by
  obtain ⟨V, E, hV, hE, G, draw, sort, rfl⟩ := hf
  refine ⟨Fintype.card E, typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim word sort),
    ⟨V, E, hV, hE, G, draw, sort, rfl⟩, ?_⟩
  funext x
  rw [doubleTable_smul, typedBoundaryGraphValue_smul]
  rfl

/-- **A nonzero scalar keeps sorted finite raw type.** -/
theorem sortedFRT_smul (B : Matrix L R K) {μ : K} (hμ : μ ≠ 0) (finite : SortedFRT B) :
    SortedFRT (μ • B) := by
  intro n m occ surj word
  refine (finite n m occ surj word).subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  obtain ⟨k, g, hg, rfl⟩ := sortedMarkedTensors_smul B μ word hf
  refine ⟨equalityPullback occ g, ⟨g, hg, rfl⟩, ?_⟩
  rw [LinearMap.map_smul, projectiveRay_smul_nonzero K _ (pow_ne_zero _ hμ)]

end SymPlGH.FiniteType
