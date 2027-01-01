module

public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments

/-!
# Raw type under twin phase completion

There is a different diagonal map for each full boundary residue
pattern. A representative of each class gives the inverse read
on that pattern. The local period comparison then uses the
realization of the stronger marked boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH
open scoped Classical BigOperators

/-- A set covered by finitely many linear images of finite ray sets has finitely many rays. -/
theorem finite_projectiveRay_of_linear_cover
    {K X Y I : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [Finite I]
    (source : Set X) (target : Set Y) (maps : I → X →ₗ[K] Y)
    (finite : (projectiveRay K '' source).Finite)
    (cover : ∀ y ∈ target, ∃ i, ∃ x ∈ source, projectiveRay K y = projectiveRay K (maps i x)) :
    (projectiveRay K '' target).Finite := by
  have finiteUnion : (⋃ i, projectiveRay K '' ((maps i) '' source)).Finite :=
    Set.finite_iUnion (fun i => finite_projectiveRay_image K (maps i) source finite)
  apply finiteUnion.subset
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,x,hx,read⟩ := cover y hy
  exact Set.mem_iUnion.mpr ⟨i,maps i x,⟨x,hx,rfl⟩,read.symm⟩

namespace ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r}

end ResidueBoundaryGadget

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d n : ℕ}
    (D : TwinPhaseCompletionData field l r c d) {word : Fin n → Bool}

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
