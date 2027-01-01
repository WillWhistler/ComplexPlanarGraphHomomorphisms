module

public import SymPlGH.Core.CStarIdempotentProjection
public import SymPlGH.Literature.CompactOpeningCompletedCorners
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Projection representatives of finite structural cuts

For finite-dimensional Hom spaces the C⋆ completion adds no
morphisms. The range projection of any idempotent in a completed
endomorphism algebra can therefore be read on the original object.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory CategoryTheory.Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d)

/-- A finite algebraic Hom is complete in its given C⋆ norm. -/
theorem toCompleted_map_surjective_of_finite (X Y : C) (finite : FiniteDimensional ℂ (X ⟶ Y)) :
    Function.Surjective (fun f : X ⟶ Y => N.toCompleted.map f) := by
  let : FiniteDimensional ℂ (N.AlgebraicHom X Y) := finite
  let : CompleteSpace (N.AlgebraicHom X Y) := FiniteDimensional.completeSpace ℂ (N.AlgebraicHom X Y)
  exact N.toCompleted_map_surjective_of_complete X Y

include N in
/-- Every algebraic idempotent on a finite row is isomorphic to a
self-adjoint idempotent on the same object. -/
theorem karoubi_exists_sameProjection (Q : Karoubi C) (finite : FiniteDimensional ℂ (Q.X ⟶ Q.X)) :
    ∃ P : Karoubi C, P.X = Q.X ∧ d.adjoint P.p = P.p ∧ Nonempty (Q ≅ P) := by
  let X := Q.X
  let : CStarAlgebra (N.CompletedEnd X) := N.completedEndCStarAlgebra X
  let a : N.CompletedEnd X := End.of (N.toCompleted.map Q.p)
  have aide : a * a = a := by
    apply End.ext
    change N.toCompleted.map Q.p ≫ N.toCompleted.map Q.p = N.toCompleted.map Q.p
    rw [← N.toCompleted.map_comp, Q.idem]
  obtain ⟨p, pProj, pa, ap⟩ := exists_starProjection_of_idempotent aide
  obtain ⟨q, read⟩ := N.toCompleted_map_surjective_of_finite X X finite p.asHom
  change N.toCompleted.map q = p.asHom at read
  have qIdem : q ≫ q = q := by
    apply N.toCompleted.map_injective
    rw [N.toCompleted.map_comp, read]
    exact congrArg End.asHom pProj.isIdempotentElem.eq
  have qSelf : d.adjoint q = q := by
    apply N.toCompleted.map_injective
    change N.embed (d.adjoint q) = N.toCompleted.map q
    rw [← N.completedAdjoint_embed]
    change N.dagger.adjoint (N.toCompleted.map q) = N.toCompleted.map q
    rw [read]
    exact congrArg End.asHom pProj.isSelfAdjoint.star_eq
  have pq : Q.p ≫ q = Q.p := by
    apply N.toCompleted.map_injective
    rw [N.toCompleted.map_comp, read]
    exact congrArg End.asHom ap
  have qp : q ≫ Q.p = q := by
    apply N.toCompleted.map_injective
    rw [N.toCompleted.map_comp, read]
    exact congrArg End.asHom pa
  let P : Karoubi C := ⟨X, q, qIdem⟩
  refine ⟨P, rfl, qSelf, ⟨{
    hom := ⟨Q.p, ?_⟩
    inv := ⟨q, ?_⟩
    hom_inv_id := Karoubi.hom_ext _ _ pq
    inv_hom_id := Karoubi.hom_ext _ _ qp }⟩⟩
  · change Q.p ≫ Q.p ≫ q = Q.p
    rw [pq, Q.idem]
  · change q ≫ q ≫ Q.p = q
    rw [qp, qIdem]

end SymPlGH.ComplexDagger.CStarNorm
