module

public import SymPlGH.Decision.Spaces.Pair.RangeRigid

/-!
# Idempotents split through projections

Section 43: the orthogonal image projection is in the category, by spectral
calculus on the idempotent times its adjoint. The idempotent factors as inclusion times
retraction (Section 43), and words have finite sums and orthogonal
ranges (Theorem 13.32). In a `ℂ`-linear dagger category with faithful positive row states and
finite-dimensional endomorphism spaces in which self-adjoint idempotents split, every idempotent
`e` splits: its orthogonal image projection `q` (`e q = e`, `q e = q`,
`exists_imageProjection`) splits as `i r`, and `e` splits as `i (e r)`
(`isIdempotentComplete_of_projectionRanges`). Self-adjoint idempotents of the projection
completion split by construction, so the projection completion of a positive category with
finite-dimensional endomorphism spaces is idempotent complete
(`daggerKaroubi_isIdempotentComplete`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory Limits Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces.Pair

universe u v

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- **Idempotents split through projections**: with faithful positive rows and
finite-dimensional endomorphism spaces, the splitting of self-adjoint idempotents gives the
splitting of all idempotents. -/
theorem isIdempotentComplete_of_projectionRanges (rows : ∀ X : C, d.RowState X)
    (fin : ∀ X : C, FiniteDimensional ℂ (X ⟶ X)) (ranges : HasProjectionRanges d) :
    IsIdempotentComplete C := by
  refine ⟨fun X e idem => ?_⟩
  have := fin X
  obtain ⟨q, qq, qsa, eq, qe⟩ := exists_imageProjection (rows X) e idem
  obtain ⟨R, i, r, ir, ri⟩ := ranges X q qq qsa
  have iq : i ≫ q = i := by rw [← ri, ← Category.assoc, ir, Category.id_comp]
  refine ⟨R, i, e ≫ r, ?_, ?_⟩
  · rw [← Category.assoc, ← iq, Category.assoc i q e, qe, iq, ir]
  · rw [Category.assoc, ri, eq]

/-- **Central idempotents are projections**: an idempotent endomorphism commuting with every
endomorphism of a positive object is self-adjoint. With `c = e e^*` (central, `c^2 = c`), the
arrow `e - c` has `(e - c)(e - c)^* = 0`, so `e = c` is self-adjoint. -/
theorem adjoint_eq_of_central_idempotent {X : C} (τ : d.RowState X) (e : X ⟶ X) (idem : e ≫ e = e)
    (central : ∀ g : X ⟶ X, e ≫ g = g ≫ e) : d.adjoint e = e := by
  have central' : ∀ g : X ⟶ X, d.adjoint e ≫ g = g ≫ d.adjoint e := fun g => by
    have := congrArg d.adjoint (central (d.adjoint g))
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint] at this
    exact this.symm
  have idem' : d.adjoint e ≫ d.adjoint e = d.adjoint e := by rw [← d.adjoint_comp, idem]
  let c : X ⟶ X := e ≫ d.adjoint e
  have csa : d.adjoint c = c := by
    change d.adjoint (e ≫ d.adjoint e) = e ≫ d.adjoint e
    rw [d.adjoint_comp, d.adjoint_adjoint]
  have ec : e ≫ c = c := by
    change e ≫ e ≫ d.adjoint e = e ≫ d.adjoint e
    rw [← Category.assoc, idem]
  have ce : c ≫ e = c := by
    change (e ≫ d.adjoint e) ≫ e = e ≫ d.adjoint e
    rw [Category.assoc, central' e, ← Category.assoc, idem]
  have cc : c ≫ c = c := by
    rw [← Category.assoc c e, ce]
    change (e ≫ d.adjoint e) ≫ d.adjoint e = e ≫ d.adjoint e
    rw [Category.assoc, idem']
  have zero : (e - c) ≫ d.adjoint (e - c) = 0 := by
    rw [map_sub, csa, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]
    rw [ec, cc, Category.assoc, idem', show e ≫ d.adjoint e = c from rfl]
    abel
  have h : e - c = 0 := τ.faithful X (e - c) (by rw [zero, map_zero])
  rw [sub_eq_zero] at h
  rw [h, csa]

end Splitting

section DaggerKaroubi

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear ℂ T]
  [MonoidalPreadditive T] [MonoidalLinear ℂ T] [RightRigidCategory T]

attribute [local instance] karoubiLinear

/-- **The projection completion is idempotent complete** when the dagger has faithful positive
rows and finite-dimensional endomorphism spaces. -/
theorem daggerKaroubi_isIdempotentComplete (D : MonoidalDagger T)
    (rows : ∀ X : T, D.toComplexDagger.RowState X) (fin : ∀ X : T, FiniteDimensional ℂ (X ⟶ X)) :
    IsIdempotentComplete (DaggerKaroubi D.toComplexDagger) :=
  isIdempotentComplete_of_projectionRanges (d := DaggerKaroubi.dagger D.toComplexDagger)
    (fun P => Decision.Spaces.Fibres.rangeRowState P (rows P.obj.X))
    (fun P => haveI := fin P.obj.X
      FiniteDimensional.of_injective
        (Decision.Spaces.Fibres.underlyingLinear D.toComplexDagger P P)
        (DaggerKaroubi.underlying_injective D.toComplexDagger))
    (daggerKaroubi_hasProjectionRanges D)

end DaggerKaroubi

end SymPlGH.Tensor.Symmetry
