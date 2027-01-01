module

public import SymPlGH.Evaluation.Symmetric.LabelFibre

/-!
# The unit constraints of the regular fibre

Lemma 17.16: the unit fibre `Hom(a, 𝟙 ⊗ b)` is `k` at `a = b`,
spanned by the unit vector `λ⁻¹`, and zero otherwise; joining with the unit vector on either side
and removing the unit is the identity (`join_unitL`, `join_unitR`). In coordinates the unit point
is the orthonormal basis `{λ⁻¹}` of the unit fibre (`unitBasis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- The unit fibre vanishes between distinct labels. -/
theorem unit_fibre_off {a b : Lab} (ne : a ≠ b) (f : P.obj a ⟶ 𝟙_ Q ⊗ P.obj b) : f = 0 := by
  have h : f = (f ≫ (λ_ (P.obj b)).hom) ≫ (λ_ (P.obj b)).inv := by simp
  rw [h, P.off ne (f ≫ (λ_ (P.obj b)).hom), Limits.zero_comp]

/-- The unit fibre at a label is spanned by the unit vector. -/
theorem unit_fibre_diag {a : Lab} (f : P.obj a ⟶ 𝟙_ Q ⊗ P.obj a) :
    f = P.coeff a (f ≫ (λ_ (P.obj a)).hom) • (λ_ (P.obj a)).inv := by
  conv_lhs => rw [show f = (f ≫ (λ_ (P.obj a)).hom) ≫ (λ_ (P.obj a)).inv by simp]
  rw [P.coeff_spec a (f ≫ (λ_ (P.obj a)).hom), Linear.smul_comp, Category.id_comp]
  rw [← P.coeff_spec a (f ≫ (λ_ (P.obj a)).hom)]

/-- The unit vector of the unit fibre at a label. -/
def unitVec (a : Lab) : P.Vec a (𝟙_ Q ⊗ P.obj a) := (P.rowState a).vector _ (λ_ (P.obj a)).inv

/-- The unit vector has norm one. -/
theorem inner_unitVec (a : Lab) : inner ℂ (P.unitVec a) (P.unitVec a) = 1 := by
  rw [unitVec, ComplexDagger.RowState.inner_vector]
  change P.coeff a _ = 1
  have h : (λ_ (P.obj a)).inv ≫ d.adjoint (λ_ (P.obj a)).inv = 𝟙 _ := by
    have hadj : d.adjoint (λ_ (P.obj a)).inv = (λ_ (P.obj a)).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    rw [hadj, Iso.inv_hom_id]
  rw [h]
  exact P.coeff_eq a (one_smul ℂ _).symm

/-- The unit vector at a label spans its Hom space from the unit. -/
theorem unitVec_span (a : Lab) : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => P.unitVec a) := by
  intro x _
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective x
  rw [P.unit_fibre_diag f, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- The unit vector at a label is a unit vector. -/
theorem unitVec_orthonormal (a : Lab) : Orthonormal ℂ fun _ : Fin 1 => P.unitVec a := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j, ite_eq_left rfl]
  exact P.inner_unitVec a

/-- **The unit point**: the orthonormal basis `{λ⁻¹}` of the unit fibre at a label. -/
def unitBasis (a : Lab) : OrthonormalBasis (Fin 1) ℂ (P.Vec a (𝟙_ Q ⊗ P.obj a)) :=
  OrthonormalBasis.mk (P.unitVec_orthonormal a) (P.unitVec_span a)

/-- **The unit fibre is `k^{J₀}`**: one-dimensional at equal labels, zero otherwise. -/
theorem finrank_unit (a b : Lab) [DecidableEq Lab] :
    Module.finrank ℂ (P.Vec a (𝟙_ Q ⊗ P.obj b)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, ← finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 1)]
    exact (P.unitBasis a).repr.toLinearEquiv.finrank_eq
  · rw [ite_eq_right h]
    have : Subsingleton (P.Vec a (𝟙_ Q ⊗ P.obj b)) := ⟨fun x y => by
      obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective x
      obtain ⟨g, rfl⟩ := ((P.rowState a).vector _).surjective y
      rw [P.unit_fibre_off h f, P.unit_fibre_off h g]⟩
    exact Module.finrank_zero_of_subsingleton

end PointedLabels

end SymPlGH.Evaluation.Symmetric
