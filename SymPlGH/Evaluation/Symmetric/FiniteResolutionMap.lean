module

public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# Finite resolutions along additive functors

See Lemma 17.16. A finite resolution of an object by a family of labels is carried
by an additive functor to a finite resolution of the image, through identifications of the images of the labels
(`finiteResolution_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory SymPlGH.CompactOpening

/-- **A finite resolution is carried by an additive functor**, through identifications of the images of the labels. -/
theorem finiteResolution_map {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {I : Type*} {L : I → C} {L' : I → D} {X : C} (r : FiniteResolution L X)
    (φ : ∀ i, F.obj (L i) ≅ L' i) : FiniteResolution L' (F.obj X) := by
  obtain ⟨n, j, p, e, total⟩ := r
  refine ⟨n, j, fun i => F.map (p i) ≫ (φ (j i)).hom, fun i => (φ (j i)).inv ≫ F.map (e i), ?_⟩
  calc ∑ i, (F.map (p i) ≫ (φ (j i)).hom) ≫ (φ (j i)).inv ≫ F.map (e i)
      = ∑ i, F.map (p i ≫ e i) := Finset.sum_congr rfl fun i _ => by
        rw [Category.assoc, Iso.hom_inv_id_assoc, F.map_comp]
    _ = 𝟙 _ := by rw [← F.map_sum, total, F.map_id]

end SymPlGH.Evaluation.Symmetric
