module

public import SymPlGH.Decision.Spaces.Pair.EnvelopeRealization
public import SymPlGH.Decision.Spaces.Pair.EnvelopeEmbedding
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal

/-!
# The realization of the envelope on one-summand objects (Section 44)

See Theorem 44.4 (the realized passages of the detectors on
the carrier words).

* `Envelope.embedding_dagger_tensor`: **the one-summand embedding into the matrix envelope is a dagger tensor functor**;
* `envelopeEmbeddingIso_natural`, `envelopeEmbeddingIso_μ`, `envelopeEmbeddingIso_ε`: the unitaries from the
  realization of the envelope on one-summand objects to the realization are natural and carry the tensorator and the
  unit comparison of the envelope, through those of the embedding, to the tensorator and the unit comparison of the
  realization;
* `envelope_conj_embedding`: **a map `μ (E π) μ⁻¹` between two products of one-summand objects is realized, up to
  these unitaries, as the realization `μ G(π) μ⁻¹` of `π`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The one-summand embedding into the matrix envelope is a dagger tensor functor.** -/
theorem embedding_dagger_tensor : DaggerTensorFunctor d (monoidalDagger d) (Mat_.embedding C) where
  map_adjoint f := (embedding_dagger d).map_adjoint f
  μ_unitary X Y := by
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv]
    exact (embedding_dagger d).adjoint_μ X Y
  ε_unitary := by
    rw [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
    exact (embedding_dagger d).adjoint_ε

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimFunctor

variable (G : BimFunctor d F)

local notation "E" => Mat_.embedding C

/-- **The unitaries of the one-summand objects are natural.** -/
theorem envelopeEmbeddingIso_natural {X Y : C} (f : X ⟶ Y) :
    G.envelope.map ((E).map f) ≫ (G.envelopeEmbeddingIso Y).hom = (G.envelopeEmbeddingIso X).hom ≫ G.map f := by
  rw [← G.envelope_embedding_map f, Iso.hom_inv_id_assoc]

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbIdx (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- **The unitaries of the one-summand objects carry the tensorator of the envelope**, through the tensorator of the
embedding, to the tensorator of the realization. -/
theorem envelopeEmbeddingIso_μ (X Y : C) :
    (G.envelope.μ ((E).obj X) ((E).obj Y)).hom ≫ G.envelope.map (Functor.Monoidal.μIso (E) X Y).hom ≫
        (G.envelopeEmbeddingIso (X ⊗ Y)).hom =
      ((G.envelopeEmbeddingIso X).hom ⊗ₘ (G.envelopeEmbeddingIso Y).hom) ≫ (G.μ X Y).hom := by
  apply tensor_sumOf_ext (G.summ ((E).obj X)) (G.summ ((E).obj Y))
  intro i j
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : j = default := Subsingleton.elim _ _
  have hψX : inclOf (G.summ ((E).obj X)) default ≫ (G.envelopeEmbeddingIso X).hom = 𝟙 _ := inclOf_iso _ _
  have hψY : inclOf (G.summ ((E).obj Y)) default ≫ (G.envelopeEmbeddingIso Y).hom = 𝟙 _ := inclOf_iso _ _
  have hb : G.map (((Functor.Monoidal.μIso (E) X Y).hom : Mat_.Hom _ _) (default, default) default) = 𝟙 _ :=
    (congrArg (fun f => G.map f) (embeddingTensorIso_hom_apply X Y _ _)).trans (G.map_id _)
  have hblk : inclOf (G.summ ((E).obj X ⊗ (E).obj Y)) (default, default) ≫
      G.envelope.map (Functor.Monoidal.μIso (E) X Y).hom ≫ (G.envelopeEmbeddingIso (X ⊗ Y)).hom = 𝟙 _ :=
    (G.envelope_block _ _ _).trans hb
  have hμ : (inclOf (G.summ ((E).obj X)) default ⊗ₘ inclOf (G.summ ((E).obj Y)) default) ≫
      (G.envelope.μ ((E).obj X) ((E).obj Y)).hom =
        (G.μ X Y).hom ≫ inclOf (G.summ ((E).obj X ⊗ (E).obj Y)) (default, default) :=
    G.tensor_incl_envμ_hom _ _ _ _
  have hL : (inclOf (G.summ ((E).obj X)) default ⊗ₘ inclOf (G.summ ((E).obj Y)) default) ≫
      (G.envelope.μ ((E).obj X) ((E).obj Y)).hom ≫ G.envelope.map (Functor.Monoidal.μIso (E) X Y).hom ≫
        (G.envelopeEmbeddingIso (X ⊗ Y)).hom = (G.μ X Y).hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hμ).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) hblk).trans (Category.comp_id _)
  have hR : (inclOf (G.summ ((E).obj X)) default ⊗ₘ inclOf (G.summ ((E).obj Y)) default) ≫
      ((G.envelopeEmbeddingIso X).hom ⊗ₘ (G.envelopeEmbeddingIso Y).hom) ≫ (G.μ X Y).hom = (G.μ X Y).hom := by
    refine (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    refine (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) hψX hψY)).trans ?_
    exact (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)
  exact hL.trans hR.symm

/-- The inverse form of `envelopeEmbeddingIso_μ`. -/
theorem envelopeEmbeddingIso_μ_inv (X Y : C) :
    G.envelope.map (Functor.Monoidal.μIso (E) X Y).inv ≫ (G.envelope.μ ((E).obj X) ((E).obj Y)).inv =
      (G.envelopeEmbeddingIso (X ⊗ Y)).hom ≫ (G.μ X Y).inv ≫
        ((G.envelopeEmbeddingIso X).inv ⊗ₘ (G.envelopeEmbeddingIso Y).inv) := by
  let i₁ : G.envelope.obj ((E).obj X ⊗ (E).obj Y) ≅ G.envelope.obj ((E).obj (X ⊗ Y)) :=
    ⟨G.envelope.map (Functor.Monoidal.μIso (E) X Y).hom, G.envelope.map (Functor.Monoidal.μIso (E) X Y).inv,
      by rw [← G.envelope.map_comp, Iso.hom_inv_id, G.envelope.map_id],
      by rw [← G.envelope.map_comp, Iso.inv_hom_id, G.envelope.map_id]⟩
  have e : G.envelope.μ ((E).obj X) ((E).obj Y) ≪≫ i₁ ≪≫ G.envelopeEmbeddingIso (X ⊗ Y) =
      tensorIso (G.envelopeEmbeddingIso X) (G.envelopeEmbeddingIso Y) ≪≫ G.μ X Y :=
    Iso.ext (G.envelopeEmbeddingIso_μ X Y)
  have hinv := congrArg Iso.inv e
  simp only [Iso.trans_inv, tensorIso_inv, Category.assoc] at hinv
  rw [← Iso.inv_comp_eq]
  exact hinv

/-- **The unitaries of the one-summand objects carry the unit comparison of the envelope**, through that of the
embedding, to the unit comparison of the realization. -/
theorem envelopeEmbeddingIso_ε :
    G.envelope.ε.hom ≫ G.envelope.map (Functor.Monoidal.εIso (E)).hom ≫ (G.envelopeEmbeddingIso (𝟙_ C)).hom =
      G.ε.hom := by
  have hb : G.map (((Functor.Monoidal.εIso (E)).hom : Mat_.Hom _ _) PUnit.unit default) = 𝟙 _ :=
    (congrArg (fun f => G.map f) (Mat_.id_apply_self (𝟙_ (Mat_ C)) PUnit.unit)).trans (G.map_id _)
  have hblk : inclOf (G.summ (𝟙_ (Mat_ C))) PUnit.unit ≫ G.envelope.map (Functor.Monoidal.εIso (E)).hom ≫
      (G.envelopeEmbeddingIso (𝟙_ C)).hom = 𝟙 _ := (G.envelope_block _ _ _).trans hb
  calc G.envelope.ε.hom ≫ G.envelope.map (Functor.Monoidal.εIso (E)).hom ≫ (G.envelopeEmbeddingIso (𝟙_ C)).hom
      = (G.ε.hom ≫ inclOf (G.summ (𝟙_ (Mat_ C))) PUnit.unit) ≫ G.envelope.map (Functor.Monoidal.εIso (E)).hom ≫
          (G.envelopeEmbeddingIso (𝟙_ C)).hom := rfl
    _ = G.ε.hom ≫ (inclOf (G.summ (𝟙_ (Mat_ C))) PUnit.unit ≫ G.envelope.map (Functor.Monoidal.εIso (E)).hom ≫
          (G.envelopeEmbeddingIso (𝟙_ C)).hom) := Category.assoc _ _ _
    _ = G.ε.hom := (congrArg (_ ≫ ·) hblk).trans (Category.comp_id _)

/-- **A map `μ (E π) μ⁻¹` between two products of one-summand objects is realized, up to the unitaries of the
one-summand objects, as the realization `μ G(π) μ⁻¹` of `π`**, the unitary of the passed object conjugating the
second leg. -/
theorem envelope_conj_embedding {w v : C} (π : w ⊗ v ⟶ v ⊗ w) :
    (G.envelope.obj ((E).obj w) ◁ (G.envelopeEmbeddingIso v).inv) ≫
        ((G.envelope.μ ((E).obj w) ((E).obj v)).hom ≫
          G.envelope.map ((Functor.Monoidal.μIso (E) w v).hom ≫ (E).map π ≫ (Functor.Monoidal.μIso (E) v w).inv) ≫
          (G.envelope.μ ((E).obj v) ((E).obj w)).inv) ≫
        ((G.envelopeEmbeddingIso v).hom ▷ G.envelope.obj ((E).obj w)) =
      ((G.envelopeEmbeddingIso w).hom ▷ G.obj v) ≫ ((G.μ w v).hom ≫ G.map π ≫ (G.μ v w).inv) ≫
        (G.obj v ◁ (G.envelopeEmbeddingIso w).inv) := by
  have h1 : (G.envelope.μ ((E).obj w) ((E).obj v)).hom ≫ G.envelope.map (Functor.Monoidal.μIso (E) w v).hom =
      ((G.envelopeEmbeddingIso w).hom ⊗ₘ (G.envelopeEmbeddingIso v).hom) ≫ (G.μ w v).hom ≫
        (G.envelopeEmbeddingIso (w ⊗ v)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    exact G.envelopeEmbeddingIso_μ w v
  have h2 : G.envelope.map ((E).map π) = (G.envelopeEmbeddingIso (w ⊗ v)).hom ≫ G.map π ≫
      (G.envelopeEmbeddingIso (v ⊗ w)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact G.envelopeEmbeddingIso_natural π
  rw [G.envelope.map_comp, G.envelope.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% (G.envelopeEmbeddingIso_μ_inv v w), h2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id,
    MonoidalCategory.tensorHom_comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]

end BimFunctor

end SymPlGH.Decision.Spaces.Pair
