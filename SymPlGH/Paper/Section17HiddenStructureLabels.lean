module

public import SymPlGH.Paper.OddMomentClosedDiagrams

/-!
# Lemma 17.16 (HS3): the maps of a simple wire and the automorphisms `α_Y`

For the completion `N.Completed` of an opening by a tensor-contractive C⋆ norm `N` with a selected orbit `S`
(`CompletedOrbitSelection`), whose labels `S.labels.obj a` are the simple wires of Lemma 17.16(b) indexed by the
finite group `A` of their isomorphism types, and `𝒞 = End (𝟙)` the algebra of closed diagrams:

* every map of a simple wire `Y` to itself is `ϑ ⊗ 1_Y` (`leftUnitEnd Y ϑ`) for exactly one `ϑ ∈ 𝒞`
  (`hiddenStructure_end_unique`);
* `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y` for an automorphism `α_Y` of `𝒞` that respects the adjoint
  (`hiddenAutomorphism`, a star algebra equivalence; `rightUnitEnd_eq_hiddenAutomorphism`);
* `α_Y` depends on the isomorphism type of `Y` alone (`rightUnitEnd_of_iso`, `hiddenAutomorphism_eq_of_iso`);
* `Y ↦ α_Y` is a homomorphism of the group of Lemma 17.16(b) (`hiddenAutomorphism_one`,
  `hiddenAutomorphism_mul`).

`hiddenStructure_HS3` states the clause (HS3) in full.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

local instance hiddenLabelsMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance hiddenLabelsPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance hiddenLabelsLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
local instance hiddenLabelsAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

/-- Conjugating `1_Y ⊗ ϑ` by an isomorphism. -/
theorem rightUnitEnd_conj_iso {W Y : N.Completed} (i : W ≅ Y) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    rightUnitEnd W θ = i.hom ≫ rightUnitEnd Y θ ≫ i.inv := by
  rw [← Category.assoc, ← rightUnitEnd_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating `ϑ ⊗ 1_Y` by an isomorphism. -/
theorem leftUnitEnd_conj_iso {W Y : N.Completed} (i : W ≅ Y) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    leftUnitEnd W θ = i.hom ≫ leftUnitEnd Y θ ≫ i.inv := by
  rw [← Category.assoc, ← leftUnitEnd_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {A : Type w} [Group A] (S : CompletedOrbitSelection N A)

/-- The star of the algebra of closed diagrams is the adjoint of the dagger of the selection. -/
theorem hiddenStar_asHom (z : End (𝟙_ N.Completed)) : (star z).asHom = S.dagger.adjoint z.asHom := by
  rw [S.dagger_eq]
  rfl

/-- **The automorphism `α_Y`** of the algebra of closed diagrams for the simple wire `Y = S.labels.obj a`: the
inverse of the transport of a closed diagram from the left of `Y` to its right, a star algebra equivalence. -/
def hiddenAutomorphism (a : A) : End (𝟙_ N.Completed) ≃⋆ₐ[ℂ] End (𝟙_ N.Completed) :=
  (unitTransportStar S.dagger (hiddenStar_asHom N S) (S.labels.inverse a)).symm

/-- `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y` for the simple wire `Y = S.labels.obj a`. -/
theorem rightUnitEnd_eq_hiddenAutomorphism (a : A) (θ : End (𝟙_ N.Completed)) :
    rightUnitEnd (S.labels.obj a) θ.asHom = leftUnitEnd (S.labels.obj a) (hiddenAutomorphism N S a θ).asHom := by
  have h := rightUnitEnd_unitTransport (S.labels.inverse a) (hiddenAutomorphism N S a θ).asHom
  have e : unitTransportLinear (S.labels.inverse a) (hiddenAutomorphism N S a θ).asHom = θ.asHom := by
    change ((unitTransportStar S.dagger (hiddenStar_asHom N S) (S.labels.inverse a))
      ((hiddenAutomorphism N S a) θ)).asHom = θ.asHom
    rw [hiddenAutomorphism, StarAlgEquiv.apply_symm_apply]
  rw [e] at h
  exact h

/-- The same equation for every wire isomorphic to a simple wire: `α_Y` depends on the isomorphism type of `Y`
alone. -/
theorem rightUnitEnd_of_iso (a : A) {W : N.Completed} (i : W ≅ S.labels.obj a) (θ : End (𝟙_ N.Completed)) :
    rightUnitEnd W θ.asHom = leftUnitEnd W (hiddenAutomorphism N S a θ).asHom := by
  rw [rightUnitEnd_conj_iso N i, leftUnitEnd_conj_iso N i, rightUnitEnd_eq_hiddenAutomorphism]

/-- Two isomorphic simple wires have the same automorphism. -/
theorem hiddenAutomorphism_eq_of_iso {a b : A} (i : S.labels.obj a ≅ S.labels.obj b) :
    hiddenAutomorphism N S a = hiddenAutomorphism N S b := by
  unfold hiddenAutomorphism
  rw [unitTransportStar_iso S.dagger (hiddenStar_asHom N S) (S.labels.inverse a) (S.labels.inverse b) i]

/-- The unit wire has the identity automorphism. -/
theorem hiddenAutomorphism_one : hiddenAutomorphism N S 1 = StarAlgEquiv.refl ℂ _ := by
  unfold hiddenAutomorphism
  rw [unitTransportStar_iso S.dagger (hiddenStar_asHom N S) (S.labels.inverse 1) TensorInverse.unit
    S.labels.unitIso, unitTransportStar_unit]
  rfl

/-- `α_{Y Y'} = α_Y ∘ α_{Y'}`: the map `Y ↦ α_Y` is a homomorphism of the group of the simple wires. -/
theorem hiddenAutomorphism_mul (a b : A) (θ : End (𝟙_ N.Completed)) :
    hiddenAutomorphism N S (a * b) θ = hiddenAutomorphism N S a (hiddenAutomorphism N S b θ) := by
  unfold hiddenAutomorphism
  rw [← unitTransportStar_iso S.dagger (hiddenStar_asHom N S) ((S.labels.inverse a).tensor (S.labels.inverse b))
    (S.labels.inverse (a * b)) (S.labels.tensorIso a b), unitTransportStar_tensor]
  rfl

/-- **Every map of a simple wire to itself is `ϑ ⊗ 1_Y` for exactly one closed diagram `ϑ`**, also for every wire
isomorphic to a simple wire. -/
theorem hiddenStructure_end_unique (a : A) {W : N.Completed} (i : W ≅ S.labels.obj a) (f : W ⟶ W) :
    ∃! θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed, f = leftUnitEnd W θ := by
  have conj : ∀ θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      leftUnitEnd W θ = i.hom ≫ leftUnitEnd (S.labels.obj a) θ ≫ i.inv := leftUnitEnd_conj_iso N i
  obtain ⟨θ, hθ⟩ := (leftUnitEnd_bijective (S.labels.inverse a)).2 (i.inv ≫ f ≫ i.hom)
  refine ⟨θ, ?_, fun θ' h' => ?_⟩
  · change f = leftUnitEnd W θ
    rw [conj, hθ]
    simp
  · apply (leftUnitEnd_bijective (S.labels.inverse a)).1
    have e : leftUnitEnd (S.labels.obj a) θ' = i.inv ≫ f ≫ i.hom := by
      rw [h', conj]
      simp
    rw [e, hθ]

/-- **Lemma 17.16 (HS3)**: for every simple wire `Y` of Lemma 17.16(b) (a wire isomorphic to a label
`S.labels.obj a`), every map of `Y` to itself is `ϑ ⊗ 1_Y` for exactly one `ϑ ∈ 𝒞`, and `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y`
for an automorphism `α_Y` of `𝒞` that respects the adjoint (a star algebra equivalence) and depends on the
isomorphism type of `Y` alone; the map `Y ↦ α_Y` is a homomorphism of the group of Lemma 17.16(b). -/
theorem hiddenStructure_HS3 :
    ∃ α : A → (End (𝟙_ N.Completed) ≃⋆ₐ[ℂ] End (𝟙_ N.Completed)),
      (∀ (a : A) (W : N.Completed), Nonempty (W ≅ S.labels.obj a) → ∀ f : W ⟶ W,
        ∃! θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed, f = leftUnitEnd W θ) ∧
      (∀ (a : A) (W : N.Completed), Nonempty (W ≅ S.labels.obj a) → ∀ θ : End (𝟙_ N.Completed),
        rightUnitEnd W θ.asHom = leftUnitEnd W (α a θ).asHom) ∧
      (∀ a b : A, Nonempty (S.labels.obj a ≅ S.labels.obj b) → α a = α b) ∧
      α 1 = StarAlgEquiv.refl ℂ _ ∧
      (∀ (a b : A) (θ : End (𝟙_ N.Completed)), α (a * b) θ = α a (α b θ)) :=
  ⟨hiddenAutomorphism N S, fun a _ ⟨i⟩ f => hiddenStructure_end_unique N S a i f,
    fun a _ ⟨i⟩ θ => rightUnitEnd_of_iso N S a i θ, fun _ _ ⟨i⟩ => hiddenAutomorphism_eq_of_iso N S i,
    hiddenAutomorphism_one N S, hiddenAutomorphism_mul N S⟩

end SymPlGH.Paper.OddMoment
