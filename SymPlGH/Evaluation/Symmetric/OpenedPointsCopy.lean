module

public import SymPlGH.Evaluation.Symmetric.OpenedPointsMap

/-!
# Grouplike points and counits along isomorphisms, monoidal functors and readings

See Theorem 17.5 and Lemmas 17.16 and 17.24: for point states duplication is used, and the tags pass these loops and
can be copied. A point `p : 1 → K` is copied by `Δ : K → K ⊗ K` when
`p Δ = λ⁻¹ (p ⊗ p)`, and read one by `c : K → 1` when `p c = 1`. Both properties pass along a unitary
identification of the object (`copies_iso`, `counit_iso`), along a monoidal functor read through its comparisons
(`copies_map`, `counit_map`), and, for the reading of a copy and a counit of the code letter, along a reading
followed by a functor (`GeneratedReading.copy_comp`, `GeneratedReading.counit_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

universe u v u' v'

section Copies

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
variable {Q' : Type u'} [Category.{v'} Q'] [MonoidalCategory Q']

/-- **A copied point is copied along an isomorphism** of its object. -/
theorem copies_iso {K K' : Q} (p : 𝟙_ Q ⟶ K) (Δ : K ⟶ K ⊗ K) (hp : p ≫ Δ = (λ_ (𝟙_ Q)).inv ≫ (p ⊗ₘ p))
    (u : K ≅ K') :
    (p ≫ u.hom) ≫ (u.inv ≫ Δ ≫ (u.hom ⊗ₘ u.hom)) = (λ_ (𝟙_ Q)).inv ≫ ((p ≫ u.hom) ⊗ₘ (p ≫ u.hom)) := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hp, tensorHom_comp_tensorHom]

/-- **A point read one by a counit is read one along an isomorphism** of its object. -/
theorem counit_iso {K K' : Q} (p : 𝟙_ Q ⟶ K) (c : K ⟶ 𝟙_ Q) (hp : p ≫ c = 𝟙 _) (u : K ≅ K') :
    (p ≫ u.hom) ≫ (u.inv ≫ c) = 𝟙 _ := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, hp]

/-- **A copied point is carried by a monoidal functor**, read through its unit and tensor comparisons. -/
theorem copies_map (Φ : Q ⥤ Q') [Φ.Monoidal] {K : Q} (p : 𝟙_ Q ⟶ K) (Δ : K ⟶ K ⊗ K)
    (hp : p ≫ Δ = (λ_ (𝟙_ Q)).inv ≫ (p ⊗ₘ p)) :
    ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) ≫ (Φ.map Δ ≫ (Functor.Monoidal.μIso Φ K K).inv) =
      (λ_ (𝟙_ Q')).inv ≫
        (((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) ⊗ₘ ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p)) := by
  simp only [Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [← Φ.map_comp_assoc, hp, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_tensor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_comp_tensorHom,
    tensorHom_def' (Functor.LaxMonoidal.ε Φ) (Functor.LaxMonoidal.ε Φ)]
  simp only [Category.assoc]

/-- **A point read one by a counit is read one along a monoidal functor**, read through its unit comparison. -/
theorem counit_map (Φ : Q ⥤ Q') [Φ.Monoidal] {K : Q} (p : 𝟙_ Q ⟶ K) (c : K ⟶ 𝟙_ Q) (hp : p ≫ c = 𝟙 _) :
    ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) ≫ (Φ.map c ≫ (Functor.Monoidal.εIso Φ).inv) = 𝟙 _ := by
  rw [Category.assoc, ← Φ.map_comp_assoc, hp, Φ.map_id, Category.id_comp, Iso.hom_inv_id]

end Copies

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {ι : Type} {F : Alphabet (Option ι)}
  (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (Option ι)} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)

/-- **The opened points copied by the reading of a copy of the code letter stay copied** along a reading followed
by a functor. -/
theorem copy_comp {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)
    (copy : F.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hcopy : ∀ i, O.pt i ≫ R.G copy =
      (λ_ (𝟙_ Q)).inv ≫ (O.pt i ⊗ₘ O.pt i) ≫ (R.e (.letter none) (.letter none)).inv)
    (i : Fin D) :
    ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)) ≫ (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).G copy =
      (λ_ (𝟙_ Q')).inv ≫
        (((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)) ⊗ₘ ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i))) ≫
          ((R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e (.letter none) (.letter none)).inv := by
  have hp : O.pt i ≫ (R.G copy ≫ (R.e (.letter none) (.letter none)).hom) =
      (λ_ (𝟙_ Q)).inv ≫ (O.pt i ⊗ₘ O.pt i) := by
    rw [← Category.assoc, hcopy i]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := copies_map Φ (O.pt i) _ hp
  change _ ≫ Φ.map (R.G copy) = _ ≫ _ ≫
    ((Functor.Monoidal.μIso Φ _ _).hom ≫ Φ.map (R.e (.letter none) (.letter none)).inv)
  rw [← Category.assoc (λ_ (𝟙_ Q')).inv, ← h]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_map, Category.comp_id]

/-- **The opened points read one by the reading of a counit of the code letter stay read one** along a reading
followed by a functor. -/
theorem counit_comp {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (counit : F.homSpan (.letter none) .empty)
    (hcounit : ∀ i, O.pt i ≫ R.G counit = R.e₀.inv) (i : Fin D) :
    ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt i)) ≫ (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).G counit =
      (R.comp Φ map_adjoint μ_unitary ε_unitary faithful).e₀.inv := by
  change _ ≫ Φ.map (R.G counit) = (Functor.Monoidal.εIso Φ).hom ≫ Φ.map R.e₀.inv
  rw [Category.assoc, ← Φ.map_comp, hcounit i]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
