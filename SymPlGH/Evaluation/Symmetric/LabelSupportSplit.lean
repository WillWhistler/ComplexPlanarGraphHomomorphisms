module

public import SymPlGH.Evaluation.Symmetric.OpenedReaders

/-!
# Label support through a splitting into label-shifting summands

See Section 17. An endomorphism that factors
as a finite sum `f = Σ_i π_i ≫ ι_i` through objects `X_i` which shift labels by `σ` (every arrow
`a → X_i ⊗ c` vanishes unless `c = σ a`) has label support `σ` (`PointedLabels.LabelSupport.of_split`).
An object `X` with a left inverse shifts the labels by `σ` as soon as `X ⊗ c` is isomorphic to a label for
every label `c` and `X ⊗ σ a ≅ a` for every `a` (`PointedLabels.shiftsLabels_of_inverse`); such a `σ` is
unique (`PointedLabels.shift_unique`), and the shifts of a tensor product compose
(`PointedLabels.shift_tensor`). This is the form in which a grade projector has label support: its range
splits into copies of the invertible label of its grade, and tensoring with that label moves the labels by a
fixed permutation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- **An object shifts the labels by `σ`**: every arrow `a → X ⊗ c` vanishes unless `c = σ a`. -/
def ShiftsLabels (X : Q) (σ : Lab → Lab) : Prop :=
  ∀ (a c : Lab) (u : P.obj a ⟶ X ⊗ P.obj c), c ≠ σ a → u = 0

/-- **Label support through a splitting into label-shifting summands**: every term of
`f = Σ_i π_i ≫ ι_i` either vanishes or factors through an object shifting the labels by `σ`. -/
theorem LabelSupport.of_split {W : Q} {f : W ⟶ W} {σ : Lab → Lab} {n : ℕ} (X : Fin n → Q)
    (π : ∀ i, W ⟶ X i) (ι : ∀ i, X i ⟶ W) (hf : f = ∑ i, π i ≫ ι i)
    (hX : ∀ i, π i ≫ ι i = 0 ∨ P.ShiftsLabels (X i) σ) : P.LabelSupport f σ := by
  intro a c u hc
  rw [hf, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hX i with h | h
  · rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  · rw [comp_whiskerRight, ← Category.assoc, h a c (u ≫ (π i ▷ P.obj c)) hc, Limits.zero_comp]

/-- Shifting labels is invariant under isomorphism. -/
theorem ShiftsLabels.of_iso {X Y : Q} {σ : Lab → Lab} (h : P.ShiftsLabels X σ) (e : X ≅ Y) :
    P.ShiftsLabels Y σ := by
  intro a c u hc
  have hz := h a c (u ≫ (e.inv ▷ P.obj c)) hc
  calc u = (u ≫ (e.inv ▷ P.obj c)) ≫ (e.hom ▷ P.obj c) := by
        rw [Category.assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Category.comp_id]
    _ = 0 := by rw [hz, Limits.zero_comp]

/-- A scalar multiple of an endomorphism with label support has the same support. -/
theorem LabelSupport.smul {W : Q} {f : W ⟶ W} {σ : Lab → Lab} (hf : P.LabelSupport f σ) (z : ℂ) :
    P.LabelSupport (z • f) σ := by
  intro a c u hc
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, hf a c u hc, smul_zero]

/-- The zero endomorphism has every label support. -/
theorem LabelSupport.zero {W : Q} (σ : Lab → Lab) : P.LabelSupport (0 : W ⟶ W) σ := by
  intro a c u _
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- Isomorphic labels are equal: an isomorphism between distinct labels would be zero. -/
theorem eq_of_iso {a b : Lab} (e : P.obj a ≅ P.obj b) : a = b := by
  by_contra h
  apply P.id_ne a
  rw [← e.hom_inv_id, P.off h e.hom, Limits.zero_comp]

/-- Tensoring with an object with a left inverse cancels: `X ⊗ A ≅ X ⊗ B` gives `A ≅ B`. -/
def cancelIso {X A B X' : Q} (inv : X' ⊗ X ≅ 𝟙_ Q) (e : X ⊗ A ≅ X ⊗ B) : A ≅ B :=
  (λ_ A).symm ≪≫ whiskerRightIso inv.symm A ≪≫ α_ X' X A ≪≫ whiskerLeftIso X' e ≪≫ (α_ X' X B).symm ≪≫
    whiskerRightIso inv B ≪≫ λ_ B

/-- **The label shift of an object with a left inverse is unique**: if `X ⊗ σ a ≅ a` and
`X ⊗ σ' a ≅ a` for every label `a`, then `σ = σ'`. -/
theorem shift_unique {X X' : Q} (inv : X' ⊗ X ≅ 𝟙_ Q) {σ σ' : Lab → Lab}
    (hσ : ∀ a, Nonempty (X ⊗ P.obj (σ a) ≅ P.obj a)) (hσ' : ∀ a, Nonempty (X ⊗ P.obj (σ' a) ≅ P.obj a)) :
    σ = σ' := by
  funext a
  obtain ⟨e⟩ := hσ a
  obtain ⟨e'⟩ := hσ' a
  exact P.eq_of_iso (cancelIso inv (e ≪≫ e'.symm))

/-- **An object with a left inverse that moves every label to a label shifts the labels**: if `X ⊗ c` is
isomorphic to a label for every label `c`, and `X ⊗ σ a ≅ a` for every label `a`, then every arrow
`a → X ⊗ c` vanishes unless `c = σ a`. -/
theorem shiftsLabels_of_inverse {X X' : Q} (inv : X' ⊗ X ≅ 𝟙_ Q) (σ : Lab → Lab)
    (close : ∀ c, ∃ r, Nonempty (X ⊗ P.obj c ≅ P.obj r))
    (hσ : ∀ a, Nonempty (X ⊗ P.obj (σ a) ≅ P.obj a)) : P.ShiftsLabels X σ := by
  intro a c u hc
  obtain ⟨r, ⟨e⟩⟩ := close c
  by_cases har : a = r
  · subst har
    obtain ⟨f⟩ := hσ a
    exact absurd (P.eq_of_iso (cancelIso inv (e ≪≫ f.symm))) hc
  · have hz : u ≫ e.hom = 0 := P.off har _
    calc u = (u ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      _ = 0 := by rw [hz, Limits.zero_comp]

/-- **The shifts of a tensor product compose**: `X ⊗ Y` shifts by `σ_Y ∘ σ_X`. -/
theorem shift_tensor {X Y : Q} {σX σY : Lab → Lab}
    (hX : ∀ a, Nonempty (X ⊗ P.obj (σX a) ≅ P.obj a)) (hY : ∀ a, Nonempty (Y ⊗ P.obj (σY a) ≅ P.obj a))
    (a : Lab) : Nonempty ((X ⊗ Y) ⊗ P.obj (σY (σX a)) ≅ P.obj a) := by
  obtain ⟨f⟩ := hY (σX a)
  obtain ⟨e⟩ := hX a
  exact ⟨α_ X Y _ ≪≫ whiskerLeftIso X f ≪≫ e⟩

end PointedLabels

end SymPlGH.Evaluation.Symmetric
