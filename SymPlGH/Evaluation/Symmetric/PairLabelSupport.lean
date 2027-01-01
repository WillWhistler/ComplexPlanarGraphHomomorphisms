module

public import SymPlGH.Evaluation.Symmetric.PairGradeSupport

/-!
# The pair support of an endomorphism

See Lemmas 17.16 and 17.27. Over labels `(c, s)` of the pairs of a
fermion, an endomorphism `f : W → W` has the **pair support** `σ : J₀ → J₀` (`PointedLabels.PairLabelSupport`) when
`(f ▷ (c, s'))` kills every arrow `(a, s) → W ⊗ (c, s')` with `c ≠ σ a`, for both exponents. The grade factors have
the pair supports of their grades exactly when they have the pair support of the grades (`pairGradeSupport_iff`).
Pair support is stable under compression, multiples, sums and tensor products, with `σ_f ⊗ σ_g = σ_g ∘ σ_f`
(`PairLabelSupport.tensor`, by resolving the middle label), and the fibres vanish off it
(`GeneratedReading.fibreMor_eq_zero_of_pairLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open scoped Matrix InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {J₀ : Type} (P : PointedLabels d (J₀ × Bool))

/-- **Pair support** of an endomorphism: `(f ▷ (c, s'))` kills every arrow `(a, s) → W ⊗ (c, s')` with `c ≠ σ a`. -/
def PairLabelSupport {W : Q} (f : W ⟶ W) (σ : J₀ → J₀) : Prop :=
  ∀ (a c : J₀) (s s' : Bool) (u : P.obj (a, s) ⟶ W ⊗ P.obj (c, s')), c ≠ σ a → u ≫ (f ▷ P.obj (c, s')) = 0

variable {P}

/-- The grade factors have the pair support of their grades exactly when each has the pair support of its grade. -/
theorem pairGradeSupport_iff {W : Q} {D : ℕ} {G : Type} [Group G] [MulAction G J₀] (gr : Fin D → (W ⟶ W))
    (gtr : Fin D → G) : P.PairGradeSupport gr gtr ↔ ∀ t, P.PairLabelSupport (gr t) (fun a => gtr t • a) :=
  ⟨fun h t a c s s' u hc => h t a c s s' u hc, fun h t a c s s' u hc => h t a c s s' u hc⟩

/-- Pair support passes to compressions: `ι ≫ T ≫ κ` has the pair support of `T`. -/
theorem PairLabelSupport.conj {W V : Q} {T : V ⟶ V} {σ : J₀ → J₀} (hT : P.PairLabelSupport T σ)
    (i : W ⟶ V) (j : V ⟶ W) : P.PairLabelSupport (i ≫ T ≫ j) σ := by
  intro a c s s' u hc
  rw [comp_whiskerRight, comp_whiskerRight, ← Category.assoc, ← Category.assoc,
    hT a c s s' (u ≫ (i ▷ P.obj (c, s'))) hc, Limits.zero_comp]

/-- Pair support passes to multiples. -/
theorem PairLabelSupport.smul {W : Q} {f : W ⟶ W} {σ : J₀ → J₀} (hf : P.PairLabelSupport f σ) (r : ℂ) :
    P.PairLabelSupport (r • f) σ := by
  have h := hf.conj (r • 𝟙 W) (𝟙 W)
  rwa [Category.comp_id, Linear.smul_comp, Category.id_comp] at h

/-- Pair support is closed under finite sums. -/
theorem PairLabelSupport.sum {W : Q} {κ : Type*} (s : Finset κ) {T : κ → (W ⟶ W)} {σ : J₀ → J₀}
    (hT : ∀ k ∈ s, P.PairLabelSupport (T k) σ) : P.PairLabelSupport (∑ k ∈ s, T k) σ := by
  intro a c e e' u hc
  rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun k hk => hT k hk a c e e' u hc

/-- **Pair support of a tensor product**: `f ⊗ g` has the pair support `σ_g ∘ σ_f`. -/
theorem PairLabelSupport.tensor {W V : Q} {f : W ⟶ W} {g : V ⟶ V} {σf σg : J₀ → J₀}
    (hf : P.PairLabelSupport f σf) (hg : P.PairLabelSupport g σg) : P.PairLabelSupport (f ⊗ₘ g) (σg ∘ σf) := by
  intro a c s s' u hc
  obtain ⟨n, l, v, -, total⟩ := P.resolve (V ⊗ P.obj (c, s'))
  have split : (f ⊗ₘ g) ▷ P.obj (c, s') =
      (α_ W V (P.obj (c, s'))).hom ≫ (f ▷ (V ⊗ P.obj (c, s'))) ≫ (W ◁ (g ▷ P.obj (c, s'))) ≫
        (α_ W V (P.obj (c, s'))).inv := by
    rw [tensorHom_def]
    monoidal
  have ins : (f ▷ (V ⊗ P.obj (c, s'))) ≫ (W ◁ (g ▷ P.obj (c, s'))) =
      ∑ i, (W ◁ d.adjoint (v i)) ≫ (f ▷ P.obj (l i)) ≫ (W ◁ (v i ≫ (g ▷ P.obj (c, s')))) := by
    conv_lhs => rw [← Category.id_comp (g ▷ P.obj (c, s')), ← total]
    rw [Preadditive.sum_comp, CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← whisker_exchange,
      Category.assoc]
  rw [split, reassoc_of% ins, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hm : (l i).1 = σf a
  · have hz : v i ≫ (g ▷ P.obj (c, s')) = 0 := hg (l i).1 c (l i).2 s' (v i) (by rw [hm]; exact hc)
    rw [hz, MonoidalPreadditive.whiskerLeft_zero]
    simp only [Limits.comp_zero, Limits.zero_comp]
  · have hz : (u ≫ (α_ W V (P.obj (c, s'))).hom ≫ (W ◁ d.adjoint (v i))) ≫ (f ▷ P.obj ((l i).1, (l i).2)) = 0 :=
      hf a (l i).1 s (l i).2 _ hm
    simp only [Category.assoc] at hz ⊢
    rw [reassoc_of% hz, Limits.zero_comp]

end PointedLabels

namespace GeneratedReading

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (P : PointedLabels d (J₀ × Bool)) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **The fibre of an endomorphism vanishes off its pair support.** -/
theorem fibreMor_eq_zero_of_pairLabel {X : Word L} {f : R.w X ⟶ R.w X} {σ : J₀ → J₀}
    (hf : P.PairLabelSupport f σ) {a c : J₀} (s s' : Bool) (hc : c ≠ σ a) :
    R.fibreMor P f (a, s) (c, s') = 0 := by
  funext i j
  change inner ℂ (R.basis P X (a, s) (c, s') i)
    ((P.rowState (a, s)).right (f ▷ P.obj (c, s')) (R.basis P X (a, s) (c, s') j)) = 0
  obtain ⟨u, hu⟩ := ((P.rowState (a, s)).vector _).surjective (R.basis P X (a, s) (c, s') j)
  rw [← hu, ComplexDagger.RowState.right_vector, hf a c s s' u hc, map_zero, inner_zero_right]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
