module

public import SymPlGH.Evaluation.Odd.Chains.ReadWords

/-!
# Supported actual maps: words with range letters (Section 15)

Section 15 (the cut wire `M = pW` and
the balanced product `P` are ranges of projections).

Let `act₀` be an actual class on the words in base letters `L₀` read by `read₀`. A *range letter*
`a` is an object `B a` with an isometry `j a : B a → read₀(β a)` into the reading of a base word
whose range projection `j^* j` is actual. On the words in range letters, read by `B`:

* `baseWord u`: the base word of `u` (each letter replaced by its base word); `liftJ u`: the tensor
  product of the isometries, an isometry with actual range projection (`liftJ_iso`, `liftJ_proj`);
* `rangeAct`: the maps `f` with `f = J_u g J_v^*` for an actual `g` of the base words, an actual class
  (the restrictions of actual maps to the ranges at both ends);
* `rangeAct_finite`: whole finite type of `act₀` gives it for `rangeAct`: the maps at a pair of
  words are the images of the actual maps at the base words under one linear map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom' {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  simp only [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  exact whisker_exchange (d.adjoint f) (d.adjoint g)

variable {L₀ : Type} {read₀ : L₀ → C} (act₀ : ActualClass (dagger read₀ d))
  {Lx : Type} (B : Lx → C) (β : Lx → Word L₀) (j : ∀ a, B a ⟶ Words.real read₀ (β a))

/-- The base word of a word in range letters. -/
def baseWord : Word Lx → Word L₀
  | .empty => .empty
  | .letter a => β a
  | .tensor u v => .tensor (baseWord u) (baseWord v)

/-- The tensor product of the isometries of the letters. -/
def liftJ : ∀ u : Word Lx, Words.real B u ⟶ Words.real read₀ (baseWord β u)
  | .empty => 𝟙 _
  | .letter a => j a
  | .tensor u v => liftJ u ⊗ₘ liftJ v

variable {B β j}

/-- The lifted isometry of every word is an isometry when all letter isometries are. -/
theorem liftJ_iso (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _) :
    ∀ u : Word Lx, liftJ B β j u ≫ d.adjoint (liftJ B β j u) = 𝟙 _
  | .empty => by
      change 𝟙 _ ≫ d.adjoint (𝟙 _) = 𝟙 _
      rw [d.adjoint_id, Category.comp_id]
  | .letter a => hj a
  | .tensor u v => by
      change (liftJ B β j u ⊗ₘ liftJ B β j v) ≫ d.adjoint (liftJ B β j u ⊗ₘ liftJ B β j v) = _
      rw [adjoint_tensorHom', tensorHom_comp_tensorHom, liftJ_iso hj u, liftJ_iso hj v,
        id_tensorHom_id]

/-- The range projection of the lifted isometry of every word is actual when those of the letters
    are. -/
theorem liftJ_proj
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual) :
    ∀ u : Word Lx, (InducedCategory.homMk (d.adjoint (liftJ B β j u) ≫ liftJ B β j u) :
      @Quiver.Hom (Words read₀) _ (baseWord β u) (baseWord β u)) ∈ act₀.actual
  | .empty => by
      have e : (InducedCategory.homMk (d.adjoint (liftJ B β j .empty) ≫ liftJ B β j .empty) :
          @Quiver.Hom (Words read₀) _ (baseWord β .empty) (baseWord β .empty)) = 𝟙 _ := by
        apply InducedCategory.hom_ext
        change d.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
        rw [d.adjoint_id, Category.comp_id]
      rw [e]
      exact act₀.id_mem _
  | .letter a => hp a
  | .tensor u v => by
      have e : (InducedCategory.homMk (d.adjoint (liftJ B β j (.tensor u v)) ≫
          liftJ B β j (.tensor u v)) :
          @Quiver.Hom (Words read₀) _ (baseWord β (.tensor u v)) (baseWord β (.tensor u v))) =
          ((InducedCategory.homMk (d.adjoint (liftJ B β j u) ≫ liftJ B β j u) :
            @Quiver.Hom (Words read₀) _ (baseWord β u) (baseWord β u)) ▷
              (show Words read₀ from baseWord β v)) ≫
          ((show Words read₀ from baseWord β u) ◁
            (InducedCategory.homMk (d.adjoint (liftJ B β j v) ≫ liftJ B β j v) :
              @Quiver.Hom (Words read₀) _ (baseWord β v) (baseWord β v))) := by
        apply InducedCategory.hom_ext
        change d.adjoint (liftJ B β j u ⊗ₘ liftJ B β j v) ≫ (liftJ B β j u ⊗ₘ liftJ B β j v) = _
        rw [adjoint_tensorHom', tensorHom_comp_tensorHom, tensorHom_def]
        rfl
      rw [e]
      exact act₀.comp_mem (act₀.whiskerRight_mem _ (liftJ_proj hp u))
        (act₀.whiskerLeft_mem _ (liftJ_proj hp v))

variable (B β j)

/-- **The supported actual maps** on the words in range letters. -/
def rangeLetterAct (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual) : ActualClass (dagger B d) where
  actual {u v} := {f | ∃ g : @Quiver.Hom (Words read₀) _ (baseWord β u) (baseWord β v), g ∈ act₀.actual ∧
    f.hom = liftJ B β j u ≫ g.hom ≫ d.adjoint (liftJ B β j v)}
  id_mem u := ⟨𝟙 _, act₀.id_mem _, by
    change 𝟙 _ = liftJ B β j u ≫ 𝟙 _ ≫ d.adjoint (liftJ B β j u)
    rw [Category.id_comp, liftJ_iso hj]⟩
  comp_mem := by
    rintro u v w f f' ⟨g, hg, ef⟩ ⟨g', hg', ef'⟩
    refine ⟨g ≫ InducedCategory.homMk (d.adjoint (liftJ B β j v) ≫ liftJ B β j v) ≫ g',
      act₀.comp_mem hg (act₀.comp_mem (liftJ_proj act₀ hp v) hg'), ?_⟩
    change f.hom ≫ f'.hom = liftJ B β j u ≫ (g.hom ≫ (d.adjoint (liftJ B β j v) ≫ liftJ B β j v) ≫
      g'.hom) ≫ d.adjoint (liftJ B β j w)
    rw [ef, ef']
    simp only [Category.assoc]
  whiskerLeft_mem := by
    rintro w u v f ⟨g, hg, ef⟩
    refine ⟨(show Words read₀ from baseWord β w) ◁ g, act₀.whiskerLeft_mem _ hg, ?_⟩
    change Words.real B w ◁ f.hom = (liftJ B β j w ⊗ₘ liftJ B β j u) ≫
      (Words.real read₀ (baseWord β w) ◁ g.hom) ≫ d.adjoint (liftJ B β j w ⊗ₘ liftJ B β j v)
    rw [ef, adjoint_tensorHom', ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, liftJ_iso hj]
  whiskerRight_mem := by
    rintro u v f w ⟨g, hg, ef⟩
    refine ⟨g ▷ (show Words read₀ from baseWord β w), act₀.whiskerRight_mem _ hg, ?_⟩
    change f.hom ▷ Words.real B w = (liftJ B β j u ⊗ₘ liftJ B β j w) ≫
      (g.hom ▷ Words.real read₀ (baseWord β w)) ≫ d.adjoint (liftJ B β j v ⊗ₘ liftJ B β j w)
    rw [ef, adjoint_tensorHom', ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, liftJ_iso hj]
  adjoint_mem := by
    rintro u v f ⟨g, hg, ef⟩
    refine ⟨(dagger read₀ d).adjoint g, act₀.adjoint_mem hg, ?_⟩
    change d.adjoint f.hom = liftJ B β j v ≫ d.adjoint g.hom ≫ d.adjoint (liftJ B β j u)
    rw [ef, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  associator_mem u v w := by
    refine ⟨(α_ _ _ _).hom, act₀.associator_mem _ _ _, ?_⟩
    change (α_ (Words.real B u) (Words.real B v) (Words.real B w)).hom =
      ((liftJ B β j u ⊗ₘ liftJ B β j v) ⊗ₘ liftJ B β j w) ≫ (α_ _ _ _).hom ≫
        d.adjoint (liftJ B β j u ⊗ₘ (liftJ B β j v ⊗ₘ liftJ B β j w))
    rw [associator_naturality_assoc, adjoint_tensorHom', adjoint_tensorHom',
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, liftJ_iso hj, liftJ_iso hj, liftJ_iso hj,
      id_tensorHom_id, id_tensorHom_id, Category.comp_id]
  leftUnitor_mem u := by
    refine ⟨(λ_ _).hom, act₀.leftUnitor_mem _, ?_⟩
    change (λ_ (Words.real B u)).hom = (𝟙 _ ⊗ₘ liftJ B β j u) ≫ (λ_ _).hom ≫
      d.adjoint (liftJ B β j u)
    rw [id_tensorHom, leftUnitor_naturality_assoc, liftJ_iso hj, Category.comp_id]
  rightUnitor_mem u := by
    refine ⟨(ρ_ _).hom, act₀.rightUnitor_mem _, ?_⟩
    change (ρ_ (Words.real B u)).hom = (liftJ B β j u ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom ≫
      d.adjoint (liftJ B β j u)
    rw [tensorHom_id, rightUnitor_naturality_assoc, liftJ_iso hj, Category.comp_id]

/-- **Whole finite type of the supported actual maps.** -/
theorem rangeLetterAct_finite (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual) (h : ActualFiniteRays act₀) :
    ActualFiniteRays (rangeLetterAct act₀ B β j hj hp) := by
  intro u v
  let Φ : (@Quiver.Hom (Words read₀) _ (baseWord β u) (baseWord β v)) →ₗ[ℂ] (u ⟶ v) :=
    { toFun := fun g => InducedCategory.homMk (liftJ B β j u ≫ g.hom ≫ d.adjoint (liftJ B β j v))
      map_add' := fun g g' => by
        ext; simp [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c g => by
        ext; simp [Linear.smul_comp, Linear.comp_smul] }
  refine ((h _ _).image (fun l => l.map Φ)).subset ?_
  rintro l ⟨f, ⟨g, hg, ef⟩, hf0, rfl⟩
  have hfg : f = Φ g := by ext; exact ef
  refine ⟨ℂ ∙ g, ⟨g, hg, ?_, rfl⟩, ?_⟩
  · rintro rfl
    exact hf0 (hfg.trans (map_zero Φ))
  · change (ℂ ∙ g).map Φ = ℂ ∙ f
    rw [Submodule.map_span, Set.image_singleton, hfg]

end SymPlGH.Evaluation.Odd.Chains.ReadWords
