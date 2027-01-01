module

public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireSeed

/-!
# The action of a pair of hosts on the seeds of the wire (Section 15)

Lemmas 15.16 and 15.17 and Section 15 (the seed and the cap).

On the chains of a support pair:

* `stateTensor_assoc`, `stateTensor_assoc_inv`: the product of states is associative through the associator;
* `rContract_seed`, `lContract_seed`: an alternating word fed with its seed tensor contracts the seed of `W` (of
  `Wᵛ`) to itself, each `W Wᵛ` closing to `1` by the cap (`seed_dualSeed_cap`);
* `pairMiddle_eq_comp`: the action of a pair of hosts in the middle of the pair is the inclusion of their
  realizations followed by the action of the pair of their realization words;
* `pairMiddle_seed`: the action of the pair of realization words, fed with the seed tensors, is the product of the
  seed and the dual seed;
* `assocWordIso_eq`: the comparison of the realization words of `U (V W)` and `(U V) W` through the append
  isomorphisms is the identification of the equal words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

section States

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

end States

namespace ChainData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  (D : ChainData d act)

variable {D} {P₁ P₂ : C} {T₁ T₂ : List Bool}

variable (D)

/-- **The word of the wire is the wire.** -/
def wIso : D.wordObj [false] ≅ D.W := ρ_ D.W

/-- **The word of the dual wire is the dual wire.** -/
def wdIso : D.wordObj [true] ≅ D.Wd := ρ_ D.Wd

/-- **The comparison of the word of the pair with two hosts realized in `T₁`, `T₂` between them** with the product of
the wire, the realization words and the dual wire. -/
def spreadMap (T₁ T₂ : List Bool) : D.wordObj (([false] ++ ((T₁ ++ T₂) ++ (T₁ ++ T₂))) ++ [true]) ⟶
    (D.W ⊗ ((D.wordObj T₁ ⊗ D.wordObj T₂) ⊗ (D.wordObj T₁ ⊗ D.wordObj T₂))) ⊗ D.Wd :=
  (D.appendIso ([false] ++ ((T₁ ++ T₂) ++ (T₁ ++ T₂))) [true]).hom ≫
    (((D.appendIso [false] ((T₁ ++ T₂) ++ (T₁ ++ T₂))).hom ≫ (D.wIso.hom ⊗ₘ
      ((D.appendIso (T₁ ++ T₂) (T₁ ++ T₂)).hom ≫ ((D.appendIso T₁ T₂).hom ⊗ₘ (D.appendIso T₁ T₂).hom)))) ⊗ₘ
        D.wdIso.hom)

/-- **The action in the middle of the pair of the realization words**, as a map of words: the comparison with the
product, the contraction of the realization words against the wire and the dual wire by the caps, and the comparison
of `W ⊗ Wᵛ` with its word. -/
def middleCut (T₁ T₂ : List Bool) :
    D.wordObj (([false] ++ ((T₁ ++ T₂) ++ (T₁ ++ T₂))) ++ [true]) ⟶ D.wordObj ([false] ++ [true]) :=
  D.spreadMap T₁ T₂ ≫ D.pairMiddle (𝟙 (D.wordObj T₁)) (𝟙 (D.wordObj T₂)) ≫
    (D.wIso.inv ⊗ₘ D.wdIso.inv) ≫ (D.appendIso [false] [true]).inv

/-- **The comparison of the words `a (b c)` and `(a b) c` through the append isomorphisms is the identification of
the equal words.** -/
theorem assocWordIso_eq : ∀ a b c : List Bool,
    (D.appendIso a (b ++ c)).hom ≫ (D.wordObj a ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
      ((D.appendIso a b).inv ▷ D.wordObj c) ≫ (D.appendIso (a ++ b) c).inv =
        eqToHom (congrArg D.wordObj (List.append_assoc a b c).symm)
  | [], b, c => by
    change (λ_ (D.wordObj (b ++ c))).inv ≫ (𝟙_ C ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
      ((λ_ (D.wordObj b)).hom ▷ D.wordObj c) ≫ (D.appendIso b c).inv = 𝟙 _
    rw [← leftUnitor_inv_naturality_assoc]
    have e : (λ_ (D.wordObj b ⊗ D.wordObj c)).inv ≫ (α_ (𝟙_ C) (D.wordObj b) (D.wordObj c)).inv ≫
        ((λ_ (D.wordObj b)).hom ▷ D.wordObj c) = 𝟙 _ := by monoidal
    rw [reassoc_of% e, Iso.hom_inv_id]
  | x :: a, b, c => by
    have ih := assocWordIso_eq a b c
    change ((D.letter x ◁ (D.appendIso a (b ++ c)).hom) ≫ (α_ _ _ _).inv) ≫
      ((D.letter x ⊗ D.wordObj a) ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
      (((α_ _ _ _).hom ≫ (D.letter x ◁ (D.appendIso a b).inv)) ▷ D.wordObj c) ≫
      ((α_ _ _ _).hom ≫ (D.letter x ◁ (D.appendIso (a ++ b) c).inv)) = _
    have e : ((D.letter x ◁ (D.appendIso a (b ++ c)).hom) ≫ (α_ _ _ _).inv) ≫
        ((D.letter x ⊗ D.wordObj a) ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
        (((α_ _ _ _).hom ≫ (D.letter x ◁ (D.appendIso a b).inv)) ▷ D.wordObj c) ≫
        ((α_ _ _ _).hom ≫ (D.letter x ◁ (D.appendIso (a ++ b) c).inv)) =
        D.letter x ◁ ((D.appendIso a (b ++ c)).hom ≫ (D.wordObj a ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
          ((D.appendIso a b).inv ▷ D.wordObj c) ≫ (D.appendIso (a ++ b) c).inv) := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      monoidal
    rw [e, ih, MonoidalCategory.whiskerLeft_eqToHom]
    rfl

end ChainData

end SymPlGH.Evaluation.Odd.Chains
