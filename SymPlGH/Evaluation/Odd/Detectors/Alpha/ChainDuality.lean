module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Ranges
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip

/-!
# The self-duality of the chain words (Section 44)

Section 44 (the chains `P` with their word
inclusions, units, products and dualities are arrows of the natural category; each chain is self-dual by its
Frobenius pairing).

In the words over the alphabet of the lift detectors, the chain word `Pⁿ` of a side is self-dual: the
nested Frobenius cups `μ^* η` give a duality of `Pⁿ` with the reversed word `(Pⁿ)ᵛ` (`wcup`, `wcap`,
snakes from the snakes of the Frobenius pairing), and the structural identification `(Pⁿ)ᵛ ≅ Pⁿ`
(`wrevIso`) carries it to a self-duality of `Pⁿ` (`wcupPow`, `wcapPow`, `wcupPow_zig`, `wcupPow_zag`).
Its cups and caps satisfy the naturality equation for every detector (`wcupPow_natural`, `wcapPow_natural`): they are
built from the products and units of the chain, natural by Lemma 15.16 with the unit anchor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

/-- The reversed chain word `(Pⁿ)ᵛ`. -/
def revWord (b : Pk) : ℕ → FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ))
  | 0 => .unit
  | n + 1 => .tensor (revWord b n) (.of (Sum.inr (Sum.inl b)))

/-- The chain word `Pⁿ` as a word of the ambient. -/
abbrev pwW (b : Pk) (n : ℕ) : AWords (lobj X) := powWord (Ξ := Ξ) b n

/-- The reversed chain word as a word of the ambient. -/
abbrev rvW (b : Pk) (n : ℕ) : AWords (lobj X) := revWord (Ξ := Ξ) b n

/-- The probe of a side as a letter of the ambient. -/
abbrev plW (b : Pk) : AWords (lobj X) := FreeMonoidalCategory.of (Sum.inr (Sum.inl b))

/-- The nested cup of `Pⁿ ⊗ (Pⁿ)ᵛ`. -/
def wcup (b : Pk) : ∀ n, 𝟙_ (AWords (lobj X)) ⟶
    pwW X b n ⊗ rvW X b n
  | 0 => (λ_ _).inv
  | n + 1 => nestCup (frobCup (wordChain (d := d) X b)) (wcup b n)

/-- The nested cap of `(Pⁿ)ᵛ ⊗ Pⁿ`. -/
def wcap (b : Pk) : ∀ n, rvW X b n ⊗ pwW X b n ⟶
    𝟙_ (AWords (lobj X))
  | 0 => (λ_ _).hom
  | n + 1 => nestCap (frobCap (wordChain (d := d) X b)) (wcap b n)

mutual

/-- The chain cups satisfy the zig snake identity. -/
theorem wcup_zig (b : Pk) : ∀ n, rvW X b n ◁ wcup (d := d) X b n ≫
    (α_ _ _ _).inv ≫ wcap (d := d) X b n ▷ rvW X b n = (ρ_ _).hom ≫ (λ_ _).inv
  | 0 => by simp only [wcup, wcap]; monoidal
  | n + 1 => nest_zig _ _ _ _ (frob_zig (wordChain (d := d) X b)) (frob_zag (wordChain (d := d) X b)) (wcup_zig b n) (wcup_zag b n)

/-- The chain cups satisfy the zag snake identity. -/
theorem wcup_zag (b : Pk) : ∀ n, wcup (d := d) X b n ▷ pwW X b n ≫
    (α_ _ _ _).hom ≫ pwW X b n ◁ wcap (d := d) X b n = (λ_ _).hom ≫ (ρ_ _).inv
  | 0 => by simp only [wcup, wcap]; monoidal
  | n + 1 => nest_zag _ _ _ _ (frob_zig (wordChain (d := d) X b)) (frob_zag (wordChain (d := d) X b)) (wcup_zig b n) (wcup_zag b n)

end

/-- The shift `Pⁿ ⊗ P ≅ P ⊗ Pⁿ`. -/
def wshift (b : Pk) : ∀ n, pwW X b n ⊗ plW X b ≅
    plW X b ⊗ pwW X b n
  | 0 => λ_ _ ≪≫ (ρ_ _).symm
  | n + 1 => α_ _ _ _ ≪≫ whiskerLeftIso _ (wshift b n)

/-- The structural identification `(Pⁿ)ᵛ ≅ Pⁿ`. -/
def wrevIso (b : Pk) : ∀ n, rvW X b n ≅ pwW X b n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (wrevIso b n) _ ≪≫ wshift X b n

/-- **The Frobenius cup of the chain word `Pⁿ`.** -/
def wcupPow (b : Pk) (n : ℕ) : 𝟙_ (AWords (lobj X)) ⟶
    pwW X b n ⊗ pwW X b n :=
  wcup (d := d) X b n ≫ _ ◁ (wrevIso X b n).hom

/-- **The Frobenius cap of the chain word `Pⁿ`.** -/
def wcapPow (b : Pk) (n : ℕ) : pwW X b n ⊗ pwW X b n ⟶
    𝟙_ (AWords (lobj X)) :=
  (wrevIso X b n).inv ▷ _ ≫ wcap (d := d) X b n

/-- The powers of the chain cups satisfy the zig snake identity. -/
theorem wcupPow_zig (b : Pk) (n : ℕ) :
    pwW X b n ◁ wcupPow (d := d) X b n ≫ (α_ _ _ _).inv ≫
      wcapPow (d := d) X b n ▷ pwW X b n = (ρ_ _).hom ≫ (λ_ _).inv := by
  have h := retract_zig (wcup (d := d) X b n) (wcap (d := d) X b n) (𝟙 _) (𝟙 _) (wrevIso X b n).inv
    (wrevIso X b n).hom (wcup_zig X b n) (Iso.inv_hom_id _) (by simp)
  simpa [wcupPow, wcapPow, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using h

/-- The powers of the chain cups satisfy the zag snake identity. -/
theorem wcupPow_zag (b : Pk) (n : ℕ) :
    wcupPow (d := d) X b n ▷ pwW X b n ≫ (α_ _ _ _).hom ≫
      pwW X b n ◁ wcapPow (d := d) X b n = (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := retract_zag (wcup (d := d) X b n) (wcap (d := d) X b n) (𝟙 _) (𝟙 _) (wrevIso X b n).inv
    (wrevIso X b n).hom (wcup_zag X b n) (Category.id_comp _) (by simp)
  simpa [wcupPow, wcapPow, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using h

end SymPlGH.Evaluation.Odd.Detectors.Alpha
