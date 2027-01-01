module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedSwap
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of a generated exchange from the laws of its reading

Lemma 17.19, the naturality of the line exchange.

A generated reading is injective (`Palette.reading_G_injective`), so a generated exchange of the strand past a line
whose reading is a morphism natural against the reading of a product, carrying the reading of a unit through and
unitary satisfies the laws of an exchange as matrices (`swapLaws_of_reading`). The reading of the generated exchange
built from a cup and two exchanges is the corresponding composite of their readings (`G_swapMat`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L : Type} {F : Alphabet L}
  (R : GeneratedReading d F)

namespace GenHom

/-- The reading preserves composition. -/
theorem G_comp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : R.G (comp f g) = R.G f ≫ R.G g :=
  R.G_comp f g

/-- The reading sends tensor products to tensor products, conjugated by the tensorators. -/
theorem G_tensor {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') :
    R.G (tensor f g) = (R.e X Y).hom ≫ (R.G f ⊗ₘ R.G g) ≫ (R.e X' Y').inv :=
  R.G_tensor f g

/-- The reading sends identities to identities. -/
theorem G_id (X : Word L) : R.G (id X : F.homSpan X X) = 𝟙 _ := R.G_one X

/-- The reading preserves adjoints. -/
theorem G_adj {X Y : Word L} (f : F.homSpan X Y) : R.G (adj f) = d.adjoint (R.G f) := R.G_adjoint f

/-- The reading sends the associator of words to the associator, conjugated by the tensorators. -/
theorem G_assoc (X Y Z : Word L) :
    R.G (assoc X Y Z : F.homSpan _ _) = (R.e (.tensor X Y) Z).hom ≫ ((R.e X Y).hom ▷ R.w Z) ≫
      (α_ (R.w X) (R.w Y) (R.w Z)).hom ≫ (R.w X ◁ (R.e Y Z).inv) ≫ (R.e X (.tensor Y Z)).inv :=
  R.G_assoc X Y Z

/-- The reading sends the left unitor of words to the left unitor, conjugated by the tensorators. -/
theorem G_unitL (X : Word L) :
    R.G (unitL X : F.homSpan _ _) = (R.e .empty X).hom ≫ (R.e₀.hom ▷ R.w X) ≫ (λ_ (R.w X)).hom :=
  R.G_unitL X

/-- The reading sends the right unitor of words to the right unitor, conjugated by the tensorators. -/
theorem G_unitR (X : Word L) :
    R.G (unitR X : F.homSpan _ _) = (R.e X .empty).hom ≫ (R.w X ◁ R.e₀.hom) ≫ (ρ_ (R.w X)).hom :=
  R.G_unitR X

end GenHom

/-- The adjoint of the inverse tensorator is the tensorator. -/
alias adjoint_e_inv := SymPlGH.Evaluation.Symmetric.GeneratedReading.adjoint_e_inv

/-- The adjoint of the inverse unit isomorphism is the unit isomorphism. -/
theorem adjoint_e₀_inv : d.adjoint R.e₀.inv = R.e₀.hom := by
  rw [← R.e₀_unitary, d.adjoint_adjoint]

open GenHom in
/-- **The reading of the generated exchange** is the composite of the readings of the cup and the exchanges. -/
theorem G_swapMat {X Y Ll A : Word L} (cup : F.homSpan A (.tensor X Y))
    (e₁ : F.homSpan (.tensor Ll X) (.tensor X Ll)) (e₂ : F.homSpan (.tensor Ll Y) (.tensor Y Ll))
    (cupc : R.w A ⟶ R.w X ⊗ R.w Y) (e₁c : R.w Ll ⊗ R.w X ⟶ R.w X ⊗ R.w Ll)
    (e₂c : R.w Ll ⊗ R.w Y ⟶ R.w Y ⊗ R.w Ll) (hcup : R.G cup = cupc ≫ (R.e X Y).inv)
    (h₁ : R.G e₁ = (R.e Ll X).hom ≫ e₁c ≫ (R.e X Ll).inv) (h₂ : R.G e₂ = (R.e Ll Y).hom ≫ e₂c ≫ (R.e Y Ll).inv) :
    R.G (swapMat cup e₁ e₂) = (R.e Ll A).hom ≫ ((R.w Ll ◁ cupc) ≫ (α_ _ _ _).inv ≫ (e₁c ▷ R.w Y) ≫
      (α_ _ _ _).hom ≫ (R.w X ◁ e₂c) ≫ (α_ _ _ _).inv ≫ (d.adjoint cupc ▷ R.w Ll)) ≫ (R.e A Ll).inv := by
  simp only [swapMat, G_comp, G_tensor, G_id, G_adj, G_assoc, hcup, h₁, h₂, d.adjoint_comp, R.e_unitary,
    adjoint_e_inv, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator]
  simp

section Laws

variable {Ll A : Word L} (s : F.homSpan (.tensor Ll A) (.tensor A Ll)) (μ : F.homSpan (.tensor A A) A)
  (η : F.homSpan .empty A) (σc : R.w Ll ⊗ R.w A ⟶ R.w A ⊗ R.w Ll) (m : R.w A ⊗ R.w A ⟶ R.w A) (un : 𝟙_ Q ⟶ R.w A)

open GenHom in
include R in
/-- **A generated exchange whose reading is natural against the reading of a product, carries the reading of a unit
through and is unitary satisfies the laws of an exchange** as matrices. -/
theorem swapLaws_of_reading (hGs : R.G s = (R.e Ll A).hom ≫ σc ≫ (R.e A Ll).inv)
    (hGμ : R.G μ = (R.e A A).hom ≫ m) (hGη : R.G η = R.e₀.hom ≫ un)
    (hnat : (R.w Ll ◁ m) ≫ σc = (α_ _ _ _).inv ≫ (σc ▷ R.w A) ≫ (α_ _ _ _).hom ≫ (R.w A ◁ σc) ≫ (α_ _ _ _).inv ≫
      (m ▷ R.w Ll))
    (hunit : (ρ_ _).inv ≫ (R.w Ll ◁ un) ≫ σc = (λ_ _).inv ≫ (un ▷ R.w Ll))
    (hu₁ : σc ≫ d.adjoint σc = 𝟙 _) (hu₂ : d.adjoint σc ≫ σc = 𝟙 _) : SwapLaws s μ η := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : R.G (comp (tensor (id Ll) μ) s) = R.G (comp (adj (assoc Ll A A)) (comp (tensor s (id A))
        (comp (assoc A Ll A) (comp (tensor (id A) s) (comp (adj (assoc A A Ll)) (tensor μ (id Ll))))))) := by
      simp only [G_comp, G_tensor, G_id, G_adj, G_assoc, hGs, hGμ, d.adjoint_comp, R.e_unitary, adjoint_e_inv,
        d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator]
      simp
      rw [reassoc_of% hnat]
    exact congrArg Subtype.val (Palette.reading_G_injective R key)
  · have key : R.G (comp (adj (unitR Ll)) (comp (tensor (id Ll) η) s)) =
        R.G (comp (adj (unitL Ll)) (tensor η (id Ll))) := by
      simp only [G_comp, G_tensor, G_id, G_adj, G_unitL, G_unitR, hGs, hGη, d.adjoint_comp, R.e_unitary,
        R.e₀_unitary, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_rightUnitor,
        d.adjoint_leftUnitor]
      simp
      rw [reassoc_of% hunit]
    exact congrArg Subtype.val (Palette.reading_G_injective R key)
  · have key : R.G (comp s (adj s)) = R.G (id (.tensor Ll A)) := by
      simp only [G_comp, G_adj, G_id, hGs, d.adjoint_comp, R.e_unitary, adjoint_e_inv]
      simp [reassoc_of% hu₁]
    exact congrArg Subtype.val (Palette.reading_G_injective R key)
  · have key : R.G (comp (adj s) s) = R.G (id (.tensor A Ll)) := by
      simp only [G_comp, G_adj, G_id, hGs, d.adjoint_comp, R.e_unitary, adjoint_e_inv]
      simp [reassoc_of% hu₂]
    exact congrArg Subtype.val (Palette.reading_G_injective R key)

end Laws

end SymPlGH.Evaluation.Ordinary.TypedRecord
