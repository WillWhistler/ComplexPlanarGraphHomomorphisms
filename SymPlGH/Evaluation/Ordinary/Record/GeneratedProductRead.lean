module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsBend
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct
public import SymPlGH.Evaluation.Ordinary.ReadingProductLaws

/-!
# The readings of the generated product and unit of coupons on words of one letter

Lemmas 17.27 and 17.16 (the
restricted COPY product of `N`).

A coupon on the words `[x]`, `[x, x]` reading as the adjoint of a morphism `m`, through the readings of the words of
one and two letters, gives a generated product on the letter (`genMul`) reading as `m` (`G_genMul`); a coupon on the
words `[]`, `[x]` reading as a point `u` gives a generated unit (`genUnit`) reading as `u` (`G_genUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- The reading of the one-letter coupon is the one-letter word isomorphism. -/
theorem G_oneRead (x : Fin n) : Rd.G (oneRead σ x) = (wordOne Rd σ [x] x rfl).hom := by
  rw [oneRead, Rd.G_unitR]
  simp only [wordOne, Iso.trans_hom, whiskerLeftIso_hom]

/-- The adjoint of the inverse two-letter word isomorphism is the isomorphism. -/
theorem adjoint_wordTwo_inv (x y : Fin n) :
    d.adjoint (wordTwo Rd σ [x, y] x y rfl).inv = (wordTwo Rd σ [x, y] x y rfl).hom := by
  have h : d.adjoint (wordTwo Rd σ [x, y] x y rfl).hom = (wordTwo Rd σ [x, y] x y rfl).inv := by
    simp only [wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp,
      d.adjoint_whiskerLeft, Rd.e_unitary]
    erw [adjoint_wordOne_hom]
  rw [← h, d.adjoint_adjoint]

/-- **The generated product reads as `m`** when the coupon reads as the adjoint of `m`. -/
theorem G_genMul (w₁ w₂ : List (Fin n)) (x : Fin n) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (m : Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (hc : Rd.G c = (wordOne Rd σ w₁ x hw₁).hom ≫ d.adjoint m ≫ (wordTwo Rd σ w₂ x x hw₂).inv) :
    Rd.G (genMul σ w₁ w₂ x hw₁ hw₂ c) = (Rd.e _ _).hom ≫ m := by
  subst hw₁ hw₂
  have h1 := Rd.G_comp (⟨(1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ x).1ᴴ,
      F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ x).2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ x))) (ofList σ [x, x])) ⟨c.1ᴴ, F.adjoint_mem c.2⟩
  have h2 := Rd.G_comp (⟨c.1ᴴ * ((1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ x).1ᴴ),
      F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ x).2)) (F.adjoint_mem c.2)⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.letter (σ x))) (ofList σ [x])) (oneRead σ x)
  have ht := Rd.G_tensor (⟨1, F.one_mem _⟩ : F.homSpan (.letter (σ x)) (.letter (σ x)))
    (⟨(oneRead σ x).1ᴴ, F.adjoint_mem (oneRead σ x).2⟩ : F.homSpan (.letter (σ x)) (ofList σ [x]))
  have ha := Rd.G_adjoint c
  have hr := Rd.G_adjoint (oneRead σ x)
  rw [Rd.G_one, hr, G_oneRead, adjoint_wordOne_hom] at ht
  rw [hc, d.adjoint_comp, d.adjoint_comp, adjoint_wordTwo_inv, d.adjoint_adjoint, adjoint_wordOne_hom] at ha
  change Rd.G ⟨_, _⟩ = _
  erw [h2, h1, ht, ha, G_oneRead]
  simp only [wordTwo, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The generated unit reads as `u`** when the coupon reads as `u`. -/
theorem G_genUnit (w₀ w₁ : List (Fin n)) (x : Fin n) (hw₀ : w₀ = []) (hw₁ : w₁ = [x])
    (c : F.homSpan (ofList σ w₀) (ofList σ w₁)) (un : 𝟙_ Q ⟶ Rd.w (.letter (σ x)))
    (hc : Rd.G c = (wordZero Rd σ w₀ hw₀).hom ≫ un ≫ (wordOne Rd σ w₁ x hw₁).inv) :
    Rd.G (genUnit σ w₀ w₁ x hw₀ hw₁ c) = Rd.e₀.hom ≫ un := by
  subst hw₀ hw₁
  change Rd.G ⟨_, _⟩ = _
  erw [Rd.G_comp c (oneRead σ x), hc, G_oneRead]
  simp only [wordZero, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord
