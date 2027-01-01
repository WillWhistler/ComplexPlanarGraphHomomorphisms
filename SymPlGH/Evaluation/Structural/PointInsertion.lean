module

public import SymPlGH.Evaluation.Structural.FusionTableCore

/-!
# Inserting a point on the right

See Lemma 17.15. In a monoidal category a
point `q : 1 → K` inserted on the right of an object commutes with every morphism
(`insertRight_natural`). For a self-dual strand, the mate of `(q ⊗ 1) R` for a reader
`R : K ⊗ V → V` is the bent reader of `R` read at `q` on the right (`pairMate_point`), so a
COPY sandwich of that mate is a map with its code leg on the right of the strand
(`sandwich_pairMate_point`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {K : C} (q : 𝟙_ C ⟶ K)

/-- The point inserted on the right. -/
def insertRight (A : C) : A ⟶ A ⊗ K := (ρ_ A).inv ≫ A ◁ q

/-- Inserting a point on the right is natural. -/
theorem insertRight_natural {A B : C} (g : A ⟶ B) :
    g ≫ insertRight q B = insertRight q A ≫ g ▷ K := by
  unfold insertRight
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  simp only [Category.assoc]

variable {V : C} [ExactPairing V V]

/-- The bent reader of `R : K ⊗ V → V`: the reader bent by the cup and cap, with its code leg on
the right of the strand. -/
def bentReaderOf (R : K ⊗ V ⟶ V) : V ⊗ K ⟶ V :=
  (ρ_ (V ⊗ K)).inv ≫ (V ⊗ K) ◁ η_ V V ≫ (α_ V K (V ⊗ V)).hom ≫ V ◁ (α_ K V V).inv ≫
    V ◁ (R ▷ V) ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ (λ_ V).hom

/-- **The mate of a reading at a point** is the bent reader read at the point on the right. -/
theorem pairMate_point (R : K ⊗ V ⟶ V) :
    pairMate ((λ_ V).inv ≫ q ▷ V ≫ R) = insertRight q V ≫ bentReaderOf R := by
  have key : (ρ_ V).inv ≫ V ◁ η_ V V ≫ V ◁ (((λ_ V).inv ≫ q ▷ V) ▷ V) =
      insertRight q V ≫ (ρ_ (V ⊗ K)).inv ≫ (V ⊗ K) ◁ η_ V V ≫ (α_ V K (V ⊗ V)).hom ≫
        V ◁ (α_ K V V).inv := by
    have h1 : (λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ η_ V V) = (λ_ (𝟙_ C)).inv ≫ q ▷ 𝟙_ C ≫ K ◁ η_ V V := by
      rw [MonoidalCategory.tensorHom_def]
    have h2 : (λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ η_ V V) =
        (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ V V ≫ q ▷ (V ⊗ V) := by
      rw [MonoidalCategory.tensorHom_def']
    have lhs : (ρ_ V).inv ≫ V ◁ η_ V V ≫ V ◁ (((λ_ V).inv ≫ q ▷ V) ▷ V) =
        (ρ_ V).inv ≫ V ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ V V ≫ q ▷ (V ⊗ V)) ≫ V ◁ (α_ K V V).inv := by
      monoidal
    have rhs : insertRight q V ≫ (ρ_ (V ⊗ K)).inv ≫ (V ⊗ K) ◁ η_ V V ≫ (α_ V K (V ⊗ V)).hom ≫
        V ◁ (α_ K V V).inv =
        (ρ_ V).inv ≫ V ◁ ((λ_ (𝟙_ C)).inv ≫ q ▷ 𝟙_ C ≫ K ◁ η_ V V) ≫ V ◁ (α_ K V V).inv := by
      unfold insertRight
      monoidal
    rw [lhs, rhs, ← h1, ← h2]
  have key2 := congrArg (· ≫ V ◁ (R ▷ V) ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ (λ_ V).hom) key
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at key2
  unfold pairMate bentReaderOf
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact key2

/-- A COPY sandwich of the mate of a reading at a point has its code leg on the right. -/
theorem sandwich_pairMate_point (R : K ⊗ V ⟶ V) (Δ : V ⟶ V ⊗ V) (Δ' : V ⊗ V ⟶ V) :
    Δ ≫ V ◁ pairMate ((λ_ V).inv ≫ q ▷ V ≫ R) ≫ Δ' =
      insertRight q V ≫ ((Δ ▷ K) ≫ (α_ V V K).hom ≫ V ◁ bentReaderOf R ≫ Δ') := by
  have hΔ : Δ ≫ V ◁ insertRight q V = insertRight q V ≫ (Δ ▷ K) ≫ (α_ V V K).hom := by
    rw [show V ◁ insertRight q V = insertRight q (V ⊗ V) ≫ (α_ V V K).hom by
      unfold insertRight; monoidal]
    rw [← Category.assoc, insertRight_natural, Category.assoc]
  rw [pairMate_point, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc Δ, hΔ]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Symmetric
