module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPassRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The module laws of a cup of a word of two letters at a generated reading

The pair of mutually dual fibre bases is identified by the standard pairing, and the bends
carry the units of their first leg to the transposed units of their second (Lemmas 17.20 and 17.27).

A cup of a word of two letters whose state slides the left action on its first leg to the right action on its last
is central for the strand (`bendOuter_of_read`); one whose adjoint state is balanced between the right action on its
first leg and the left action on its last is balanced in the middle (`bendMid_of_read`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F)

/-- The inverse left unitor of a word reads as the inverse left unitor between the comparisons. -/
theorem G_unitLInv (X : Word L) :
    Rd.G (RegularFibre.unitLInv (F := F) X) = (λ_ (Rd.w X)).inv ≫ (Rd.e₀.inv ▷ Rd.w X) ≫ (Rd.e .empty X).inv := by
  have h := Rd.G_adjoint (⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ :
    F.homSpan (.tensor .empty X) X)
  refine h.trans ?_
  rw [Rd.G_unitL]
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, Rd.e_unitary, Rd.e₀_unitary,
    Category.assoc]

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A central cup moved through the reading of the word of its last leg.** -/
theorem bendOuter_word {n y x Ux V T : C} (Ex : Ux ≅ x ⊗ V) (z : V ≅ 𝟙_ C) (ly : n ⊗ y ⟶ y) (rx : x ⊗ n ⟶ x)
    (c : 𝟙_ C ⟶ y ⊗ x)
    (hm : (λ_ _).inv ≫ (c ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ rx) = (ρ_ _).inv ≫ (n ◁ c) ≫ (α_ _ _ _).inv ≫ (ly ▷ x))
    (t : y ⊗ Ux ⟶ T) :
    (ρ_ n).inv ≫ (n ◁ c) ≫ (n ◁ y ◁ (ρ_ x).inv) ≫ (n ◁ y ◁ x ◁ z.inv) ≫ (n ◁ y ◁ Ex.inv) ≫ (α_ n y Ux).inv ≫
        (ly ▷ Ux) ≫ t =
      (λ_ n).inv ≫ (c ▷ n) ≫ ((y ◁ (ρ_ x).inv) ▷ n) ≫ ((y ◁ x ◁ z.inv) ▷ n) ≫ ((y ◁ Ex.inv) ▷ n) ≫
        (α_ y Ux n).hom ≫ (y ◁ Ex.hom ▷ n) ≫ (y ◁ (x ◁ z.hom) ▷ n) ≫ (y ◁ (ρ_ x).hom ▷ n) ≫ (y ◁ rx) ≫
          (y ◁ (ρ_ x).inv) ≫ (y ◁ x ◁ z.inv) ≫ (y ◁ Ex.inv) ≫ t := by
  have hG : ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv) ≫ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom) = 𝟙 x := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  have hB : (((y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ▷ n) ≫ (α_ y Ux n).hom ≫
      (y ◁ ((Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom) ▷ n))) = (α_ y x n).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hG,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hX : (n ◁ y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ≫ (α_ n y Ux).inv ≫ (ly ▷ Ux) =
      (α_ n y x).inv ≫ (ly ▷ x) ≫ (y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  calc _ = (ρ_ n).inv ≫ (n ◁ c) ≫ ((n ◁ y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ≫ (α_ n y Ux).inv ≫
        (ly ▷ Ux)) ≫ t := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((λ_ n).inv ≫ (c ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ rx)) ≫
        (y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ≫ t := by
        rw [hX, hm]
        simp only [Category.assoc]
    _ = (λ_ n).inv ≫ (c ▷ n) ≫ (((y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ▷ n) ≫ (α_ y Ux n).hom ≫
        (y ◁ ((Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom) ▷ n))) ≫ (y ◁ rx) ≫
          (y ◁ ((ρ_ x).inv ≫ (x ◁ z.inv) ≫ Ex.inv)) ≫ t := by
        rw [hB]
        simp only [Category.assoc]
    _ = _ := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A balanced cap moved through the reading of the word of its last leg.** -/
theorem bendMid_word {n y x Ux V T : C} (Ex : Ux ≅ x ⊗ V) (z : V ≅ 𝟙_ C) (lx : n ⊗ x ⟶ x) (ry : y ⊗ n ⟶ y)
    (e : y ⊗ x ⟶ 𝟙_ C) (hm : (α_ _ _ _).inv ≫ (ry ▷ x) ≫ e = (y ◁ lx) ≫ e) (t : 𝟙_ C ⟶ T) :
    (α_ y n Ux).inv ≫ (ry ▷ Ux) ≫ (y ◁ Ex.hom) ≫ (y ◁ x ◁ z.hom) ≫ (y ◁ (ρ_ x).hom) ≫ e ≫ t =
      (y ◁ n ◁ Ex.hom) ≫ (y ◁ (α_ n x V).inv) ≫ (y ◁ lx ▷ V) ≫ (y ◁ x ◁ z.hom) ≫ (y ◁ (ρ_ x).hom) ≫ e ≫ t := by
  have e1 : (n ◁ Ex.hom) ≫ (α_ n x V).inv ≫ (lx ▷ V) ≫ (x ◁ z.hom) ≫ (ρ_ x).hom =
      (n ◁ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom)) ≫ lx := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  have hX : (α_ y n Ux).inv ≫ (ry ▷ Ux) ≫ (y ◁ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom)) =
      (y ◁ n ◁ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom)) ≫ (α_ y n x).inv ≫ (ry ▷ x) := by
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]
  calc _ = ((α_ y n Ux).inv ≫ (ry ▷ Ux) ≫ (y ◁ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom))) ≫ e ≫ t := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (y ◁ ((n ◁ (Ex.hom ≫ (x ◁ z.hom) ≫ (ρ_ x).hom)) ≫ lx)) ≫ e ≫ t := by
        rw [hX]
        simp only [Category.assoc]
        rw [reassoc_of% hm, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
        rw [← e1]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Coherence

section Coupon02

variable {n : ℕ} (σ : Fin n → L)

/-- **A cup of a word of two letters is central for the strand** when its state slides the left action on its first
leg to the right action on its last. -/
theorem bendOuter_of_read {N : Word L} (y x : Fin n) (ω : F.homSpan .empty (ofList σ [y, x]))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (ly : Rd.w N ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (rx : Rd.w (.letter (σ x)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ x)))
    (c : 𝟙_ Q ⟶ Rd.w (.letter (σ y)) ⊗ Rd.w (.letter (σ x)))
    (hy : Rd.G (actL y) = (Rd.e _ _).hom ≫ ly) (hx : Rd.G (actR x) = (Rd.e _ _).hom ≫ rx)
    (hω : Rd.e₀.inv ≫ Rd.G ω ≫ (Rd.e _ _).hom = c ≫ (_ ◁ (oneWordIso Rd _).inv))
    (hm : (λ_ _).inv ≫ (c ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ rx) = (ρ_ _).inv ≫ (_ ◁ c) ≫ (α_ _ _ _).inv ≫ (ly ▷ _)) :
    (RegularFibre.headActW σ actL [y, x]).1 * (((1 : Mat F.dim N N) ⊗ₖ ω.1 :
        Mat F.dim (.tensor N .empty) (.tensor N (ofList σ [y, x]))) *
          ((RegularFibre.unitRInv N).1 : Mat F.dim N (.tensor N .empty))) =
      (RegularFibre.tailActW σ actR [y, x]).1 * ((ω.1 ⊗ₖ (1 : Mat F.dim N N) :
        Mat F.dim (.tensor .empty N) (.tensor (ofList σ [y, x]) N)) *
          ((RegularFibre.unitLInv N).1 : Mat F.dim N (.tensor .empty N))) := by
  have hG : Rd.G ω = Rd.e₀.hom ≫ c ≫ (_ ◁ (oneWordIso Rd _).inv) ≫ (Rd.e _ _).inv := by
    rw [← reassoc_of% hω]
    simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have key : Rd.G (⟨_, F.comp_mem (F.comp_mem (RegularFibre.unitRInv (F := F) N).2
        (F.tensor_mem (F.one_mem N) ω.2)) (RegularFibre.headActW σ actL [y, x]).2⟩ :
        F.homSpan N (ofList σ [y, x])) =
      Rd.G ⟨_, F.comp_mem (F.comp_mem (RegularFibre.unitLInv (F := F) N).2 (F.tensor_mem ω.2 (F.one_mem N)))
        (RegularFibre.tailActW σ actR [y, x]).2⟩ := by
    have h1 := Rd.G_comp (RegularFibre.unitRInv (F := F) N) ⟨_, F.tensor_mem (F.one_mem N) ω.2⟩
    have h2 := Rd.G_comp (⟨_, F.comp_mem (RegularFibre.unitRInv (F := F) N).2 (F.tensor_mem (F.one_mem N) ω.2)⟩ :
      F.homSpan N (.tensor N (ofList σ [y, x]))) (RegularFibre.headActW σ actL [y, x])
    have h3 := Rd.G_comp (RegularFibre.unitLInv (F := F) N) ⟨_, F.tensor_mem ω.2 (F.one_mem N)⟩
    have h4 := Rd.G_comp (⟨_, F.comp_mem (RegularFibre.unitLInv (F := F) N).2 (F.tensor_mem ω.2 (F.one_mem N))⟩ :
      F.homSpan N (.tensor (ofList σ [y, x]) N)) (RegularFibre.tailActW σ actR [y, x])
    rw [h2, h1, h4, h3, G_oneKron, G_kronOne, G_unitRInv, G_unitLInv]
    erw [G_headAct, G_tailCons, G_tailOne]
    rw [hG, hy, hx]
    simp only [ofList, oneWordIso, Iso.trans_inv, whiskerLeftIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact bendOuter_word (Rd.e (.letter (σ x)) .empty) Rd.e₀ ly rx c hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

/-- **A cup of a word of two letters is balanced in the middle** when its adjoint state is balanced between the right
action on its first leg and the left action on its last. -/
theorem bendMid_of_read {N : Word L} (y x : Fin n) (ω : F.homSpan .empty (ofList σ [y, x]))
    (actL : ∀ w : Fin n, F.homSpan (.tensor N (.letter (σ w))) (.letter (σ w)))
    (actR : ∀ w : Fin n, F.homSpan (.tensor (.letter (σ w)) N) (.letter (σ w)))
    (lx : Rd.w N ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (ry : Rd.w (.letter (σ y)) ⊗ Rd.w N ⟶ Rd.w (.letter (σ y)))
    (c : 𝟙_ Q ⟶ Rd.w (.letter (σ y)) ⊗ Rd.w (.letter (σ x)))
    (hx : Rd.G (actL x) = (Rd.e _ _).hom ≫ lx) (hy : Rd.G (actR y) = (Rd.e _ _).hom ≫ ry)
    (hω : Rd.e₀.inv ≫ Rd.G ω ≫ (Rd.e _ _).hom = c ≫ (_ ◁ (oneWordIso Rd _).inv))
    (hm : (α_ _ _ _).inv ≫ (ry ▷ _) ≫ d.adjoint c = (_ ◁ lx) ≫ d.adjoint c) :
    ω.1ᴴ * (RegularFibre.balR σ actR [y, x]).1 = ω.1ᴴ * (RegularFibre.balL σ actL [y, x]).1 := by
  have hG : Rd.G ω = Rd.e₀.hom ≫ c ≫ (_ ◁ (oneWordIso Rd _).inv) ≫ (Rd.e _ _).inv := by
    rw [← reassoc_of% hω]
    simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have key : Rd.G (⟨_, F.comp_mem (RegularFibre.balR σ actR [y, x]).2 (F.adjoint_mem ω.2)⟩ :
        F.homSpan (RegularFibre.insWord σ N [y, x]) .empty) =
      Rd.G ⟨_, F.comp_mem (RegularFibre.balL σ actL [y, x]).2 (F.adjoint_mem ω.2)⟩ := by
    rw [Rd.G_comp (RegularFibre.balR σ actR [y, x]) ⟨_, F.adjoint_mem ω.2⟩,
      Rd.G_comp (RegularFibre.balL σ actL [y, x]) ⟨_, F.adjoint_mem ω.2⟩, Rd.G_adjoint, G_balRCons]
    erw [G_oneKron, G_headAct]
    rw [hG, hx, hy]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, Rd.e₀_unitary, adjoint_e_inv', oneWordIso, Iso.trans_inv,
      whiskerLeftIso_inv, adjoint_e₀_inv', adjoint_rhoInv]
    simp only [ofList, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    repeat erw [Category.assoc]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 2
    exact bendMid_word (Rd.e (.letter (σ x)) .empty) Rd.e₀ lx ry (d.adjoint c) hm _
  exact congrArg Subtype.val (Palette.reading_G_injective Rd key)

end Coupon02

end SymPlGH.Evaluation.Ordinary.TypedRecord
