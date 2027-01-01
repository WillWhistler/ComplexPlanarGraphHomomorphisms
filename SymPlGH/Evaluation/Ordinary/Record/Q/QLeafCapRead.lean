module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLeafCap
public import SymPlGH.Evaluation.Ordinary.Record.Q.QReadCalc

/-!
# The leaf law through the cap from the readings

See Lemmas 17.19 and 17.27.

A generated map is determined by its reading. So a coupon from two letters to none whose reading is the reading of a
coupon of the same kind after the endpoint of a coupon from two letters to one at a point (`k ∘ ((ρ⁻¹ ≫ (1 ◁ e) ≫ f) ⊗
1)`) factors in the palette as that coupon after the endpoint beside the identity (`leaf_factor_of_read`), and the
leaf law through the cap holds for it on every fibre (`leaf_cap_of_read`).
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

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- **A coupon reading as a cap after an endpoint factors as the cap after the endpoint beside the identity.** -/
theorem leaf_factor_of_read [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Z : Word L} {x y z a : Fin n}
    (g : F.homSpan (ofList σ [x, y]) Z) (κ : F.homSpan (ofList σ [z, y]) Z)
    (Fd : F.homSpan (ofList σ [x, a]) (ofList σ [z])) (η : F.homSpan .empty (ofList σ [a]))
    (lg : Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w Z)
    (k : Rd.w (.letter (σ z)) ⊗ Rd.w (.letter (σ y)) ⟶ Rd.w Z)
    (f : Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ z))) (e : 𝟙_ Q ⟶ Rd.w (.letter (σ a)))
    (hg : Rd.G g = (wordTwo Rd σ [x, y] x y rfl).hom ≫ lg)
    (hκ : Rd.G κ = (wordTwo Rd σ [z, y] z y rfl).hom ≫ k)
    (hF : Rd.G Fd = (wordTwo Rd σ [x, a] x a rfl).hom ≫ f ≫ (wordOne Rd σ [z] z rfl).inv)
    (hη : Rd.G η = Rd.e₀.hom ≫ e ≫ (wordOne Rd σ [a] a rfl).inv)
    (hl : lg = (((ρ_ _).inv ≫ (_ ◁ e) ≫ f) ▷ _) ≫ k) :
    g.1 = κ.1 * (RegularFibre.kronRest σ (RegularFibre.endPt σ Fd η) [y]).1 := by
  refine eq_comp_of_read Rd g _ κ ?_
  have hE : Rd.G (RegularFibre.endPt σ Fd η) = (ρ_ _).inv ≫ (_ ◁ e) ≫ f := by
    refine (Rd.G_comp (qcomp (qcomp (RegularFibre.unitRInv (.letter (σ x)))
      (RegularFibre.pointBeside (.letter (σ x)) η)) Fd) (RegularFibre.unitRMap (.letter (σ z)))).trans ?_
    rw [Rd.G_comp, Rd.G_comp, G_unitRInv]
    erw [G_oneKron, hF, hη, Rd.G_unitR]
    simp only [wordOne, wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
    have h' : (Rd.w (.letter (σ x)) ◁ (ρ_ (Rd.w (.letter (σ a)))).inv) ≫ (_ ◁ _ ◁ Rd.e₀.inv) ≫
        (_ ◁ _ ◁ Rd.e₀.hom) ≫ (_ ◁ (ρ_ _).hom) ≫ f = f := by
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
      simp
    rw [h']
  erw [G_kronOne, hE, hκ, hg, hl]
  simp only [wordTwo, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc]

end SymPlGH.Evaluation.Ordinary.TypedRecord
