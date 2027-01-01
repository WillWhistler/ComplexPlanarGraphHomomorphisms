module

public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutLift

/-!
# A fermion moving every label has no points

See Lemmas 17.16 and 17.27.

Let a fermion `f` move every label `ℓ` to the label `flip ℓ` (`FermionMove`). For a point `g : 𝟙 → f` and a label
object `X`, the map `ρ⁻¹ (X ◁ g) w_ℓ : X → flip ℓ` is an arrow between distinct labels, so it vanishes, and `X ◁ g = 0`.
The unit resolves into labels, `Σ v_i† v_i = 1`, and the interchange law gives
`1 ◁ g = Σ (v_i† ▷ 1) (X_i ◁ g) (v_i ▷ f) = 0`; hence `g = 0` (`FermionMove.point_eq_zero`). Under the dagger there
is no arrow back either (`FermionMove.copoint_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Ordinary (flipLabel)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

namespace FermionMove

include Mv in
/-- **A label whiskers a point of the fermion to zero.** -/
theorem whiskerLeft_point_eq_zero (ℓ : J₀ × Bool) (g : 𝟙_ Q ⟶ f) : P.obj ℓ ◁ g = 0 := by
  have hne : ℓ ≠ flipLabel ℓ := by
    obtain ⟨c, s⟩ := ℓ
    intro h
    have := congrArg Prod.snd h
    cases s <;> simp at this
  have h0 := P.off hne ((ρ_ (P.obj ℓ)).inv ≫ (P.obj ℓ ◁ g) ≫ (Mv.w ℓ).hom)
  calc P.obj ℓ ◁ g = (ρ_ (P.obj ℓ)).hom ≫ ((ρ_ (P.obj ℓ)).inv ≫ (P.obj ℓ ◁ g) ≫ (Mv.w ℓ).hom) ≫ (Mv.w ℓ).inv := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

include Mv in
/-- **A fermion moving every label has no points** (Lemma 17.16). -/
theorem point_eq_zero (g : 𝟙_ Q ⟶ f) : g = 0 := by
  obtain ⟨n, l, w, -, hsum⟩ := P.resolve (𝟙_ Q)
  have hw : 𝟙_ Q ◁ g = 0 := by
    calc 𝟙_ Q ◁ g = ((∑ i, d.adjoint (w i) ≫ w i) ▷ 𝟙_ Q) ≫ (𝟙_ Q ◁ g) := by
          rw [hsum, id_whiskerRight, Category.id_comp]
      _ = ∑ i, (d.adjoint (w i) ▷ 𝟙_ Q) ≫ (P.obj (l i) ◁ g) ≫ (w i ▷ f) := by
          rw [sum_whiskerRight, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [comp_whiskerRight, Category.assoc, whisker_exchange]
      _ = 0 := Finset.sum_eq_zero fun i _ => by
          rw [whiskerLeft_point_eq_zero Mv, Limits.zero_comp, Limits.comp_zero]
  calc g = (λ_ (𝟙_ Q)).inv ≫ (𝟙_ Q ◁ g) ≫ (λ_ f).hom := by
        rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = 0 := by rw [hw, Limits.zero_comp, Limits.comp_zero]

include Mv in
/-- **There is no arrow from a fermion moving every label to the unit.** -/
theorem copoint_eq_zero (g : f ⟶ 𝟙_ Q) : g = 0 :=
  eq_zero_of_adjoint_pointFree d (point_eq_zero Mv) g

end FermionMove

end SymPlGH.Evaluation.Symmetric
