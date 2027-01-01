module

public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers

/-!
# The parity of the unitary super fibre is the parity projection

Theorem 13.32: signed coordinates assign to each wire the orthogonal sum of an even and an odd part. For a symmetric
setting `S` (the hypotheses of Theorem 13.32) and a generator whose powers reach every scalar simple, the unitary
super fibre can be chosen so that its parity is read from the parity projection of `S`: the odd part of each wire
is the range of `S.parity`, the even part that of `S.plus` (`exists_unitarySuperFibre_of_setting`). In particular a
wire of parity zero is even and a wire with no positive part is odd.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open scoped Matrix Kronecker TensorProduct

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RightRigidCategory C] [IsIdempotentComplete C]

/-- **The unitary super fibre reading the parity projection** (Theorem 13.32): for a symmetric setting `S` and a
generator `V0` with a nonzero arrow from every scalar simple into one of its powers, there is a unitary super fibre
whose parity is `1 - 2 S.parity`, read in coordinates; so `S.parity` is read as `(1 - γ)/2` and `S.plus` as
`(1 + γ)/2`. -/
theorem exists_unitarySuperFibre_of_setting {d : MonoidalDagger C} (S : SymmetricSetting d)
    (fin : SymPlGH.HasFinDimHom C) (V0 : C) (hgen : SimpleRetracts V0) :
    ∃ ω : UnitarySuperFibre C d,
      (∀ X : C, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • S.parity X)) ∧
      (∀ (X : C) (P : ConjugatePair d X), P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) := by
  obtain ⟨P, hP⟩ := S.exists_exchanged V0
  let V : Bool → C := fun b => cond b V0 P.dual
  have hex : P.s ≫ (S.changedBraiding V0 P.dual).hom = P.r := by
    rw [← hP, Category.assoc, S.changed_symmetry, Category.comp_id]
  obtain ⟨ω, hβ⟩ := exists_wordReading S.changedSymmetric d S.changed_unitary S.unit S.rows
    (fun X Y => fin X Y) V P.r P.s (conjugateCups_of_pair P) hex
  have frames : ∀ Y : C, WordFrame d V Y := fun Y =>
    Classical.choice (exists_frame_of_powers V S.rows S.fin S.ranges hgen Y)
  let c := coordOf ω frames
  have hc : c (𝟙_ C) = unitCoord ω := coordOf_unit ω frames
  have h1 : (c (𝟙_ C)).m = 1 := by
    change (coordOf ω frames (𝟙_ C)).m = 1
    rw [coordOf_unit]
    rfl
  have hγ : ∀ X : C, S.parity X = 0 → gamma S c X = 1 := by
    intro X hX
    rw [gamma, gradeArrow, hX, smul_zero, sub_zero, cmap_id]
  refine ⟨{
    n := fun Y => (c Y).m
    γ := gamma S c
    map := cmap c
    J := Jmat c
    involution := gamma_sq S c
    selfAdjoint := gamma_adjoint S c
    injective := @fun _ _ => cmap_injective c
    map_id := cmap_id c
    map_comp := cmap_comp c
    map_adjoint := cmap_adjoint c
    even := gamma_even S c
    j_unitary := j_unitary c
    J_even := j_gamma S c
    j_natural := j_natural c
    J_assoc := J_assoc c
    unit_dim := h1
    unit_even := gamma_unit S c
    J_unitLeft := J_unitLeft c hc h1
    j_unitRight := j_unitRight c hc h1
    braiding := cmap_braiding S hβ c
    positiveBends := positive_bends S hβ c hc h1 }, fun X => rfl, ?_⟩
  intro X Q hQ
  exact hγ X (S.parity_eq_zero_of_exchanged Q hQ)

/-- **The parity projection is read as `(1 - γ)/2`.** -/
theorem UnitarySuperFibre.map_parity {d : MonoidalDagger C} (S : SymmetricSetting d) (ω : UnitarySuperFibre C d)
    (hω : ∀ X : C, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • S.parity X)) (X : C) :
    ω.map (S.parity X) = (1 / 2 : ℂ) • (1 - ω.γ X) := by
  rw [hω, map_sub, map_smul, ω.map_id, sub_sub_cancel, smul_smul]
  norm_num

/-- **The plus projection is read as `(1 + γ)/2`.** -/
theorem UnitarySuperFibre.map_plus {d : MonoidalDagger C} (S : SymmetricSetting d) (ω : UnitarySuperFibre C d)
    (hω : ∀ X : C, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • S.parity X)) (X : C) :
    ω.map (S.plus X) = (1 / 2 : ℂ) • (1 + ω.γ X) := by
  rw [SymmetricSetting.plus, map_sub, ω.map_id, UnitarySuperFibre.map_parity S ω hω, smul_sub, smul_add]
  module

/-- **A wire of parity zero is even.** -/
theorem UnitarySuperFibre.gamma_of_parity_zero {d : MonoidalDagger C} (S : SymmetricSetting d)
    (ω : UnitarySuperFibre C d) (hω : ∀ X : C, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • S.parity X)) {X : C}
    (h : S.parity X = 0) : ω.γ X = 1 := by
  rw [hω, h, smul_zero, sub_zero, ω.map_id]

/-- **A wire with no positive part is odd.** -/
theorem UnitarySuperFibre.gamma_of_plus_zero {d : MonoidalDagger C} (S : SymmetricSetting d)
    (ω : UnitarySuperFibre C d) (hω : ∀ X : C, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • S.parity X)) {X : C}
    (h : S.plus X = 0) : ω.γ X = -1 := by
  have e : S.parity X = 𝟙 X := by
    have := S.plus_add_parity X
    rw [h, zero_add] at this
    exact this
  rw [hω, e, map_sub, map_smul, ω.map_id]
  module

end SymPlGH.Tensor.Symmetry
