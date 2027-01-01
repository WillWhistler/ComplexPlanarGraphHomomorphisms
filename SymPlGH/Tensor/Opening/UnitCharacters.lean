module

public import SymPlGH.Tensor.Opening.Character
public import SymPlGH.Core.MonoidalUnitDaggerAlgebra
public import SymPlGH.Literature.CompactOpeningExpectState
public import SymPlGH.Literature.CompactOpeningSquareBounds

/-!
# Characters of the scalar algebra of a monoidal dagger category

Lemma 13.33 at the unit of a monoidal dagger category. The
scalar algebra `End (𝟙_ C)` is commutative by interchange; its cone of
adjoint squares `f ≫ f†` (with `f` leaving the unit to *any* object) is closed
under products by sliding a scalar along `f`. If every scalar has a square
bound and the unit has a faithful row state, the characters nonnegative on
the squares separate the scalars (`unit_characters_separate`).

For the algebraic opening the hypotheses are supplied by
`CompactOpening.exists_openedSquareBound` (Lemma 13.33) and
`CompactOpening.expectRowState` (Section 13, the faithful expectation). No
completion is formed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger
open scoped ComplexOrder

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C]

local notation "U" => 𝟙_ C

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] in
/-- A scalar slides along any arrow out of the unit, where it acts on the
target by the left unitor. -/
theorem scalar_comp_slide (a : (U) ⟶ (U)) {Y : C} (g : (U) ⟶ Y) :
    a ≫ g = g ≫ (λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    unitors_inv_equal, unitors_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

variable (D : MonoidalDagger C)

/-- Whiskering a square on the right gives a square. -/
theorem whiskerRight_mem_squares {X : C} {a : X ⟶ X}
    (ha : a ∈ D.toComplexDagger.squares X) (W : C) :
    a ▷ W ∈ D.toComplexDagger.squares (X ⊗ W) := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨⟨Y, a⟩, rfl⟩ := ha
    simpa only [comp_whiskerRight, D.adjoint_whiskerRight] using
      D.toComplexDagger.square_mem (a ▷ W)
  | zero =>
    rw [MonoidalPreadditive.zero_whiskerRight]
    exact (D.toComplexDagger.squares (X ⊗ W)).zero_mem
  | add a b _ _ ha hb =>
    rw [MonoidalPreadditive.add_whiskerRight]
    exact (D.toComplexDagger.squares (X ⊗ W)).add_mem ha hb

/-- The adjoint squares at the unit are closed under composition. -/
theorem comp_mem_squares_unit {a b : (U) ⟶ (U)}
    (ha : a ∈ D.toComplexDagger.squares (U)) (hb : b ∈ D.toComplexDagger.squares (U)) :
    a ≫ b ∈ D.toComplexDagger.squares (U) := by
  induction hb using AddSubmonoid.closure_induction with
  | mem b hb =>
    obtain ⟨⟨Y, g⟩, rfl⟩ := hb
    have hY : (λ_ Y).inv ≫ (a ▷ Y) ≫ D.adjoint (λ_ Y).inv ∈
        D.toComplexDagger.squares Y :=
      D.toComplexDagger.comp_adjoint_mem_squares _ (whiskerRight_mem_squares D ha Y)
    have hlam : D.adjoint (λ_ Y).inv = (λ_ Y).hom := by
      rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
    rw [hlam] at hY
    have := D.toComplexDagger.comp_adjoint_mem_squares g hY
    show a ≫ g ≫ D.adjoint g ∈ _
    rw [← Category.assoc, scalar_comp_slide a g]
    simpa only [Category.assoc] using this
  | zero =>
    rw [Limits.comp_zero]
    exact (D.toComplexDagger.squares (U)).zero_mem
  | add b c _ _ hb hc =>
    rw [Preadditive.comp_add]
    exact (D.toComplexDagger.squares (U)).add_mem hb hc

attribute [local instance] MonoidalUnit.scalarCommRing MonoidalUnit.scalarAlgebra

omit [MonoidalPreadditive C] in
/-- The unit dagger makes the scalar algebra a complex star module. -/
theorem unit_starModule :
    letI := MonoidalUnit.scalarStarRing D
    StarModule ℂ (End (U)) := by
  let := MonoidalUnit.scalarStarRing D
  exact ⟨fun r a => End.ext (by
    change D.adjoint (r • a.asHom) = star r • D.adjoint a.asHom
    rw [map_smulₛₗ, starRingEnd_apply])⟩

/-- The cone of adjoint squares at the unit, given square bounds for all
scalars. -/
def unitSquareCone (bounds : ∀ f : (U) ⟶ (U), ∃ r : ℝ, D.toComplexDagger.SquareBound f r) :
    @SquareCone (End (U)) MonoidalUnit.scalarCommRing (MonoidalUnit.scalarStarRing D)
      MonoidalUnit.scalarAlgebra :=
  let := MonoidalUnit.scalarStarRing D
  { carrier := {a | a.asHom ∈ D.toComplexDagger.squares (U)}
    one_mem := by
      show 𝟙 (U) ∈ D.toComplexDagger.squares (U)
      simpa only [D.adjoint_id, Category.id_comp] using D.toComplexDagger.square_mem (𝟙 (U))
    add_mem := fun hp hq => (D.toComplexDagger.squares (U)).add_mem hp hq
    smul_mem := fun hr _ hp => D.toComplexDagger.smul_mem_squares hr hp
    mul_mem := fun hp hq => comp_mem_squares_unit D hq hp
    star_mul_self_mem := fun b => D.toComplexDagger.square_mem b.asHom
    bounded := fun b => by
      obtain ⟨r, -, hr⟩ := bounds b.asHom
      exact ⟨r, hr⟩ }

/-- The normalized state of a row state at the unit. -/
def rowStateFunctional (τ : D.toComplexDagger.RowState (U)) (a : End (U)) : ℂ :=
  τ.functional a.asHom / τ.functional (𝟙 (U))

omit [MonoidalPreadditive C] in
/-- The row functional is real on squares. -/
theorem row_square_im (τ : D.toComplexDagger.RowState (U)) {a : (U) ⟶ (U)}
    (ha : a ∈ D.toComplexDagger.squares (U)) : (τ.functional a).im = 0 := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨⟨Y, f⟩, rfl⟩ := ha
    exact τ.square_im_eq_zero f
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Complex.add_im, ha, hb, add_zero]

omit [MonoidalPreadditive C] in
/-- The row functional is positive and real at the unit. -/
theorem row_unit_pos (τ : D.toComplexDagger.RowState (U)) (hne : 𝟙 (U) ≠ 0) :
    0 < (τ.functional (𝟙 (U))).re ∧
      τ.functional (𝟙 (U)) = ((τ.functional (𝟙 (U))).re : ℂ) := by
  have h1 := τ.square_re_pos (𝟙 (U)) hne
  rw [D.adjoint_id, Category.id_comp] at h1
  have i1 : (τ.functional (𝟙 (U))).im = 0 := by
    simpa only [D.adjoint_id, Category.id_comp] using τ.square_im_eq_zero (𝟙 (U))
  exact ⟨h1, Complex.ext (by simp) (by simp [i1])⟩

/-- The normalized row functional is a state. -/
theorem rowStateFunctional_isState
    (bounds : ∀ f : (U) ⟶ (U), ∃ r : ℝ, D.toComplexDagger.SquareBound f r)
    (τ : D.toComplexDagger.RowState (U)) (hne : 𝟙 (U) ≠ 0) :
    letI := MonoidalUnit.scalarStarRing D
    (unitSquareCone D bounds).IsState (rowStateFunctional D τ) := by
  let := MonoidalUnit.scalarStarRing D
  obtain ⟨h1, hre⟩ := row_unit_pos D τ hne
  have hne' : τ.functional (𝟙 (U)) ≠ 0 := fun h => by simp [h] at h1
  refine ⟨fun x y => ?_, fun c x => ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [rowStateFunctional, End.add_asHom, map_add, add_div]
  · simp only [rowStateFunctional, End.smul_asHom, map_smul, smul_eq_mul, mul_div_assoc]
  · simp only [rowStateFunctional, End.one_asHom, div_self hne']
  · rw [rowStateFunctional, hre, Complex.div_ofReal_re]
    exact div_nonneg (nonneg_on_squares _ τ.functional (fun Y f => τ.positive Y f) hp) h1.le
  · rw [rowStateFunctional, hre, Complex.div_ofReal_im, row_square_im D τ hp, zero_div]

/-- **Character lemma at the unit** (Lemma 13.33). With square
bounds for all scalars and a faithful row state at the unit, the unital
characters of `End (𝟙_ C)` that commute with the adjoint and are nonnegative on
the adjoint squares separate scalars. -/
theorem unit_characters_separate
    (bounds : ∀ f : (U) ⟶ (U), ∃ r : ℝ, D.toComplexDagger.SquareBound f r)
    (τ : D.toComplexDagger.RowState (U)) {x y : End (U)} (hxy : x ≠ y) :
    ∃ χ : End (U) →ₐ[ℂ] ℂ,
      (∀ a : (U) ⟶ (U), χ (End.of (D.adjoint a)) = star (χ (End.of a))) ∧
      (∀ a : (U) ⟶ (U), a ∈ D.toComplexDagger.squares (U) → 0 ≤ χ (End.of a)) ∧
      χ x ≠ χ y := by
  let := MonoidalUnit.scalarStarRing D
  let := unit_starModule D
  have hne : 𝟙 (U) ≠ 0 := by
    intro h
    apply hxy
    apply End.ext
    have hx : x.asHom = 0 := by rw [← Category.id_comp x.asHom, h, Limits.zero_comp]
    have hy : y.asHom = 0 := by rw [← Category.id_comp y.asHom, h, Limits.zero_comp]
    rw [hx, hy]
  have hτ := rowStateFunctional_isState D bounds τ hne
  have hfaith : ∀ b : End (U), b ≠ 0 →
      0 < (rowStateFunctional D τ (star b * b)).re := by
    intro b hb
    have hb' : b.asHom ≠ 0 := fun h => hb (End.ext (by rw [h]; rfl))
    obtain ⟨h1, hre⟩ := row_unit_pos D τ hne
    rw [rowStateFunctional, hre, Complex.div_ofReal_re]
    exact div_pos (τ.square_re_pos b.asHom hb') h1
  obtain ⟨χ, hχ, hsep⟩ := (unitSquareCone D bounds).characters_separate hτ hfaith hxy
  exact ⟨χ.toAlgHom, fun a => map_star χ (End.of a), fun a ha => hχ (End.of a) ha, hsep⟩

end SymPlGH.Tensor.Opening
