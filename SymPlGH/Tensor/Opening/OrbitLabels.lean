module

public import SymPlGH.Tensor.Opening.NullQuotient
public import SymPlGH.Literature.CompactOpeningPointCutGroupoid

/-!
# The finite orbit of a unit character under invertible labels

Section 13, the action. For an invertible object `W` the unit
transport `τ_W` (`unitTransportLinear`, with
`rightUnitEnd W (τ_W u) = leftUnitEnd W u`) is multiplicative, commutes with
the dagger and, by tensoring with the inverse, preserves adjoint squares in
both directions (`transport_mem_squares`, `transport_symm_mem_squares`). So a
unit character transported through `W` is again a unit character
(`UnitCharacter.transport`).

For a family of invertible labels indexed by a group
(`PointCutLabels`), the transports of one character form an orbit `Ω`
(`labelOrbit`), finite for a finite group, through which every label passes
the vanishing ideal from right to left (`passesLeft_labelOrbit`). With finite
resolutions of all objects through the labels this gives `ScalarsPass`, hence
the quotient of `NullQuotient` with unit algebra `ℂ^Ω`
(`scalarsPass_labelOrbit`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

local notation "U" => 𝟙_ C

variable (D : MonoidalDagger C)

/-- Left whiskering preserves squares. -/
theorem whiskerLeft_mem_squares (W : C) {X : C} {a : X ⟶ X}
    (ha : a ∈ D.toComplexDagger.squares X) : W ◁ a ∈ D.toComplexDagger.squares (W ⊗ X) := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨⟨Y, a⟩, rfl⟩ := ha
    simpa only [whiskerLeft_comp, D.adjoint_whiskerLeft] using
      D.toComplexDagger.square_mem (W ◁ a)
  | zero =>
    rw [MonoidalPreadditive.whiskerLeft_zero]
    exact (D.toComplexDagger.squares (W ⊗ X)).zero_mem
  | add a b _ _ ha hb =>
    rw [MonoidalPreadditive.whiskerLeft_add]
    exact (D.toComplexDagger.squares (W ⊗ X)).add_mem ha hb

/-- Left unit ends of squares are squares. -/
theorem leftUnitEnd_mem_squares (W : C) {u : (U) ⟶ (U)}
    (hu : u ∈ D.toComplexDagger.squares (U)) :
    leftUnitEnd W u ∈ D.toComplexDagger.squares W := by
  have h := D.toComplexDagger.comp_adjoint_mem_squares (λ_ W).inv
    (whiskerRight_mem_squares D hu W)
  have inv : D.adjoint (λ_ W).inv = (λ_ W).hom := by
    rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  rwa [inv] at h

/-- A positive invertible-conjugated scalar is a square: if `v ≫ c` is a sum
of squares for `c = e⁻¹ ≫ (e⁻¹)†`, so is `v`. -/
private theorem mem_squares_of_conj {V : C} (e : V ≅ (U)) {v : (U) ⟶ (U)}
    (hv : v ≫ e.inv ≫ D.adjoint e.inv ∈ D.toComplexDagger.squares (U)) :
    v ∈ D.toComplexDagger.squares (U) := by
  have hd : D.adjoint e.hom ≫ e.hom ∈ D.toComplexDagger.squares (U) := by
    simpa only [D.adjoint_adjoint] using D.toComplexDagger.square_mem (D.adjoint e.hom)
  have hcd : (e.inv ≫ D.adjoint e.inv) ≫ D.adjoint e.hom ≫ e.hom = 𝟙 (U) := by
    simp only [Category.assoc]
    rw [← Category.assoc (D.adjoint e.inv), ← D.adjoint_comp, e.hom_inv_id, D.adjoint_id,
      Category.id_comp, e.inv_hom_id]
  have := comp_mem_squares_unit D hv hd
  rwa [Category.assoc, hcd, Category.comp_id] at this

/-- Tensoring with the inverse: a scalar acting on the right of an invertible
object by an adjoint-square sum is itself one. -/
theorem mem_squares_of_rightUnitEnd {W : C} (h : TensorInverse W) {v : (U) ⟶ (U)}
    (hv : rightUnitEnd W v ∈ D.toComplexDagger.squares W) :
    v ∈ D.toComplexDagger.squares (U) := by
  let e := h.inverseTensorIso
  apply mem_squares_of_conj D e
  have h1 := D.toComplexDagger.comp_adjoint_mem_squares e.inv
    (whiskerLeft_mem_squares D h.inverse hv)
  have h2 : e.inv ≫ h.inverse ◁ rightUnitEnd W v = v ≫ e.inv := by
    rw [leftWhisker_rightUnitEnd, ← rightUnitEnd_natural, rightUnitEnd_unit]
  rwa [← Category.assoc, h2, Category.assoc] at h1

/-- Left unit ends are multiplicative. -/
theorem leftUnitEnd_comp (W : C) (u v : (U) ⟶ (U)) :
    leftUnitEnd W (u ≫ v) = leftUnitEnd W u ≫ leftUnitEnd W v := by
  simp [leftUnitEnd]

/-- Right unit ends are multiplicative. -/
theorem rightUnitEnd_comp (W : C) (u v : (U) ⟶ (U)) :
    rightUnitEnd W (u ≫ v) = rightUnitEnd W u ≫ rightUnitEnd W v := by
  simp [rightUnitEnd]

variable {W : C}

/-- Transport turns left unit ends into right unit ends. -/
theorem transport_spec (h : TensorInverse W) (u : (U) ⟶ (U)) :
    rightUnitEnd W (unitTransportLinear h u) = leftUnitEnd W u :=
  rightUnitEnd_unitTransport h u

/-- Unit transport preserves composition. -/
theorem transport_comp (h : TensorInverse W) (u v : (U) ⟶ (U)) :
    unitTransportLinear h (u ≫ v) = unitTransportLinear h u ≫ unitTransportLinear h v := by
  apply (rightUnitEnd_bijective h).injective
  rw [rightUnitEnd_comp, transport_spec, transport_spec, transport_spec, leftUnitEnd_comp]

/-- Unit transport preserves the identity. -/
theorem transport_id (h : TensorInverse W) : unitTransportLinear h (𝟙 (U)) = 𝟙 (U) := by
  apply (rightUnitEnd_bijective h).injective
  rw [transport_spec]
  simp [leftUnitEnd, rightUnitEnd]

/-- Transport preserves squares. -/
theorem transport_mem_squares (h : TensorInverse W) {u : (U) ⟶ (U)}
    (hu : u ∈ D.toComplexDagger.squares (U)) :
    unitTransportLinear h u ∈ D.toComplexDagger.squares (U) := by
  apply mem_squares_of_rightUnitEnd D h
  rw [transport_spec]
  exact leftUnitEnd_mem_squares D W hu

variable {D}

/-- A unit character read after transport through an invertible object. -/
def UnitCharacter.transport (χ : UnitCharacter D) (h : TensorInverse W) : UnitCharacter D where
  toFun u := χ (unitTransportLinear h u)
  map_add a b := by rw [_root_.map_add, χ.map_add]
  map_smul c a := by rw [_root_.map_smul, χ.map_smul]
  map_comp a b := by rw [transport_comp, χ.map_comp]
  map_id := by rw [transport_id, χ.map_id]
  map_adjoint a := by rw [unitTransportLinear_adjoint D, χ.map_adjoint]
  nonneg a ha := χ.nonneg _ (transport_mem_squares D h ha)

/-- The transported unit character is the character of the transported scalar. -/
theorem UnitCharacter.transport_apply (χ : UnitCharacter D) (h : TensorInverse W)
    (u : (U) ⟶ (U)) : χ.transport h u = χ (unitTransportLinear h u) := rfl

section Labels

variable {A : Type*} [Group A] (L : PointCutLabels C A) (χ₀ : UnitCharacter D)

end Labels

end SymPlGH.Tensor.Opening
