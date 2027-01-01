module

public import SymPlGH.Core.SplitPositiveRationalCharacter

/-!
# Field-value form of a subgroup character

A subgroup of field units determines a submonoid of nonzero field
values. A character on the subgroup becomes a homomorphism on that
submonoid. Extending the homomorphism by zero outside the submonoid
gives the zero-preserving table change used by selective CSP
interpolation.
-/

@[expose] public section

namespace SymPlGH.Core

variable {K : Type*} [Field K]

/-- The field values represented by a subgroup of units. -/
def fieldValueSubmonoid (G : Subgroup Kˣ) : Submonoid K :=
  G.toSubmonoid.map (Units.coeHom K)

/-- The unit subgroup and its field-value submonoid have the same
multiplicative elements. -/
noncomputable def fieldValueSubmonoidEquiv
    (G : Subgroup Kˣ) : G ≃* fieldValueSubmonoid G :=
  G.toSubmonoid.equivMapOfInjective
    (Units.coeHom K) Units.val_injective

/-- A field value belongs to the submonoid exactly when it is the
underlying value of a unit in the subgroup. -/
theorem mem_fieldValueSubmonoid_iff
    (G : Subgroup Kˣ) (x : K) :
    x ∈ fieldValueSubmonoid G ↔
      ∃ u : G, (u.1 : K) = x := by
  simp only [fieldValueSubmonoid, Submonoid.mem_map]
  constructor
  · rintro ⟨u, hu, hvalue⟩
    exact ⟨⟨u, hu⟩, hvalue⟩
  · rintro ⟨u, hvalue⟩
    exact ⟨u.1, u.2, hvalue⟩

/-- Zero cannot occur as the value of a unit. -/
theorem zero_not_mem_fieldValueSubmonoid
    (G : Subgroup Kˣ) :
    (0 : K) ∉ fieldValueSubmonoid G := by
  rw [mem_fieldValueSubmonoid_iff]
  rintro ⟨u, hu⟩
  exact Units.ne_zero u.1 hu

/-- Apply a subgroup character to the corresponding field values. -/
noncomputable def fieldValueCharacter
    (G : Subgroup Kˣ) (character : G →* Kˣ) :
    fieldValueSubmonoid G →* K :=
  (Units.coeHom K).comp
    (character.comp (fieldValueSubmonoidEquiv G).symm.toMonoidHom)

/-- Extend a subgroup character by zero outside its value submonoid. -/
noncomputable def fieldValueChange
    (G : Subgroup Kˣ) (character : G →* Kˣ) : K → K :=
  by
    classical
    exact fun x => if hx : x ∈ fieldValueSubmonoid G then
        fieldValueCharacter G character ⟨x, hx⟩
      else 0

/-- The value change of zero is zero. -/
@[simp] theorem fieldValueChange_zero
    (G : Subgroup Kˣ) (character : G →* Kˣ) :
    fieldValueChange G character 0 = 0 := by
  simp [fieldValueChange, zero_not_mem_fieldValueSubmonoid]

/-- The change agrees with the submonoid homomorphism on its domain. -/
theorem fieldValueChange_of_mem
    (G : Subgroup Kˣ) (character : G →* Kˣ)
    (x : fieldValueSubmonoid G) :
    fieldValueChange G character x.1 =
      fieldValueCharacter G character x := by
  simp [fieldValueChange, x.property]

/-- On a represented unit, the changed value is its character value. -/
theorem fieldValueChange_unit
    (G : Subgroup Kˣ) (character : G →* Kˣ)
    (u : G) :
    fieldValueChange G character (u.1 : K) =
      (character u : K) := by
  have hmem : (u.1 : K) ∈ fieldValueSubmonoid G :=
    (mem_fieldValueSubmonoid_iff G _).mpr ⟨u, rfl⟩
  rw [fieldValueChange_of_mem G character ⟨_, hmem⟩]
  change (character ((fieldValueSubmonoidEquiv G).symm
    ⟨(u.1 : K), hmem⟩) : K) = _
  have heq : (fieldValueSubmonoidEquiv G) u =
      ⟨(u.1 : K), hmem⟩ := by
    apply Subtype.ext
    exact Submonoid.coe_equivMapOfInjective_apply
      G.toSubmonoid (Units.coeHom K) Units.val_injective u
  rw [← heq, MulEquiv.symm_apply_apply]

end SymPlGH.Core
