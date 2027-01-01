module

public import SymPlGH.Problem.SupportedGeneratorPhase
public import SymPlGH.Core.PhaseExponentReplacementHom
public import PlanarHom.ProductCompatibility

/-!
# Interpolation after a character of the generated entry group

Any fixed character of the supported entry group defines a
product-compatible binary table with unchanged zero support. Two
source products agree precisely as elements of the generated
subgroup of field units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH
open PlanarHom.ProductCompatibility

/-- Apply a group-valued replacement to each nonzero entry. -/
def groupMappedInteraction {q : ℕ} (P : Presentation q)
    (χ : ghBinaryValueGroup P →* P.field.Kˣ) : SymmetricInteraction P.field.K q := by
  classical
  exact
    { table := fun x y => if P.interaction.table x y = 0 then 0
        else (χ (ghBinaryEntryOrOne P (x, y))).val
      symmetric := fun x y => by
        rw [P.interaction.symmetric x y, ghBinaryEntryOrOne_symmetric P x y] }

/-- An entry of the group-mapped interaction vanishes exactly when the original entry vanishes. -/
@[simp] theorem groupMappedInteraction_zero_iff {q : ℕ} (P : Presentation q)
    (χ : ghBinaryValueGroup P →* P.field.Kˣ) (x y : Fin q) :
    (groupMappedInteraction P χ).table x y = 0 ↔ P.interaction.table x y = 0 := by
  classical
  by_cases h : P.interaction.table x y = 0 <;>
    simp [groupMappedInteraction, h, Units.ne_zero]

/-- At an entry where the interaction is nonzero, the group mapped interaction is `χ` of the binary
    entry at `(x, y)`. -/
theorem groupMappedInteraction_value_of_ne {q : ℕ} (P : Presentation q)
    (χ : ghBinaryValueGroup P →* P.field.Kˣ) (x y : Fin q)
    (h : P.interaction.table x y ≠ 0) :
    (groupMappedInteraction P χ).table x y = (χ (ghBinaryEntryAt P x y h)).val := by
  classical
  simp [groupMappedInteraction, ghBinaryEntryOrOne, h]

/-- Product equality in the exact source field is preserved by every
character of the generated entry group. -/
theorem groupMappedInteraction_hasProductMaps {q : ℕ} (P : Presentation q)
    (χ : ghBinaryValueGroup P →* P.field.Kˣ) :
    HasProductMaps (fun p : Fin q × Fin q => P.interaction.table p.1 p.2)
      (fun p : Fin q × Fin q => (groupMappedInteraction P χ).table p.1 p.2) := by
  let I := Fin q × Fin q
  let old (p : I) := P.interaction.table p.1 p.2
  let newTable (p : I) := (groupMappedInteraction P χ).table p.1 p.2
  let read (word : List I) := (word.map (ghBinaryEntryOrOne P)).prod
  have sourceValue (word : List I) (hn : ∀ p ∈ word, old p ≠ 0) :
      (read word).val.val = (word.map old).prod := by
    change ((word.map (ghBinaryEntryOrOne P)).prod).val.val = _
    rw [subgroupUnitListProd_val, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    exact ghBinaryEntryOrOne_val_of_ne P p (hn p hp)
  have targetValue (word : List I) (hn : ∀ p ∈ word, old p ≠ 0) :
      (χ (read word)).val = (word.map newTable).prod := by
    change (χ (word.map (ghBinaryEntryOrOne P)).prod).val = _
    rw [map_list_prod, unitListProd_val, List.map_map, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    classical
    change _ = (groupMappedInteraction P χ).table p.1 p.2
    simp [groupMappedInteraction, show P.interaction.table p.1 p.2 ≠ 0 from hn p hp]
  apply hasProductMaps_of_compatible
  intro xs ys _ hx hy hEq
  have hGroup : read xs = read ys := by
    apply Subtype.ext
    apply Units.val_injective
    exact (sourceValue xs hx).trans (hEq.trans (sourceValue ys hy).symm)
  change (xs.map newTable).prod = (ys.map newTable).prod
  rw [← targetValue xs hx, ← targetValue ys hy, hGroup]

end SymPlGH.GHStatement
