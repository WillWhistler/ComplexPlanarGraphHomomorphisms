module

public import SymPlGH.Problem.Counting.CountingOneInThreeCNF
public import PlanarHom.CountingPositiveOneInThreeHardness

/-! # Positive one-in-three formula comparison

The challenge counting source and the copied planar-homomorphism source
use the same occurrence-sensitive three-variable clauses. This bridge
identifies their typed formulas, validates every translated coordinate,
and proves equality of their counts, including unused variables.
-/

@[expose] public section

namespace SymPlGH.Problem

open PlanarHom.ParsimoniousNorOneInThree
open PlanarHom.CountingCookLevin

/-- Erase finite-index certificates while retaining the declared number
of variables and every clause occurrence. -/
def PositiveOneInThreeCNF.toNumericFormula (f : PositiveOneInThreeCNF) :
    NumericFormula :=
  (f.varCount, f.clauses.map fun c => (c.1.val, c.2.1.val, c.2.2.val))

/-- The numeric formula of a positive one-in-three formula is valid. -/
theorem PositiveOneInThreeCNF.toNumericFormula_valid
    (f : PositiveOneInThreeCNF) :
    NumericValid f.toNumericFormula := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact ⟨d.1.isLt, d.2.1.isLt, d.2.2.isLt⟩

/-- Both sources count repeated positions within a clause separately. -/
theorem PositiveOneInThreeCNF.satisfies_iff_numeric
    (f : PositiveOneInThreeCNF) (σ : Fin f.varCount → Bool) :
    f.Satisfies σ ↔
      PlanarHom.ParsimoniousNorOneInThree.Satisfies
        f.toNumericFormula.2 (readBit (List.ofFn σ)) := by
  constructor
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hh := h d hd
    simpa [PositiveOneInThreeCNF.toNumericFormula,
      ExactlyOne, OneInThree, readBit, List.getElem?_ofFn] using hh
  · intro h c hc
    have hh := h (c.1.val, c.2.1.val, c.2.2.val)
      (List.mem_map.mpr ⟨c, hc, rfl⟩)
    simpa [PositiveOneInThreeCNF.toNumericFormula,
      ExactlyOne, OneInThree, readBit, List.getElem?_ofFn] using hh

/-- The original and numerical formula views have exactly the same
satisfying assignments, including choices for unused variables. -/
theorem PositiveOneInThreeCNF.count_eq_numeric
    (f : PositiveOneInThreeCNF) :
    f.count = PlanarHom.CountingPositiveOneInThree.count f.toNumericFormula := by
  classical
  rw [f.count_eq_card]
  change Fintype.card {σ : Fin f.varCount → Bool // f.Satisfies σ} =
    Fintype.card {σ : Fin f.varCount → Bool //
      PlanarHom.ParsimoniousNorOneInThree.Satisfies
        f.toNumericFormula.2 (readBit (List.ofFn σ))}
  exact Fintype.card_congr
    { toFun := fun σ => ⟨σ.val, (f.satisfies_iff_numeric σ.val).mp σ.property⟩
      invFun := fun σ => ⟨σ.val, (f.satisfies_iff_numeric σ.val).mpr σ.property⟩
      left_inv := by intro σ; apply Subtype.ext; rfl
      right_inv := by intro σ; apply Subtype.ext; rfl }

end SymPlGH.Problem
