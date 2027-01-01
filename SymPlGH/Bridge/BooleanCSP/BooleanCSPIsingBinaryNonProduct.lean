module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion

/-!
# Product-type obstruction for the Boolean Ising block

The Boolean descent uses a fixed ordered block
`m² W(z)`, where `W(z) = [[1,z],[z,1]]`. This file records exactly
when a scaled block has product type. The proof uses the algebraic
conditions `z ≠ 0` and `z * z ≠ 1`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix

variable (P : Presentation 2)

/-- The ordered Boolean zero-field Ising block, multiplied by one
global scalar. -/
def scaledIsingBinaryTable (scale z : P.K) (x y : Fin 2) : P.K :=
  if x = y then scale else scale * z

/-- The exact degenerate parameters at which the scaled Ising block
belongs to the fixed Boolean product-type class. -/
theorem scaledIsingBinary_productType_iff (scale z : P.K) :
    FixedLanguageProductType P
      (matrixLanguage (scaledIsingBinaryTable P scale z)) ↔
      scale = 0 ∨ z = 0 ∨ z * z = 1 := by
  rw [binaryProductType_iff_entrywise]
  change
    (scale * scale = (scale * z) * (scale * z) ∨
      (scale * z = 0 ∧ scale * z = 0) ∨
      (scale = 0 ∧ scale = 0)) ↔
      scale = 0 ∨ z = 0 ∨ z * z = 1
  constructor
  · rintro (hdet | ⟨hzero, _⟩ | ⟨hzero, _⟩)
    · by_cases hscale : scale = 0
      · exact Or.inl hscale
      · right; right
        have hscale2 : scale * scale ≠ 0 := mul_ne_zero hscale hscale
        have hdet' : (scale * scale) * 1 =
            (scale * scale) * (z * z) := by
          calc
            (scale * scale) * 1 = scale * scale := by ring
            _ = (scale * z) * (scale * z) := hdet
            _ = (scale * scale) * (z * z) := by ring
        exact (mul_left_cancel₀ hscale2 hdet').symm
    · rcases mul_eq_zero.mp hzero with hscale | hz
      · exact Or.inl hscale
      · exact Or.inr (Or.inl hz)
    · exact Or.inl hzero
  · rintro (hscale | hz | hzz)
    · right; right
      exact ⟨hscale, hscale⟩
    · right; left
      simp [hz]
    · left
      calc
        scale * scale = (scale * scale) * 1 := by ring
        _ = (scale * scale) * (z * z) := by rw [hzz]
        _ = (scale * z) * (scale * z) := by ring

/-- The scaled Ising block is not product type precisely under the
nondegenerate algebraic parameter conditions used by the Boolean
descent. -/
theorem scaledIsingBinary_not_productType
    (scale z : P.K) (hscale : scale ≠ 0)
    (hz : z ≠ 0) (hzz : z * z ≠ 1) :
    ¬ FixedLanguageProductType P
      (matrixLanguage (scaledIsingBinaryTable P scale z)) := by
  rw [scaledIsingBinary_productType_iff]
  exact not_or.mpr ⟨hscale, not_or.mpr ⟨hz, hzz⟩⟩

end SymPlGH.Bridge
