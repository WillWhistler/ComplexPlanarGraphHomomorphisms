module

public import SymPlGH.Literature.CompactOpeningPointCutCoherence

/-!
# Scalar associator in the pointed orbit presentation

Unitary product comparisons carry the actual associator to an
endomorphism of the chosen simple cut. Its unique scalar has modulus one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} (chart : UnitPointChart (C := C) P)
variable (D : MonoidalDagger C)
  (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))

namespace PointCutLabels

variable {A : Type*} [Group A] (L : PointCutLabels C A)

local instance : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- The representative cut for an individual groupoid arrow. -/
abbrev chosenCut {a b : L.CutGroupoid chart} (f : a ⟶ b) : Karoubi C := L.rosterObj chart ⟨a, b, f⟩

/-- A unitary comparison system for partial products of representative cuts. -/
def UnitaryProducts : Type _ :=
  ∀ {a b c : L.CutGroupoid chart} (f : a ⟶ b) (g : b ⟶ c),
    {i : L.chosenCut chart f ⊗ L.chosenCut chart g ≅ L.chosenCut chart (f ≫ g) //
      CornerUnitary D.toComplexDagger i}

end PointCutLabels
end SymPlGH.CompactOpening
