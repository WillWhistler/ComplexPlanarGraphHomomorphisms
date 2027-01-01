module

public import SymPlGH.Literature.CompactOpeningPointCutGroupoid

/-!
# Right cuts tensored on the right by a central object

Naturality of `c` at an endomorphism of the
unit makes the left and right unit actions on `Z` agree (Lemma 17.16). The right cut of an
object `X` at a unit point is `X` with the right action of the point. Tensoring it on the right by an object `W` on
which the left and right actions of the unit endomorphisms agree moves the point through `W` unchanged, so the result
is the right cut of `X ⊗ W` at the same point (`UnitPointChart.cutObject_tensor_of_unitEnd`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {P : Type p}

namespace UnitPointChart

variable (chart : UnitPointChart (C := C) P)

/-- **The right cut tensored on the right by an object with agreeing unit actions is the right cut of the tensor
product at the same point.** -/
theorem cutObject_tensor_of_unitEnd (X W : C) (x : P)
    (hW : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd W e = rightUnitEnd W e) :
    IdempotentCompletion.tensorObj (chart.cutObject X x) ((toKaroubi C).obj W) = chart.cutObject (X ⊗ W) x := by
  refine Karoubi.ext (P := IdempotentCompletion.tensorObj (chart.cutObject X x) ((toKaroubi C).obj W))
    (Q := chart.cutObject (X ⊗ W) x) rfl ?_
  change (chart.cut X x ⊗ₘ 𝟙 W) ≫ 𝟙 (X ⊗ W) = 𝟙 (X ⊗ W) ≫ chart.cut (X ⊗ W) x
  rw [Category.id_comp, Category.comp_id, tensorHom_id]
  change rightUnitEnd X (chart.point x) ▷ W = rightUnitEnd (X ⊗ W) (chart.point x)
  rw [rightUnitEnd_rightWhisker, hW, leftWhisker_rightUnitEnd]

end UnitPointChart

end SymPlGH.CompactOpening
