module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13PaidStarter

/-!
# Symmetric core of the cubic M13 transfer

Removing the upper binary generator from the literal six-generator
network leaves a symmetric two-port core.  This is the exact A·B
factorization consumed by the paid F₁/M₂ diagonal interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix BigOperators

variable {K : Type} [Field K]

/-- The symmetric core of the cubic `M₁₃` transfer. -/
def guoWilliamsThreeM13Core (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun top bottom =>
    ∑ left : Fin 2, ∑ right : Fin 2,
      guoWilliamsGenerator a b top left *
      guoWilliamsGenerator a b top right *
      guoWilliamsGenerator a b left right *
      guoWilliamsGenerator a b left bottom *
      guoWilliamsGenerator a b right bottom

/-- The degree-three `M13` core is symmetric. -/
theorem guoWilliamsThreeM13Core_isSymm (a b : K) :
    (guoWilliamsThreeM13Core a b).IsSymm := by
  ext top bottom
  fin_cases top <;> fin_cases bottom <;>
    simp [guoWilliamsThreeM13Core, guoWilliamsGenerator,
      Fin.sum_univ_two] <;> ring

/-- The generator times the `M13` core factors the `M13` matrix. -/
theorem guoWilliamsThreeM13Core_factor (a b : K) :
    guoWilliamsGenerator a b * guoWilliamsThreeM13Core a b =
      kowalczykDegreeThreeM13 a b := by
  ext top bottom
  fin_cases top <;> fin_cases bottom <;>
    simp [guoWilliamsThreeM13Core, kowalczykDegreeThreeM13,
      guoWilliamsGenerator, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

end SymPlGH.Bridge
