module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2M1FinishedBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM2DegreeThreeGroupedOperator

/-!
# Degree-three M₂ physical action

The grouped four-port M₂ gadget acts on an ordered right two-port
boundary. Its symmetric coordinate action is exactly the printed
degree-three transfer matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

private theorem generatorSymm (a b : K) (i j : Fin 2) :
    guoWilliamsGenerator a b i j = guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

private theorem m2ThreeGrouped_value_for_applyLastPair (a b : K)
    (x y u v : Fin 2) :
    (m2ThreeGrouped a b).sourceValue ![x,y,v,u] =
      guoWilliamsM2PortTensor 3 a b ![x,y] ![u,v] := by
  rw [m2ThreeGrouped_value a b y x v u]
  simp only [guoWilliamsM2PortTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [generatorSymm a b v u]
  ring

/-- One literal degree-three M₂ block consumes a right two-port
boundary and returns a right two-port boundary. -/
def guoWilliamsM2ThreeBoundaryAction (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false) :=
  (m2ThreeGrouped a b).applyLastPair source

/-- The degree-three `M2` action on a binary boundary contracts it with the `M2` port tensor. -/
theorem guoWilliamsM2ThreeBoundaryAction_value (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (x y : Fin 2) :
    (guoWilliamsM2ThreeBoundaryAction a b source).sourceValue ![x,y] =
      ∑ u : Fin 2, ∑ v : Fin 2, source.sourceValue ![u,v] *
        guoWilliamsM2PortTensor 3 a b ![x,y] ![u,v] := by
  rw [guoWilliamsM2ThreeBoundaryAction,
    PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [m2ThreeGrouped_value_for_applyLastPair]

/-- The ternary boundary action preserves symmetric boundaries. -/
theorem guoWilliamsM2ThreeBoundaryAction_symmetric (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    (guoWilliamsM2ThreeBoundaryAction a b source).sourceValue ![x,y] =
      (guoWilliamsM2ThreeBoundaryAction a b source).sourceValue ![y,x] := by
  simp only [guoWilliamsM2ThreeBoundaryAction_value]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [symmetric v u]
  simp only [guoWilliamsM2PortTensor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [generatorSymm a b v u]
  ring

/-- For a symmetric binary boundary, the coordinates of its ternary boundary action are
    `guoWilliamsM2 3 a b` applied to its coordinates. -/
theorem guoWilliamsM2ThreeBoundaryAction_coordinates (a b : K)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u]) :
    guoWilliamsBoundaryCoordinates (guoWilliamsM2ThreeBoundaryAction a b source) =
      guoWilliamsM2 3 a b *ᵥ guoWilliamsBoundaryCoordinates source := by
  funext port
  fin_cases port <;>
    simp [guoWilliamsBoundaryCoordinates,
      guoWilliamsM2ThreeBoundaryAction_value,
      symmetric 1 0, Fin.sum_univ_two, Fin.sum_univ_three,
      guoWilliamsM2, guoWilliamsM2PortTensor,
      guoWilliamsGenerator, Matrix.mulVec, dotProduct] <;> ring

end SymPlGH.Bridge
