module

public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import SymPlGH.Source.Map.MapEulerSurgery
public import SymPlGH.Source.Map.MapEulerBound

/-!
# Map planarity through invariant whole-component restriction

The map's component Euler measure agrees literally with the neutral
permutation-system measure. A surviving invariant part therefore has
zero Euler measure whenever the original map is planar. Relabelling
the finite carrier preserves this conclusion.
-/

@[expose] public section

namespace SymPlGH.Source

open scoped Classical

namespace PermutationSystem.Isomorphism

variable {α β : Type*}
variable [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]
variable {first : PermutationSystem α} {second : PermutationSystem β}

/-- Isomorphic permutation systems have the same planar Euler measure. -/
theorem planarEulerMeasure_eq
    (isomorphism : Isomorphism first second) :
    first.planarEulerMeasure = second.planarEulerMeasure := by
  have hcard : Fintype.card α = Fintype.card β :=
    Fintype.card_congr isomorphism.pointEquiv
  unfold PermutationSystem.planarEulerMeasure
  rw [isomorphism.eulerPotential_eq, hcard]

end PermutationSystem.Isomorphism

namespace MapCode

/-- The component permutation system of a map has its planar Euler measure. -/
theorem componentPermutationSystem_planarEulerMeasure
    (code : MapCode) (hwell : code.WellFormed) :
    (code.componentPermutationSystem hwell).planarEulerMeasure =
      code.componentEulerMeasure := by
  rw [code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell]
  simp only [PermutationSystem.planarEulerMeasure, edgeCount,
    Fintype.card_fin]

/-- The component permutation system of a planar map has planar Euler measure zero. -/
theorem componentPermutationSystem_planarEulerMeasure_zero
    (code : MapCode) (hwell : code.WellFormed)
    (hplane : code.IsPlanar) :
    (code.componentPermutationSystem hwell).planarEulerMeasure = 0 := by
  rw [code.componentPermutationSystem_planarEulerMeasure hwell]
  exact (code.isPlanar_iff_componentEulerMeasure_eq_zero hwell).mp hplane

/-- Every invariant part of a planar map has planar Euler measure zero. -/
theorem invariantPart_planarEulerMeasure_zero
    (code : MapCode) (hwell : code.WellFormed)
    (hplane : code.IsPlanar)
    (predicate : Fin code.dartCount → Prop)
    (hrotation : ∀ flag,
      predicate (code.rotation flag) ↔ predicate flag)
    (hpairing : ∀ flag,
      predicate (code.pairing flag) ↔ predicate flag) :
    ((code.componentPermutationSystem hwell).invariantPart
      predicate hrotation hpairing).planarEulerMeasure = 0 := by
  let system := code.componentPermutationSystem hwell
  have hinvolutive : Function.Involutive system.right := hwell.2.1
  have hfixed : ∀ flag, system.right flag ≠ flag := hwell.2.2
  exact system.invariantPart_planarEulerMeasure_zero
    predicate hrotation hpairing hinvolutive hfixed
    (code.componentPermutationSystem_planarEulerMeasure_zero hwell hplane)

end MapCode

end SymPlGH.Source
