module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.NatCard
public import PlanarHom.FisherExpansionMachines
public import PlanarHom.FixedPowerMachines
public import PlanarHom.HeterogeneousGraphReduction
public import PlanarHom.MaterializedFieldListMachines

/-!
# The uniform colour pullback for an ordered binary palette

Each quotient colouring has one independent choice in the fibre of
each declared vertex. The construction removes the resulting field
factor using the unary vertex count in the original mixed code.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators Classical

variable {C D : Type} {b : ℕ}

/-- Keep each label and its slot order when blowing up its colours. -/
def binaryColourPullback {K : Type} (projection : C → D) (Y : Fin b → Matrix D D K) :
    Fin b → Matrix C C K :=
  fun j x y => Y j (projection x) (projection y)

/-- Every declared vertex contributes one factor of the common
fibre size. The ordered edge word is kept with all its occurrences. -/
theorem evaluate_uniformColourPullback {K : Type} [Fintype C] [Fintype D] [CommSemiring K]
    (g : MixedCode) (valid : g.Valid b 0) (projection : C → D) (m : ℕ)
    (fibres : ∀ d, Nat.card {c : C // projection c = d} = m) (Y : Fin b → Matrix D D K) :
    g.evaluate valid (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1) =
      (m : K) ^ g.vertices * g.evaluate valid Y (fun u : Fin 0 => u.elim0) (fun _ => 1) := by
  classical
  let colours : C ≃ D × Fin m :=
    (Equiv.sigmaFiberEquiv projection).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun d => Finite.equivFinOfCardEq (fibres d)))
  let assignments : (Fin g.vertices → C) ≃ (Fin g.vertices → D) × (Fin g.vertices → Fin m) :=
    (Equiv.piCongrRight (fun _ => colours)).trans
      (Equiv.arrowProdEquivProdArrow (Fin g.vertices) (fun _ => D) (fun _ => Fin m))
  let weight (assignment : Fin g.vertices → D) :=
    (g.edges.map (binaryValue g.vertices b Y assignment)).prod
  have noUnary : g.unaries = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u present
    exact Nat.not_lt_zero _ (valid.2 u present).2
  simp only [evaluate, noUnary, List.map_nil, List.prod_nil, Finset.prod_const_one, one_mul, mul_one]
  change (∑ assignment : Fin g.vertices → C, weight (projection ∘ assignment)) =
    (m : K) ^ g.vertices * ∑ assignment : Fin g.vertices → D, weight assignment
  calc
    _ = ∑ pair : (Fin g.vertices → D) × (Fin g.vertices → Fin m), weight pair.1 := by
      apply Fintype.sum_equiv assignments
      intro assignment
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro assignment _
      simp [nsmul_eq_mul]

end PlanarHom.Complexity.MixedCode
