module

public import SymPlGH.Source.Map.MapFiniteCornerJoinBoundarySemiconjugacy

/-!
# Unused corner targets through a fixed-dart join packet

Joining other corners does not change the rotation target of a fixed
corner. The proof uses injectivity of the current rotation, which
persists under every raw corner join. This lets a physical packet
precompute its distinct W/N/E/S target labels from the initial map.
-/

@[expose] public section

namespace SymPlGH.Source.FixedDartMap

/-- The rotation target map is injective. -/
theorem rotationTarget_injective
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) :
    Function.Injective state.rotationTarget := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  exact hwell.1.1

/-- A join keeps the rotation target of every dart other than the two sites. -/
theorem join_rotationTarget_of_fresh
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) (probe : Fin n)
    (hfirst : probe ≠ site.1) (hsecond : probe ≠ site.2) :
    (state.join site).rotationTarget probe =
      state.rotationTarget probe := by
  rw [state.join_rotationTarget site probe]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hfirst ((state.rotationTarget_injective hwell) h)
  · intro h
    exact hsecond ((state.rotationTarget_injective hwell) h)

end SymPlGH.Source.FixedDartMap
