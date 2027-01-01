module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassPinning
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# An exact obstruction to literal block-indicator pinning

Two isomorphic copies of the three-colouring interaction give six
colours in two support blocks. Interchanging the copies preserves the
matrix, so every rooted graph has the same value at corresponding
colours. A rooted-test combination therefore cannot equal the literal
indicator of just one copy. The class-averaged weight assigns one half
to every colour and avoids this obstruction on connected inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

/-- A matrix automorphism preserves every ordered edge-list weight. -/
theorem edgeWeight_colorEquiv
    {R : Type*} [CommMonoid R] {n d : ℕ}
    (M : Fin d → Fin d → R) (e : Fin d ≃ Fin d)
    (hM : ∀ a b, M (e a) (e b) = M a b)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d) :
    edgeWeight M edges (fun v => e (assignment v)) =
      edgeWeight M edges assignment := by
  simp [edgeWeight, hM]

/-- Rooted values are constant along matrix-automorphism orbits. -/
theorem rootedValue_colorEquiv
    {R : Type*} [CommSemiring R] {n d : ℕ}
    (M : Fin d → Fin d → R) (e : Fin d ≃ Fin d)
    (hM : ∀ a b, M (e a) (e b) = M a b)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (a : Fin d) :
    rootedValue M edges (e a) = rootedValue M edges a := by
  unfold rootedValue
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr e)
  intro tail
  change edgeWeight M edges (Fin.cons a tail) =
    edgeWeight M edges (Fin.cons (e a) (fun v => e (tail v)))
  rw [← edgeWeight_colorEquiv M e hM edges (Fin.cons a tail)]
  congr 1
  funext v
  cases v using Fin.cases <;> rfl

end SymPlGH.Problem.GraphMatrix
