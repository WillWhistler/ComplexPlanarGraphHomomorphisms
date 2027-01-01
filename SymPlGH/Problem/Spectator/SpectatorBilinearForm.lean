module

public import SymPlGH.Problem.Spectator.SpectatorSpin
public import SymPlGH.Problem.BooleanBilinearSum
public import SymPlGH.Problem.Two.TwoSorted

/-!
# The restricted Walsh form on a bipartite multigraph

Each edge joins its original endpoints. Expanding the allowed local
spin bases gives one rectangular operator over the two-element field.
Only the rank of that operator enters the closed sign sum.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH.BooleanBilinear
open scoped Classical BigOperators

noncomputable section

variable (g : GraphCode) (valid : g.Valid)
  (leftRestricted : Fin g.leftVertices → Bool) (rightRestricted : Fin g.rightVertices → Bool)

def SpectatorBilinearForm.leftEnd (edge : Fin g.edges.length) : Fin g.leftVertices :=
  ⟨(g.edges.get edge).1,(valid edge).1⟩
open SpectatorBilinearForm

def SpectatorBilinearForm.rightEnd (edge : Fin g.edges.length) : Fin g.rightVertices :=
  ⟨(g.edges.get edge).2,(valid edge).2⟩

/-- Maps column-spin coordinates to the coefficients of the row-spin
character, counting every physical edge occurrence. -/
def operator :
    (Coordinates rightRestricted → ZMod 2) →ₗ[ZMod 2] (Coordinates leftRestricted → ZMod 2) :=
  LinearMap.pi fun coordinate =>
    ∑ edge : Fin g.edges.length,
      if coordinate.1 = leftEnd g valid edge then
        ∑ bit : Fin 2, spinBasis (leftRestricted coordinate.1) bit coordinate.2 •
          (LinearMap.proj bit).comp (spinAt rightRestricted (rightEnd g valid edge))
      else 0

private theorem operator_apply (right : Coordinates rightRestricted → ZMod 2)
    (coordinate : Coordinates leftRestricted) :
    operator g valid leftRestricted rightRestricted right coordinate =
      ∑ edge : Fin g.edges.length,
        if coordinate.1 = leftEnd g valid edge then
          ∑ bit : Fin 2, spinBasis (leftRestricted coordinate.1) bit coordinate.2 *
            spinAt rightRestricted (rightEnd g valid edge) right bit
        else 0 := by
  simp only [operator,LinearMap.pi_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro edge _
  split_ifs <;> simp [LinearMap.smul_apply]

/-- The closed spectator value is the Walsh sum over the allowed
spins, with the two physical twin choices at every vertex. -/
def closedValue : ℚ :=
  (2 : ℚ) ^ (g.leftVertices + g.rightVertices) *
    ∑ left : (v : Fin g.leftVertices) → AllowedSpin (leftRestricted v),
      ∑ right : (v : Fin g.rightVertices) → AllowedSpin (rightRestricted v),
        ∏ edge : Fin g.edges.length, walsh
          (left (leftEnd g valid edge)).val (right (rightEnd g valid edge)).val

/-- The matrix of the restricted edge form in its separate shore bases. -/
def formMatrix : Matrix (Coordinates leftRestricted) (Coordinates rightRestricted) (ZMod 2) :=
  LinearMap.toMatrix' (operator g valid leftRestricted rightRestricted)

end
end SymPlGH.TwoSorted.Spectator
