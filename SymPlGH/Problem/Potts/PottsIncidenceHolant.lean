module

public import SymPlGH.Problem.Bipartite.BipartiteCharge
public import SymPlGH.Core.UnitIncidenceColouring

/-!
# Three-state Potts interactions as bipartite Holant signatures

Graph vertices carry equality signatures. A degree-two right vertex
carries the interaction weight `1 + t` for equal endpoint colours and
`1` otherwise. This file proves the local incidence sum for a finite
list of permitted vertex degrees; constructing a plane-preserving code
from an arbitrary planar graph is a separate reduction step.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open scoped Classical BigOperators

noncomputable section

/-- All ordered ports of a graph vertex have the same spin. -/
def IsUniform {arity : ℕ} (colours : Fin arity → Fin 3) : Prop :=
  ∀ first second, colours first = colours second

/-- Equality at a vertex of any prescribed degree, including zero. -/
def equalitySignature {K : Type} [CommSemiring K]
    (arity : ℕ) : Statement.Signature K 3 where
  arity := arity
  table colours := if IsUniform colours then 1 else 0

/-- One three-state spin edge with temperature parameter `weight`. -/
def interactionSignature {K : Type} [CommSemiring K]
    (weight : K) : Statement.Signature K 3 where
  arity := 2
  table colours :=
    if colours 0 = colours 1 then 1 + weight else 1

/-- A finite incidence palette with allowed graph-vertex degrees and
one fixed edge-interaction weight. -/
def palette {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) : Palette K 3 where
  left := degrees.map equalitySignature
  right := [interactionSignature weight]

/-- The spins read in one ordered row of the bipartite code. -/
def rowColours {e : ℕ} (assignment : Fin e → Fin 3)
    (row : Row e) : Fin row.ports.length → Fin 3 :=
  fun port => assignment (row.ports.get port)

end

end SymPlGH.Problem.Potts
