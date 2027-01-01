module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreePorts
/-!
# The five-port clause relation for arbitrary vertex colours

Only two anchor colours and three signal colours are exposed on the
outer face. A proper colouring forces the hidden third anchor and all
five private vertices. The relation below starts from an arbitrary
vertex-colour table, so it can be used after the clause cell is joined
to an ambient graph, rather than only for the canonical extension.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- The two exposed anchors and three signals have their specified
colours relative to one global frame. -/
def OneInThreeClauseFivePortsMatch
    (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (colour : Fin 11 → Fin 3) : Prop :=
  colour 0 = frame 0 ∧
  colour 1 = frame 1 ∧
  colour 3 = frame (boolSignalColour (bits 0)) ∧
  colour 4 = frame (boolSignalColour (bits 1)) ∧
  colour 5 = frame (boolSignalColour (bits 2))

instance (frame : Equiv.Perm (Fin 3)) (bits : Fin 3 → Bool)
    (colour : Fin 11 → Fin 3) :
    Decidable (OneInThreeClauseFivePortsMatch frame bits colour) := by
  unfold OneInThreeClauseFivePortsMatch
  infer_instance

end SymPlGH.Problem
