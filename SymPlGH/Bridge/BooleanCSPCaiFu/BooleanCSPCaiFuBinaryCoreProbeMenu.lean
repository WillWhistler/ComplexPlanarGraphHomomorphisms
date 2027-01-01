module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPhysicalPortProduct

/-!
# Choosing the compatible binary core's physical unary probes

Every tail port uses one of the four weights `1`, `a`, `b`, or `c`.
A finite menu of projectively normalized unary probes therefore
supplies a realized probe, with nonzero scale, at every physical port.
The realization predicate can be actual unary boundary membership in
the planar application.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Choose one scaled unary table for every physical tail port from a
menu covering the four possible compatible-case weights. The proof
keeps the nonzero scalar and the exact table law at each port. -/
theorem caiFuPhysicalUnaryProbes_of_menu
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (a b c : K)
    (hweights : ∀ block,
      (initial block = a ∨ initial block = b ∨
        initial block = c) ∧
      initial block ≠ 0 ∧
      (final block = a ∨ final block = b ∨
        final block = c))
    (realized : (Fin 2 → K) → Prop)
    (hmenu : ∀ w : K, w = 1 ∨ w = a ∨ w = b ∨ w = c →
      ∃ (probe : Fin 2 → K) (scalar : K),
        realized probe ∧ scalar ≠ 0 ∧
          ∀ state : Fin 2,
            probe state = scalar *
              (if state = 0 then 1 else w)) :
    ∃ (probe : Port → Fin 2 → K) (scalar : Port → K),
      (∀ port, realized (probe port)) ∧
      (∀ port, scalar port ≠ 0) ∧
      (∀ port state,
        probe port state = scalar port *
          (if state = 0 then 1 else
            caiFuPhysicalUnaryWeight partition retained
              anchor initial final port)) := by
  classical
  have hchoices : ∀ port : Port,
      ∃ (probe : Fin 2 → K) (scalar : K),
        realized probe ∧ scalar ≠ 0 ∧
          ∀ state : Fin 2,
            probe state = scalar *
              (if state = 0 then 1 else
                caiFuPhysicalUnaryWeight partition retained
                  anchor initial final port) := by
    intro port
    exact hmenu _ (caiFuPhysicalUnaryWeight_memPalette
      partition retained anchor initial final a b c
      hweights port)
  choose probe scalar hprobe using hchoices
  exact ⟨probe, scalar,
    (fun port => (hprobe port).1),
    (fun port => (hprobe port).2.1),
    (fun port state => (hprobe port).2.2 state)⟩

end SymPlGH.Bridge
