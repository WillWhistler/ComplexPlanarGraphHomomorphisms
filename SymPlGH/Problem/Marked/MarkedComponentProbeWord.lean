module

public import SymPlGH.Problem.Marked.MarkedRootTyping

/-!
# Ordered typed component probe words

Every emitted probe uses the same original numeric root. The final
query gathers the reserved domain tail once, after all appended marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient SymPlGH.TwoSorted
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.PrescribedDomains
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [CommSemiring K] {b u : ℕ}
variable {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}

/-- Marked probes on a shore. -/
abbrev MarkedProbeOn (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop) (shore : Fin 2) :=
  {probe : MarkedProbe b (u + 2) // HasMarkedRoot B T shore (probe.root.val, probe.code)}

/-- The value of a marked root on a sector. -/
def markedRootValue (M : Fin b → Matrix C C K) (U : Fin u → C → K) (classOf : C → I) (sector : I)
    (p : ℕ × MixedCode) : K :=
  if root : p.1 < p.2.vertices then markedAtRoot M U classOf sector p.2 ⟨p.1, root⟩ else 0

/-- The marked root value at a sector of a pair `(root, code)` with a valid root is the marked
    value of the code at that root vertex. -/
@[simp] theorem markedRootValue_at (M : Fin b → Matrix C C K) (U : Fin u → C → K) (classOf : C → I) (sector : I)
    (p : ℕ × MixedCode) (live : p.1 < p.2.vertices) :
    markedRootValue M U classOf sector p = markedAtRoot M U classOf sector p.2 ⟨p.1, live⟩ :=
  dite_eq_left live

end SymPlGH.MixedRootedClass
