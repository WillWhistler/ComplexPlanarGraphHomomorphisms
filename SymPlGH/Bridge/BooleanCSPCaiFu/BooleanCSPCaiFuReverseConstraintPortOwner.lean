module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCopyNetworkReverseValue

/-!
# Exact reverse-incidence owner of one right port

An edge appearing at a specified right port and a specified left
port has that left row as the extracted CSP scope variable. This
keeps row and port indices explicit, including loops, repeated
variables and parallel scope entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- The scope of a reversed constraint at a port is the left row paired with it. -/
theorem caiFuReverseConstraint_scopeAt_of_pairedPorts
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (right : Fin code.right.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (left : Fin code.left.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (hpair :
      (code.right.get right).ports.get rightPort =
        (code.left.get left).ports.get leftPort) :
    ((caiFuReverseConstraint code (code.right.get right)).scope)[
        rightPort.val]? = some left.val := by
  have howner := caiFuReverseOwner_at_leftPort code hleft
    ⟨left, leftPort⟩
  have hedge : edgeAt code.left ⟨left, leftPort⟩ =
      (code.left.get left).ports.get leftPort := rfl
  rw [hedge] at howner
  simp only [caiFuReverseConstraint, List.getElem?_map,
    List.getElem?_eq_getElem rightPort.isLt, Option.map_some]
  have hpairVal : (code.right.get right).ports[rightPort.val] =
      (code.left.get left).ports[leftPort.val] := by
    simpa only [List.get_eq_getElem] using hpair
  rw [hpairVal]
  simpa only [List.get_eq_getElem] using congrArg some howner

/-- The same readout at the corresponding extracted constraint row. -/
theorem caiFuReverseIncidence_scopeAt_of_pairedPorts
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (right : Fin code.right.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (left : Fin code.left.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (hpair :
      (code.right.get right).ports.get rightPort =
        (code.left.get left).ports.get leftPort) :
    ((caiFuReverseIncidence code.toNumeric).constraints[
        right.val]?.map fun row => row.scope[rightPort.val]?) =
      some (some left.val) := by
  rw [caiFuReverseIncidence_constraints]
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem right.isLt, Option.map_some]
  exact congrArg some
    (caiFuReverseConstraint_scopeAt_of_pairedPorts code hleft
      right rightPort left leftPort hpair)

end SymPlGH.Bridge
