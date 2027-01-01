module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalAllGeneratedScopes
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCopyNetworkReverseValue

/-!
# Complete right constraints from physical port readout

An exact label, scope length, and optional readout at every ordered
port determine the entire recovered RawConstraint. This isolates the
list reconstruction needed by the mixed physical printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Reconstruct a raw constraint from its label and every ordered
scope entry. The optional form matches the checked physical printer. -/
theorem rawConstraint_eq_of_scopeAt
    (actual target : RawConstraint)
    (hlabel : actual.label = target.label)
    (hlen : actual.scope.length = target.scope.length)
    (hscope : ∀ port : Fin target.scope.length,
      actual.scope[port.val]? = some target.scope[port.val]) :
    actual = target := by
  have hs : actual.scope = target.scope := by
    apply List.ext_getElem?
    intro index
    by_cases hi : index < target.scope.length
    · have h := hscope ⟨index, hi⟩
      simpa only [List.getElem?_eq_getElem hi] using h
    · have ha : index ≥ actual.scope.length := by omega
      simp [hi, ha]
  cases actual
  cases target
  simp_all

/-- The same assembly in the physical right-row index and optional
scope-readout form produced by the pairing transport. -/
theorem caiFuReverseConstraint_eq_of_physicalScopeAt
    (code : RawCode)
    (right : Fin code.right.length)
    (target : RawConstraint)
    (hlabel : (code.right.get right).label = target.label)
    (hlen : (code.right.get right).ports.length = target.scope.length)
    (hscope : ∀ port : Fin target.scope.length,
      ((caiFuReverseIncidence code.toNumeric).constraints[
        right.val]?.map fun row => row.scope[port.val]?) =
        some (some target.scope[port.val])) :
    (caiFuReverseIncidence code.toNumeric).constraints[right.val]? =
      some target := by
  rw [caiFuReverseIncidence_constraints]
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem right.isLt, Option.map_some]
  apply congrArg some
  apply rawConstraint_eq_of_scopeAt
  · exact hlabel
  · simpa [caiFuReverseConstraint] using hlen
  · intro port
    have h := hscope port
    rw [caiFuReverseIncidence_constraints] at h
    simpa only [List.getElem?_map,
      List.getElem?_eq_getElem right.isLt,
      Option.map_some, Option.some.injEq] using h

end SymPlGH.Bridge
