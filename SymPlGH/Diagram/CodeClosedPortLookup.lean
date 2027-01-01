module

public import SymPlGH.Diagram.CodePairingWireEnumeration
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Semiconj

/-!
# Computable ordered ports of a closed numeric shape

The port tables of a closed well-formed shape enumerate every flag
exactly once. A list index therefore recovers the vertex and local
port of any flag without using choice. Combining this lookup with
the canonical pairing-orbit list supplies both ordered ends of each
numeric wire, including self-loops and parallel wires. Palette
labels, sorts and variances are separate decoder data.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- One ordered vertex/port coordinate in a numeric shape. -/
abbrev OrderedPort (code : ShapeCode) :=
  (vertex : Fin code.vertexCount) × Fin (code.arity vertex)

/-- The row-major list of actual vertex port flags. -/
def orderedPortFlagList (code : ShapeCode) : List (Fin code.flag_count) :=
  List.ofFn (fun position : Fin code.portCount =>
    let port : code.OrderedPort := finSigmaFinEquiv.symm position
    code.portFlag port.1 port.2)

/-- The ordered port flag list has one entry per port. -/
@[simp] theorem orderedPortFlagList_length (code : ShapeCode) :
    code.orderedPortFlagList.length = code.portCount := by
  simp [orderedPortFlagList]

/-- The ordered port flag list lists the port flags in order. -/
theorem orderedPortFlagList_get
    (code : ShapeCode) (port : code.OrderedPort) :
    code.orderedPortFlagList.get
      (Fin.cast code.orderedPortFlagList_length.symm
        (finSigmaFinEquiv port)) =
      code.portFlag port.1 port.2 := by
  simp only [orderedPortFlagList, List.get_ofFn]
  apply congrArg (fun q : code.OrderedPort => code.portFlag q.1 q.2)
  let e : code.OrderedPort ≃ Fin code.portCount := finSigmaFinEquiv
  conv_rhs => rw [← e.symm_apply_apply port]
  change e.symm _ = e.symm (e port)
  refine congrArg e.symm ?_
  apply Fin.ext
  rfl

/-- Distinct dependent ordered ports have distinct physical flags. -/
theorem orderedPortFlag_injective
    (code : ShapeCode) (hwell : code.WellFormed) :
    Function.Injective
      (fun port : code.OrderedPort => code.portFlag port.1 port.2) := by
  rintro ⟨first, firstPort⟩ ⟨second, secondPort⟩ hflag
  have hvertex : first = second := by
    have h := congrArg code.attach hflag
    simpa [hwell.attach_portFlag] using h
  cases hvertex
  have hport : firstPort = secondPort :=
    hwell.portFlag_injective first hflag
  cases hport
  rfl

/-- In a closed shape, every physical flag occurs in the row-major
port word. -/
theorem flag_mem_orderedPortFlagList
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (flag : Fin code.flag_count) :
    flag ∈ code.orderedPortFlagList := by
  obtain ⟨vertex, port, hflag⟩ :=
    code.closed_flag_is_port hwell hclosed flag
  have hmem := List.get_mem code.orderedPortFlagList
    (Fin.cast code.orderedPortFlagList_length.symm
      (finSigmaFinEquiv (⟨vertex, port⟩ : code.OrderedPort)))
  rw [code.orderedPortFlagList_get, hflag] at hmem
  exact hmem

/-- The row-major position of a closed shape's physical flag. -/
def flagPortPosition
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (flag : Fin code.flag_count) : Fin code.portCount :=
  ⟨code.orderedPortFlagList.idxOf flag,
    by
      simpa only [code.orderedPortFlagList_length] using
        List.idxOf_lt_length_of_mem
          (code.flag_mem_orderedPortFlagList hwell hclosed flag)⟩

/-- Computably recover a flag's ordered vertex and local port. -/
def closedPortOfFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (flag : Fin code.flag_count) : code.OrderedPort :=
  finSigmaFinEquiv.symm (code.flagPortPosition hwell hclosed flag)

/-- The computed ordered port has the requested physical flag. -/
theorem closedPortOfFlag_flag
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (flag : Fin code.flag_count) :
    code.portFlag (code.closedPortOfFlag hwell hclosed flag).1
      (code.closedPortOfFlag hwell hclosed flag).2 = flag := by
  let position := code.flagPortPosition hwell hclosed flag
  let port := code.closedPortOfFlag hwell hclosed flag
  have hget : code.orderedPortFlagList.get
      (Fin.cast code.orderedPortFlagList_length.symm position) = flag := by
    exact List.idxOf_get
      (List.idxOf_lt_length_of_mem
        (code.flag_mem_orderedPortFlagList hwell hclosed flag))
  have hposition : finSigmaFinEquiv port = position := by
    exact finSigmaFinEquiv.apply_symm_apply position
  have hport := code.orderedPortFlagList_get port
  rw [hposition] at hport
  exact hport.symm.trans hget

/-- Looking up a port's flag recovers that exact ordered port. -/
theorem closedPortOfFlag_portFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (port : code.OrderedPort) :
    code.closedPortOfFlag hwell hclosed (code.portFlag port.1 port.2) = port := by
  apply code.orderedPortFlag_injective hwell
  exact code.closedPortOfFlag_flag hwell hclosed _

end SymPlGH.Diagram.ShapeCode
