module

public import SymPlGH.Bridge.Palette.PaletteArityProfile
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Common formal generators for two palette interpretations

A formal boundary diagram records a planar shape, indexed palette labels,
and its full alternating flag and boundary-colour certificate. It is
represented here using one palette's decoded gadget, but the certificate
determines a decoding under any palette with the same indexed arities.
The two evaluation maps have exactly the two palettes' actual tensor
sets as their generator ranges. Neither map claims that an actual
diagram represents an arbitrary vector in the span.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {K L : Type} [Field K] [Field L] {d n : ℕ}
variable (first : Palette K d)
variable (colour : Fin n → Bool)

/-- One labelled planar boundary diagram with its actual colour witness.
The source tensor is determined by `first` and the target tensor by
  another palette; both use the same shape and label list. -/
structure PaletteFormalBoundary where
  gadget : OrderedGadget K d n
  planar : gadget.IsComponentwiseOuterPlane
  cert : PaletteFlagGadget first gadget
  word : cert.typedColour = colour

namespace PaletteFormalBoundary

variable {first colour}

/-- The value of a boundary under the first palette. -/
def sourceValue (diagram : PaletteFormalBoundary first colour) :
    (Fin n → Domain d) → K :=
  diagram.gadget.evaluate

/-- The value of a boundary under the second palette. -/
def targetValue (second : Palette L d)
    (diagram : PaletteFormalBoundary first colour) :
    (Fin n → Domain d) → L :=
  (diagram.cert.reinterpretedGadget second).evaluate

/-- The value of a formal boundary diagram is an actual boundary value of the palette. -/
theorem sourceValue_mem (diagram : PaletteFormalBoundary first colour) :
    diagram.sourceValue ∈ actualBoundaryValues first n colour := by
  apply (mem_actualBoundaryValues_iff first n colour _).mpr
  exact ⟨diagram.gadget, diagram.planar,
    ⟨diagram.cert, diagram.word⟩, rfl⟩

/-- The target value of a formal boundary lies in the target class. -/
theorem targetValue_mem
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second)
    (diagram : PaletteFormalBoundary first colour) :
    diagram.targetValue second ∈ actualBoundaryValues second n colour := by
  apply (mem_actualBoundaryValues_iff second n colour _).mpr
  refine ⟨diagram.cert.reinterpretedGadget second,
    diagram.cert.reinterpretedGadget_isComponentwiseOuterPlane
      second diagram.planar,
    ⟨diagram.cert.reinterpret second hprofile, ?_⟩, rfl⟩
  rw [PaletteFlagGadget.reinterpret_typedColour]
  exact diagram.word

/-- The values of formal boundary diagrams are exactly the actual boundary values. -/
theorem range_sourceValue :
    Set.range (sourceValue (first := first)
      (colour := colour)) =
      actualBoundaryValues first n colour := by
  ext value
  constructor
  · rintro ⟨diagram, rfl⟩
    exact diagram.sourceValue_mem
  · intro hvalue
    obtain ⟨gadget, hplanar, ⟨cert, hword⟩, heval⟩ :=
      (mem_actualBoundaryValues_iff first n colour value).mp hvalue
    exact ⟨⟨gadget, hplanar, cert, hword⟩, heval⟩

/-- For a palette with the same arity profile, the target values of formal boundary diagrams are
    exactly the actual boundary values of the second palette. -/
theorem range_targetValue
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second) :
    Set.range (targetValue (first := first) (colour := colour) second) =
      actualBoundaryValues second n colour := by
  ext value
  constructor
  · rintro ⟨diagram, rfl⟩
    exact diagram.targetValue_mem second hprofile
  · intro hvalue
    obtain ⟨gadget, hplanar, ⟨cert, hword⟩, heval⟩ :=
      (mem_actualBoundaryValues_iff second n colour value).mp hvalue
    let source := cert.reinterpretedGadget first
    let sourceCert := cert.reinterpret first
      (samePaletteArityProfile_symm hprofile)
    have hsourcePlanar : source.IsComponentwiseOuterPlane :=
      cert.reinterpretedGadget_isComponentwiseOuterPlane first hplanar
    have hsourceWord : sourceCert.typedColour = colour := by
      rw [PaletteFlagGadget.reinterpret_typedColour]
      exact hword
    refine ⟨⟨source, hsourcePlanar, sourceCert, hsourceWord⟩, ?_⟩
    change (sourceCert.reinterpretedGadget second).evaluate = value
    rw [PaletteFlagGadget.reinterpret_roundtrip_gadget]
    exact heval

end PaletteFormalBoundary

end SymPlGH.Bridge
