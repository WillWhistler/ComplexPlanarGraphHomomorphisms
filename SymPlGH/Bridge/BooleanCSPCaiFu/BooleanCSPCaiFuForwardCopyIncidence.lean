module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardIncidenceValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernaryProduct
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
/-!
# Direct copy-network host for arbitrary finite planar CSP languages

The encoded incidence source already includes an ordered planar
rotation at every variable. Relabeling its left rows by arity turns
that same physical code into a bounded direct-copy Holant host. The
right language is arbitrary and finite. The bound depends on the
particular input and is therefore a semantic host, not a fixed target
for a uniform complexity reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The input-paid finite direct-copy palette for a fixed right
language and one maximum arity. -/
def caiFuBoundedCopyPresentation
    (P : Presentation 2) (maxArity : ℕ) : Presentation 2 :=
  { P with palette :=
      caiFuBoundedCopyPalette P.palette.right maxArity }

/-- The forward encoded incidence code, with direct copy tensors on
its left vertices and the original arbitrary finite language on its
right vertices, is a genuine planar host. -/
def caiFuForwardCopyPlaneInput
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    PlaneInput
      (caiFuBoundedCopyPresentation P
        (caiFuForwardIncidenceSource P input).val.edgeCount) := by
  let forward := caiFuForwardIncidenceSource P input
  exact ⟨caiFuLeftArityRelabel forward.val,
    ⟨caiFuLeftArityRelabel_copyWellFormed
      P.palette.right forward,
      caiFuLeftArityRelabel_isPlane
        forward.val forward.property.plane⟩⟩

/-- The direct-copy planar host has exactly the original CSP value.
This is uniform in the finite right language and includes isolated
variables, nullary constraints and repeated variables in a scope. -/
theorem caiFuForwardCopyPlaneInput_value
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    planarHolantTarget
        (caiFuBoundedCopyPresentation P
          (caiFuForwardIncidenceSource P input).val.edgeCount)
        (caiFuForwardCopyPlaneInput P input) =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right) input := by
  change holant
      (caiFuBoundedCopyPalette P.palette.right
        (caiFuForwardIncidenceSource P input).val.edgeCount)
      (caiFuLeftArityRelabel
        (caiFuForwardIncidenceSource P input).val) = _
  rw [← caiFuEQcRawValue_copyHolant P
    (caiFuForwardIncidenceSource P input)]
  change (2 : P.K) ^
      (caiFuForwardIncidenceCode P input).left.length *
      caiFuEQcRawValue _
        (caiFuForwardIncidenceSource P input) = _
  rw [caiFuForwardIncidenceCode_left_length P input]
  exact caiFuForwardIncidence_exactValue P input

end SymPlGH.Bridge
