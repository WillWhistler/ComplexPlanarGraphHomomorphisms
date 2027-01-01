module

public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine
public import SymPlGH.Bridge.Challenge.ChallengeRelabel
public import SymPlGH.Statement.RelabelMachine

/-!
# Certified planar edge relabeling by an explicit image table

The finite raw machine reads one image index for each edge and performs
defaulted table lookups. The input certificate says that the image table is a
permutation; it has no role in the running-time bound. The planar constructor
from `ChallengeRelabel` supplies the valid output subtype.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A certified planar input together with a complete edge-permutation
table. -/
structure PlaneRelabelRequest {d : ℕ} (P : Presentation d) where
  raw : RawRelabelRequest
  certified :
    raw.code.WellFormed P.palette ∧ raw.code.IsPlane

/-- The plane input of a relabel request. -/
def PlaneRelabelRequest.planeInput
    {d : ℕ} {P : Presentation d}
    (request : PlaneRelabelRequest P) : PlaneInput P :=
  ⟨request.raw.code, request.certified⟩

/-- The plane input of a relabel request with its edges renamed. -/
noncomputable def PlaneRelabelRequest.relabel
    {d : ℕ} {P : Presentation d}
    (request : PlaneRelabelRequest P) : PlaneInput P :=
  planeInputRenameEdges P request.planeInput
    request.raw.permutation

/-- Package an existing mathematical permutation as an explicit table
alongside a certified planar query. -/
def PlaneRelabelRequest.ofPermutation
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    PlaneRelabelRequest P where
  raw := RawRelabelRequest.ofPermutation input.val rename
  certified := input.property

/-- The relabel request of a permutation relabels the plane input by it. -/
@[simp] theorem PlaneRelabelRequest.relabel_ofPermutation
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    (PlaneRelabelRequest.ofPermutation P input rename).relabel =
      planeInputRenameEdges P input rename := by
  apply Subtype.ext
  exact RawRelabelRequest.relabel_ofPermutation input.val rename

end SymPlGH.Bridge
