module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily

/-!
# Physical size accounting for fixed gadget substitution

One oriented insertion deletes one host vertex and keeps every gadget
vertex. A source-palette gadget introduces no new foreign labels, so the
foreign count drops by exactly one. These are the size invariants needed
to compile repeated substitution with a fixed finite gadget table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- A uniform vertex budget for one fixed family of realizations. Such a
budget can be read from any explicit finite table of replacement gadgets. -/
def FixedPaletteSubstitution.VertexBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) : Prop :=
  ∀ arity label
    (hvalid : PaletteLabelValid
      (P.palette.extend newLeft newRight) arity label)
    (hforeign : IsForeignLabel P.palette label),
    (family.realization arity label hvalid hforeign).gadget.shape.vertexCount ≤
      bound

private theorem le_foldr_max_of_mem (values : List ℕ) (n : ℕ)
    (hmem : n ∈ values) : n ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at hmem
  | cons value rest ih =>
      simp only [List.mem_cons] at hmem
      simp only [List.foldr_cons]
      rcases hmem with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (ih hmem).trans (Nat.le_max_right _ _)

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- One physical insertion changes the vertex count by precisely the
number of gadget vertices minus the selected host vertex. -/
theorem replaceForeign_vertexCount_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount + 1 =
      host.code.shape.vertexCount +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.vertexCount := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hshape :
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount =
        (host.code.shape.vertexCount - 1) +
          replacement.gadget.shape.vertexCount := by
    change
      (LabelledCode.insertOrientedDependent input).shape.vertexCount =
        (input.host.shape.vertexCount - 1) +
          input.gadget.shape.vertexCount
    rw [LabelledCode.insertOrientedDependent_shape]
    exact ShapeCode.substituteReversedBoundary_vertexCount
      input.host.shape input.hostWellFormed input.removed
      input.gadget.shape input.gadgetWellFormed input.interfaceEq
  have hpositive : 0 < host.code.shape.vertexCount := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le removed.val) removed.isLt
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.vertexCount =
    (host.code.shape.vertexCount - 1) +
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.vertexCount at hshape
  omega

/-- The foreign count drops by exactly one, strengthening the strict
decrease used to justify the semantic recursion. -/
theorem replaceForeign_foreignCount_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    foreignVertexCount P.palette
        (host.replaceForeign P newLeft newRight
          family removed hforeign).code + 1 =
      foreignVertexCount P.palette host.code := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hcount := foreignVertexCount_insertOrientedDependent
    P.palette input
  have hsource : PaletteSupported P.palette input.gadget :=
    replacement.plane.colorConsistent.1
  have hzero := foreignVertexCount_eq_zero_of_supported
    P.palette input.gadget hsource
  rw [hzero] at hcount
  change foreignVertexCount P.palette
      (host.replaceForeign P newLeft newRight
        family removed hforeign).code +
      (if IsForeignLabel P.palette
          (host.code.signatureCode removed) then 1 else 0) =
    foreignVertexCount P.palette host.code at hcount
  simpa only [ite_eq_left hforeign, Nat.add_zero] using hcount

/-- If every replacement has at most `bound` vertices, one physical
substitution increases the vertex count by at most `bound - 1`. -/
theorem replaceForeign_vertexCount_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.VertexBound P newLeft newRight bound)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount ≤
      host.code.shape.vertexCount + bound - 1 := by
  have hrealization := hbound _ _
    (host.plane.colorConsistent.1 removed) hforeign
  have hcount := host.replaceForeign_vertexCount_add_one
    P newLeft newRight family removed hforeign
  change (host.replacement P newLeft newRight family
    removed hforeign).gadget.shape.vertexCount ≤ bound at hrealization
  omega

end ClosedPalettePlaneCode

end SymPlGH.Bridge
