module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionSize

/-!
# Structural resource bounds for repeated gadget substitution

The bound covers physical vertices, flags, and free circles. It does not
bound the encoded bit length by itself; it supplies the combinatorial
invariant for the later word-level machine proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The cost of one fixed replacement includes a second copy of its
flags to pay for the interface ports that can become free circles. -/
def gadgetStructuralCost
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  code.shape.vertexCount + 2 * code.shape.flag_count +
    code.shape.circles

/-- A constant structural budget for each replacement in a fixed family. -/
def FixedPaletteSubstitution.StructuralBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) : Prop :=
  ∀ arity label
    (hvalid : PaletteLabelValid
      (P.palette.extend newLeft newRight) arity label)
    (hforeign : IsForeignLabel P.palette label),
    gadgetStructuralCost
      (family.realization arity label hvalid hforeign).gadget ≤ bound

/-- Cost at one actual label of the extended palette. -/
noncomputable def FixedPaletteSubstitution.structuralCostAt
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (side : Bool)
    (index : Fin (paletteSide
      (P.palette.extend newLeft newRight) side).length) : ℕ := by
  classical
  let label : Bool × ℕ := (side, index.val)
  if hforeign : IsForeignLabel P.palette label then
    exact gadgetStructuralCost
      (family.realization
        ((paletteSide (P.palette.extend newLeft newRight) side).get index).arity
        label ⟨index, rfl, rfl⟩ hforeign).gadget
  else
    exact 0

/-- The structural resource bounds of a fixed palette substitution. -/
noncomputable def FixedPaletteSubstitution.structuralCosts
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) : List ℕ :=
  List.ofFn (family.structuralCostAt P newLeft newRight false) ++
    List.ofFn (family.structuralCostAt P newLeft newRight true)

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

/-- Finiteness of the extended palette supplies a constant budget for
every actual replacement gadget, including its free circles. -/
theorem FixedPaletteSubstitution.exists_structuralBound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    ∃ bound, family.StructuralBound P newLeft newRight bound := by
  classical
  let costs := family.structuralCosts P newLeft newRight
  refine ⟨costs.foldr max 0, ?_⟩
  intro arity label hvalid hforeign
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  change Fin (paletteSide
    (P.palette.extend newLeft newRight) side).length at index
  change index.val = number at hindex
  subst number
  change ((paletteSide
    (P.palette.extend newLeft newRight) side).get index).arity =
      arity at harity
  subst arity
  have hmem : family.structuralCostAt P newLeft newRight
      side index ∈ costs := by
    cases side <;>
      simp [costs, FixedPaletteSubstitution.structuralCosts]
  have hle := le_foldr_max_of_mem costs _ hmem
  convert hle using 1
  simp [FixedPaletteSubstitution.structuralCostAt, hforeign]

/-- The structural bound also bounds replacement vertex count. -/
theorem FixedPaletteSubstitution.StructuralBound.vertex_bound
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound) :
    family.VertexBound P newLeft newRight bound := by
  intro arity label hvalid hforeign
  have hcost := hbound arity label hvalid hforeign
  simp only [gadgetStructuralCost] at hcost
  omega

namespace ClosedPalettePlaneCode

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- Insertion can add at most one free circle per joined interface port. -/
theorem replaceForeign_circles_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.circles ≤
      host.code.shape.circles +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.circles +
          host.code.shape.arity removed := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  let prepared := ShapeCode.prepareSubstitution
    input.host.shape input.hostWellFormed input.removed
    input.gadget.shape.reverseBoundary
    (input.gadget.shape.reverseBoundary_wellFormed
      input.gadgetWellFormed) input.interfaceEq
  have hcircles : prepared.code.circles =
      host.code.shape.circles + input.gadget.shape.circles := by
    change prepared.code.circles =
      input.host.shape.circles + input.gadget.shape.circles
    simp [prepared, ShapeCode.reverseBoundary]
  have hbound := prepared.glueInterface_circles_le
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.circles ≤
    host.code.shape.circles + input.gadget.shape.circles +
      host.code.shape.arity removed
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.circles ≤
    prepared.code.circles + host.code.shape.arity removed at hbound
  omega

/-- No insertion creates more flags than the host and gadget combined. -/
theorem replaceForeign_flagCount_le
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.flag_count ≤
      host.code.shape.flag_count +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.flag_count := by
  let input := host.replacementInput P newLeft newRight
    family removed hforeign
  have hflags :
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.flag_count =
      host.code.shape.flag_count + input.gadget.shape.flag_count -
        2 * host.code.shape.arity removed := by
    change
      (LabelledCode.insertOrientedDependent input).shape.flag_count =
        input.host.shape.flag_count + input.gadget.shape.flag_count -
          2 * input.host.shape.arity input.removed
    rw [LabelledCode.insertOrientedDependent_shape]
    exact ShapeCode.substituteReversedBoundary_flagCount
      input.host.shape input.hostWellFormed input.removed
      input.gadget.shape input.gadgetWellFormed input.interfaceEq
  change (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.flag_count ≤
    host.code.shape.flag_count + input.gadget.shape.flag_count
  omega

/-- A selected interface has at most as many ports as gadget flags. -/
theorem replacement_arity_le_flagCount
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    host.code.shape.arity removed ≤
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.flag_count := by
  let replacement := host.replacement P newLeft newRight
    family removed hforeign
  have hports := replacement.gadget.shape.portCount_add_boundaryCount_eq_flagCount
    replacement.plane.wellFormed
  have hinterface := replacement.interfaceEq
  change host.code.shape.arity removed ≤
    replacement.gadget.shape.flag_count
  omega

end ClosedPalettePlaneCode

end SymPlGH.Bridge
