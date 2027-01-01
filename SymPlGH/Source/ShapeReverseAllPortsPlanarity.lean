module

public import SymPlGH.Diagram.CodeReverseVertexPorts
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapReverseRotationMarked
public import SymPlGH.Source.OrientedCyclePairing

/-!
# Reflection of ordered half-edge shapes

Reverse each ordered vertex row and the whole boundary row. This
keeps the literal pairing and reverses the canonical rotation on
every flag. The reflection preserves componentwise total genus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Source

/-- Reflect all ordered port rows, keeping the original flags and the
original edge-pairing table. -/
abbrev reverseAllPorts (code : ShapeCode) : ShapeCode :=
  { code with
    attach := fun flag => (code.attach flag).map id Fin.rev
    portFlag := fun v p => code.portFlag v (Fin.rev p)
    boundaryFlag := fun b => code.boundaryFlag (Fin.rev b) }

/-- Reversing all port orders keeps a shape well formed. -/
theorem reverseAllPorts_wellFormed (code : ShapeCode) (well : code.WellFormed) :
    code.reverseAllPorts.WellFormed :=
  code.reverseVertexPorts.reverseBoundary_wellFormed
    (code.reverseVertexPorts_wellFormed well)

/-- Reversing all ports reverses the port order at each vertex. -/
@[simp] theorem reverseAllPorts_portFlag (code : ShapeCode)
    (v : Fin code.vertexCount) (p : Fin (code.arity v)) :
    code.reverseAllPorts.portFlag v p = code.portFlag v (Fin.rev p) := rfl

/-- Reversing all ports reverses the boundary order. -/
@[simp] theorem reverseAllPorts_boundaryFlag (code : ShapeCode)
    (b : Fin code.boundaryCount) :
    code.reverseAllPorts.boundaryFlag b = code.boundaryFlag (Fin.rev b) := rfl

/-- Reversing all ports inverts the canonical rotation. -/
theorem canonicalRotation_reverseAllPorts (code : ShapeCode) (well : code.WellFormed) :
    canonicalRotation code.reverseAllPorts (code.reverseAllPorts_wellFormed well) =
      (canonicalRotation code well).symm := by
  apply Equiv.ext
  intro flag
  obtain ⟨slot, rfl⟩ := (flagSlotEquiv code well).surjective flag
  apply (canonicalRotation code well).injective
  rw [Equiv.apply_symm_apply]
  cases slot with
  | inl vp =>
    obtain ⟨vertex, port⟩ := vp
    simp only [flagSlotEquiv_apply_port]
    have h := canonicalRotation_port code.reverseAllPorts
      (code.reverseAllPorts_wellFormed well) vertex (Fin.rev port)
    rw [reverseAllPorts_portFlag, Fin.rev_rev, reverseAllPorts_portFlag,
      Permutation.finRotate_symm_apply_rev, Fin.rev_rev] at h
    rw [h, canonicalRotation_port, Equiv.symm_apply_apply]
  | inr port =>
    simp only [flagSlotEquiv_apply_boundary]
    have h := canonicalRotation_boundary code.reverseAllPorts
      (code.reverseAllPorts_wellFormed well) (Fin.rev port)
    rw [reverseAllPorts_boundaryFlag, Fin.rev_rev, reverseAllPorts_boundaryFlag,
      Permutation.finRotate_symm_apply_rev, Fin.rev_rev] at h
    rw [h, canonicalRotation_boundary, Equiv.symm_apply_apply]

/-- The original and reflected map share the same numbering of every
dart. Only the canonical rotation is inverted. -/
theorem canonicalMap_reverseAllPorts (code : ShapeCode) (well : code.WellFormed) :
    canonicalMap code.reverseAllPorts (code.reverseAllPorts_wellFormed well) =
      (canonicalMap code well).reverseRotation
        (Source.ShapeCode.canonicalMap_wellFormed code well) := by
  have old := Source.ShapeCode.canonicalMap_rotationPermutation_eq_canonicalRotation code well
  have rotations := (canonicalRotation_reverseAllPorts code well).trans
    (congrArg (fun rotation : Equiv.Perm (Fin code.flag_count) => rotation.symm) old).symm
  exact congrArg (fun rotation : Equiv.Perm (Fin code.flag_count) =>
    MapCode.mk code.flag_count rotation code.pairing) rotations

/-- Ordered reflection preserves componentwise outer planarity. -/
theorem reverseAllPorts_planar (code : ShapeCode) (well : code.WellFormed)
    (plane : (canonicalMap code well).HasTotalGenus 0) :
    (canonicalMap code.reverseAllPorts (code.reverseAllPorts_wellFormed well)).HasTotalGenus 0 := by
  rw [canonicalMap_reverseAllPorts]
  exact (canonicalMap code well).reverseRotation_isPlanar plane

end SymPlGH.Diagram.ShapeCode
