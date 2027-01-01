module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRaw
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNegativeBoundaryNumericQuery

/-!
# Numbered circle and right-row geometry of an all-negative CSP gadget

The exact generic substitution uses occurrence-major right rows and
allocates one internal variable for each free gadget circle in each
source occurrence. This module records those numeric positions and
proves that every circle position is absent from every copied right
constraint port. It does not assign a planar rotation to the new map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

variable {F : Type} [Field F] {d n : ℕ}

/-- Add the isolated left vertices that represent free gadget circles
without changing any edge name or right-row port order. -/
def appendIsolatedLeftRows (code : RawCode) (count : ℕ) : RawCode where
  edgeCount := code.edgeCount
  left := code.left ++ List.replicate count ⟨0, []⟩
  right := code.right

/-- Appending isolated left rows adds `count` left rows. -/
@[simp] theorem appendIsolatedLeftRows_left_length
    (code : RawCode) (count : ℕ) :
    (appendIsolatedLeftRows code count).left.length =
      code.left.length + count := by
  simp [appendIsolatedLeftRows]

/-- Appending isolated left rows keeps the right rows. -/
@[simp] theorem appendIsolatedLeftRows_right
    (code : RawCode) (count : ℕ) :
    (appendIsolatedLeftRows code count).right = code.right := rfl

/-- Isolated padding preserves the complete left-edge port multiset. -/
theorem appendIsolatedLeftRows_sidePorts
    (code : RawCode) (count : ℕ) :
    sidePorts (appendIsolatedLeftRows code count).left =
      sidePorts code.left := by
  simp [appendIsolatedLeftRows, sidePorts, List.flatMap_append]

/-- A planar rotation is unchanged by isolated left-vertex padding. -/
theorem appendIsolatedLeftRows_isPlane
    (code : RawCode) (count : ℕ)
    (hplane : code.IsPlane) :
    (appendIsolatedLeftRows code count).IsPlane := by
  obtain ⟨rotation, hmatches, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · constructor
    · intro row hrow port
      rcases List.mem_append.mp hrow with h | h
      · exact hmatches.1 row h port
      · have hempty : row.ports = [] := by
          obtain ⟨_, _, rfl⟩ := List.mem_replicate.mp h
          rfl
        simp [hempty] at port
        exact Fin.elim0 port
    · exact hmatches.2
  · have hactive :
        activeVertexCount (appendIsolatedLeftRows code count) =
          activeVertexCount code := by
      simp [activeVertexCount, appendIsolatedLeftRows,
        List.filter_append]
    rw [hactive]
    change (activeVertexCount code : ℤ) -
      (code.edgeCount : ℤ) +
      (orbitCount code (facePerm code rotation) : ℤ) =
        2 * (componentCount code rotation : ℤ)
    exact heuler

/-- Reordering whole left rows preserves the same embedded rotation
system. This lets circle rows be interleaved with each occurrence's
left-vertex rows to match the generic writer's numeric indices. -/
theorem isPlane_withLeftRows_of_perm
    (code : RawCode) (rows : List (Row code.edgeCount))
    (hperm : rows.Perm code.left)
    (hplane : code.IsPlane) :
    ({ code with left := rows } : RawCode).IsPlane := by
  obtain ⟨rotation, hmatches, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · constructor
    · intro row hrow port
      exact hmatches.1 row ((hperm.mem_iff).mp hrow) port
    · exact hmatches.2
  · have hactive :
        activeVertexCount ({ code with left := rows } : RawCode) =
          activeVertexCount code := by
      unfold activeVertexCount
      have hfiltered := hperm.filter
        (fun row => !row.ports.isEmpty)
      have hlen := hfiltered.length_eq
      simpa only using congrArg
        (fun k => k + (code.right.filter
          (fun row => !row.ports.isEmpty)).length) hlen
    rw [hactive]
    change (activeVertexCount code : ℤ) -
      (code.edgeCount : ℤ) +
      (orbitCount code (facePerm code rotation) : ℤ) =
        2 * (componentCount code rotation : ℤ)
    exact heuler

/-- Reordering whole right rows also preserves planarity. The
permutation for an all-negative substitution must send each physical
right vertex to `openCSPRightSlot occ right`. -/
theorem isPlane_withRightRows_of_perm
    (code : RawCode) (rows : List (Row code.edgeCount))
    (hperm : rows.Perm code.right)
    (hplane : code.IsPlane) :
    ({ code with right := rows } : RawCode).IsPlane := by
  obtain ⟨rotation, hmatches, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · constructor
    · exact hmatches.1
    · intro row hrow port
      exact hmatches.2 row ((hperm.mem_iff).mp hrow) port
  · have hactive :
        activeVertexCount ({ code with right := rows } : RawCode) =
          activeVertexCount code := by
      unfold activeVertexCount
      have hfiltered := hperm.filter
        (fun row => !row.ports.isEmpty)
      have hlen := hfiltered.length_eq
      simpa only using congrArg
        (fun k => (code.left.filter
          (fun row => !row.ports.isEmpty)).length + k) hlen
    rw [hactive]
    change (activeVertexCount code : ℤ) -
      (code.edgeCount : ℤ) +
      (orbitCount code (facePerm code rotation) : ℤ) =
        2 * (componentCount code rotation : ℤ)
    exact heuler

/-- Explicit first stage of the all-negative raw incidence builder:
one zero-port left row per copied free circle. The later row
permutation places these rows at their exact generic-writer indices. -/
def PaletteFormalBoundary.padCopiedCircles
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (physical : RawCode) : RawCode :=
  appendIsolatedLeftRows physical
    (source.val.constraints.length * diagram.gadget.shape.circles)

/-- Padding copied circles adds to the physical left rows the diagram's closed circles once per
    source constraint. -/
@[simp] theorem PaletteFormalBoundary.padCopiedCircles_left_length
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (physical : RawCode) :
    (diagram.padCopiedCircles source physical).left.length =
      physical.left.length + source.val.constraints.length *
        diagram.gadget.shape.circles := by
  simp [PaletteFormalBoundary.padCopiedCircles]

/-- Padding copied circles keeps the code plane. -/
theorem PaletteFormalBoundary.padCopiedCircles_isPlane
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (physical : RawCode) (hplane : physical.IsPlane) :
    (diagram.padCopiedCircles source physical).IsPlane :=
  appendIsolatedLeftRows_isPlane physical _ hplane

/-- The circle padding repairs exactly the variable-count mismatch
identified by `reverseIncidence_ne_openCSPSubstitution_of_circles`. -/
theorem PaletteFormalBoundary.padCopiedCircles_variableCount
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (physical : RawCode)
    (hleftRows : physical.left.length =
      source.val.variableCount + source.val.constraints.length *
        Fintype.card {vertex : Fin diagram.gadget.shape.vertexCount //
          (diagram.cert.labels vertex).1 = false}) :
    (diagram.padCopiedCircles source physical).left.length =
      (openCSPSubstitutionRawCode source
        diagram.toOpenCSPWitness).variableCount := by
  rw [diagram.padCopiedCircles_left_length, hleftRows]
  have hcount := diagram.openCSPSubstitutionVariableCount_eq source
  change _ = openCSPSubstitutionVariableCount source.val
    diagram.toOpenCSPWitness
  rw [hcount, Nat.mul_add]
  omega

/-- Whole-row permutation preserves the number of ports carrying
each physical edge. This handles parallel edges and repeated CSP
variables without a simple-graph assumption. -/
theorem sidePorts_count_of_rowPerm
    {edges : ℕ} (rows base : List (Row edges))
    (hperm : rows.Perm base) (edge : Fin edges) :
    (sidePorts rows).count edge = (sidePorts base).count edge := by
  have hports : (sidePorts rows).Perm (sidePorts base) := by
    unfold sidePorts
    exact hperm.flatMap (by intro row hrow; exact List.Perm.refl _)
  exact hports.count edge

/-- The literal generic-writer variable index for one occurrence's
isolated free-circle variable. -/
noncomputable def PaletteFormalBoundary.openCSPCircleVariableIndex
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (circle : Fin diagram.gadget.shape.circles) :
    Fin (openCSPSubstitutionVariableCount source.val
      diagram.toOpenCSPWitness) :=
  openCSPSubstitutionVariable source diagram.toOpenCSPWitness
    occ (Sum.inr (Sum.inr circle))

/-- The open CSP variable of a circle at an occurrence comes after the source variables, at the
    position of that occurrence and circle among the internal variables. -/
@[simp] theorem PaletteFormalBoundary.openCSPCircleVariableIndex_eq
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (circle : Fin diagram.gadget.shape.circles) :
    diagram.openCSPCircleVariableIndex source occ circle =
      Fin.natAdd source.val.variableCount
        (finProdFinEquiv
          (occ, (Fintype.equivFin diagram.toOpenCSPWitness.Internal)
            (Sum.inr circle))) := rfl

/-- The semantic right-port owner cannot be a vertex-free circle. -/
theorem PaletteFormalBoundary.toOpenCSPWitness_variableAt_ne_circle
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : diagram.toOpenCSPWitness.Constraint)
    (port : Fin ((languageOfList palette.right).arity
      (diagram.toOpenCSPWitness.label right)))
    (circle : Fin diagram.gadget.shape.circles) :
    diagram.toOpenCSPWitness.variableAt right port ≠
      Sum.inr (Sum.inr circle) := by
  intro heq
  have hvalid := diagram.rightPortOwner_valid right
    (Fin.rev (Fin.cast (diagram.rightCSPLabel_arity right) port))
  change diagram.rightPortOwner right
    (Fin.rev (Fin.cast (diagram.rightCSPLabel_arity right) port)) =
      Sum.inr (Sum.inr circle) at heq
  rw [heq] at hvalid
  exact hvalid

/-- Explicit occurrence-major slot of a physical gadget right vertex.
This is the required permutation target for any physical substitution
whose right vertices have a different insertion order. -/
noncomputable def PaletteFormalBoundary.openCSPRightSlot
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (right : diagram.toOpenCSPWitness.Constraint) :
    Fin (openCSPSubstitutionConstraintCount source.val
      diagram.toOpenCSPWitness) :=
  finProdFinEquiv
    (occ, (Fintype.equivFin diagram.toOpenCSPWitness.Constraint) right)

/-- The substitution constraint equivalence sends the right slot of an occurrence and a right
    vertex back to that pair. -/
@[simp] theorem PaletteFormalBoundary.openCSPRightSlot_equiv
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (right : diagram.toOpenCSPWitness.Constraint) :
    openCSPSubstitutionConstraintEquiv source.val
        diagram.toOpenCSPWitness
        (diagram.openCSPRightSlot source occ right) =
      (occ, right) := by
  change (Equiv.prodCongr (Equiv.refl _)
      (Fintype.equivFin diagram.toOpenCSPWitness.Constraint).symm)
      (finProdFinEquiv.symm
        (finProdFinEquiv
          (occ, (Fintype.equivFin
            diagram.toOpenCSPWitness.Constraint) right))) = _
  rw [Equiv.symm_apply_apply]
  simp

end SymPlGH.Bridge
