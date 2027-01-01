module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRawGeometry

/-!
# Simultaneous whole-row reindexing of a physical RawCode

The edge names and the ordered ports inside each row stay fixed.
Independent permutations of the two vertex shores change only row
addresses. This is the generic transport used when a physical gadget
printer adopts the mixed CSP writer's variable and constraint order.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Move complete left and right rows to their target indices. -/
def RawCode.permuteWholeRows (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) : RawCode where
  edgeCount := code.edgeCount
  left := List.ofFn fun target : Fin code.left.length =>
    code.left.get (leftPerm.symm target)
  right := List.ofFn fun target : Fin code.right.length =>
    code.right.get (rightPerm.symm target)

/-- Permuting whole rows keeps the number of edges. -/
@[simp] theorem RawCode.permuteWholeRows_edgeCount
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    (code.permuteWholeRows leftPerm rightPerm).edgeCount =
      code.edgeCount := rfl

/-- Permuting whole rows keeps the number of left rows. -/
@[simp] theorem RawCode.permuteWholeRows_left_length
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    (code.permuteWholeRows leftPerm rightPerm).left.length =
      code.left.length := by
  simp [RawCode.permuteWholeRows]

/-- Permuting whole rows keeps the number of right rows. -/
@[simp] theorem RawCode.permuteWholeRows_right_length
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    (code.permuteWholeRows leftPerm rightPerm).right.length =
      code.right.length := by
  simp [RawCode.permuteWholeRows]

/-- The target row at the image of an original left-row index is the
same row, including its label and ordered ports. -/
theorem RawCode.permuteWholeRows_left_get
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (row : Fin code.left.length) :
    (code.permuteWholeRows leftPerm rightPerm).left.get
      (Fin.cast
        (code.permuteWholeRows_left_length leftPerm rightPerm).symm
        (leftPerm row)) = code.left.get row := by
  simp only [RawCode.permuteWholeRows, List.get_ofFn]
  apply congrArg code.left.get
  apply leftPerm.injective
  simp only [Equiv.apply_symm_apply]
  apply Fin.ext
  rfl

/-- The target row at the image of an original right-row index is the
same row, including its label and ordered ports. -/
theorem RawCode.permuteWholeRows_right_get
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (row : Fin code.right.length) :
    (code.permuteWholeRows leftPerm rightPerm).right.get
      (Fin.cast
        (code.permuteWholeRows_right_length leftPerm rightPerm).symm
        (rightPerm row)) = code.right.get row := by
  simp only [RawCode.permuteWholeRows, List.get_ofFn]
  apply congrArg code.right.get
  apply rightPerm.injective
  simp only [Equiv.apply_symm_apply]
  apply Fin.ext
  rfl

/-- Permuting whole rows permutes the left rows. -/
theorem RawCode.permuteWholeRows_left_perm
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    (code.permuteWholeRows leftPerm rightPerm).left.Perm
      code.left := by
  change (List.ofFn fun target : Fin code.left.length =>
    code.left.get (leftPerm.symm target)).Perm code.left
  simpa only [List.ofFn_get, Function.comp_def] using
    Equiv.Perm.ofFn_comp_perm leftPerm.symm code.left.get

/-- Permuting whole rows permutes the right rows. -/
theorem RawCode.permuteWholeRows_right_perm
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    (code.permuteWholeRows leftPerm rightPerm).right.Perm
      code.right := by
  change (List.ofFn fun target : Fin code.right.length =>
    code.right.get (rightPerm.symm target)).Perm code.right
  simpa only [List.ofFn_get, Function.comp_def] using
    Equiv.Perm.ofFn_comp_perm rightPerm.symm code.right.get

/-- Whole-row reindexing retains each edge's left incidence count. -/
theorem RawCode.permuteWholeRows_left_count
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (edge : Fin code.edgeCount) :
    (sidePorts (code.permuteWholeRows leftPerm rightPerm).left).count
      edge = (sidePorts code.left).count edge :=
  Bridge.sidePorts_count_of_rowPerm _ _
    (code.permuteWholeRows_left_perm leftPerm rightPerm) edge

/-- Whole-row reindexing retains each edge's right incidence count. -/
theorem RawCode.permuteWholeRows_right_count
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (edge : Fin code.edgeCount) :
    (sidePorts (code.permuteWholeRows leftPerm rightPerm).right).count
      edge = (sidePorts code.right).count edge :=
  Bridge.sidePorts_count_of_rowPerm _ _
    (code.permuteWholeRows_right_perm leftPerm rightPerm) edge

/-- The original rotation and Euler certificate remain valid after
both vertex shores are renumbered. -/
theorem RawCode.permuteWholeRows_isPlane
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (hplane : code.IsPlane) :
    (code.permuteWholeRows leftPerm rightPerm).IsPlane := by
  have hleft := Bridge.isPlane_withLeftRows_of_perm code
    (code.permuteWholeRows leftPerm rightPerm).left
    (code.permuteWholeRows_left_perm leftPerm rightPerm) hplane
  have hright := Bridge.isPlane_withRightRows_of_perm
    ({ code with left := (code.permuteWholeRows leftPerm rightPerm).left } : RawCode)
    (code.permuteWholeRows leftPerm rightPerm).right
    (by simpa [RawCode.permuteWholeRows] using
      code.permuteWholeRows_right_perm leftPerm rightPerm) hleft
  exact hright

end SymPlGH.Statement
