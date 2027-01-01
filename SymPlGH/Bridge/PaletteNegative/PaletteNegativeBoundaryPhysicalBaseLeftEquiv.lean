module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseRightEquiv
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftCount

/-!
# Exhaustive original left-vertex roster

With no new left signatures, every original left vertex belongs to the
base palette and survives physical substitution. Conversely, no original
right vertex has a false-side label. The equivalence retains literal
source variable indices, including isolated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))

/-- The original false-side physical base vertices are exactly the
source left rows, in their original numeric order. -/
noncomputable def canonicalBaseLeftVertex
    (index : Fin input.val.left.length) :
      {old : PhysicalBaseVertex P [] newRight
        (canonicalExtendedHost P [] newRight input) //
        ((canonicalExtendedHost P [] newRight input).code.signatureCode old.1).1 =
          false} := by
    let old : PhysicalBaseVertex P [] newRight
        (canonicalExtendedHost P [] newRight input) := by
      refine ⟨Fin.castAdd input.val.right.length index, ?_⟩
      change ¬ IsForeignLabel P.palette
        (closedVertexLabel input.val
          (Fin.castAdd input.val.right.length index))
      rw [closedVertexLabel_left]
      exact canonicalExtendedHost_left_base P newRight input
        (input.val.left.get index) (List.get_mem input.val.left index)
    refine ⟨old, ?_⟩
    change (closedVertexLabel input.val
      (Fin.castAdd input.val.right.length index)).1 = false
    simp
theorem canonicalBaseLeftVertex_bijective :
    Function.Bijective (canonicalBaseLeftVertex P newRight input) := by
  constructor
  · intro first second heq
    apply Fin.ext
    have hval := congrArg (fun old :
      {old : PhysicalBaseVertex P [] newRight
        (canonicalExtendedHost P [] newRight input) //
        ((canonicalExtendedHost P [] newRight input).code.signatureCode old.1).1 =
          false} => old.1.1.val) heq
    exact hval
  · intro old
    have hside : (closedVertexLabel input.val old.1.1).1 = false := old.2
    have hlt : old.1.1.val < input.val.left.length :=
      Fin.addCases
        (motive := fun vertex =>
          (closedVertexLabel input.val vertex).1 = false →
            vertex.val < input.val.left.length)
        (fun index _ => by simp)
        (fun index h => by
          simp only [closedVertexLabel_right, Bool.true_eq_false] at h)
        old.1.1 hside
    refine ⟨⟨old.1.1.val, hlt⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Fin.ext
    rfl

/-- The bijection retains literal source variable indices. -/
noncomputable def canonicalBaseLeftVertexEquiv :
    Fin input.val.left.length ≃
      {old : PhysicalBaseVertex P [] newRight
        (canonicalExtendedHost P [] newRight input) //
        ((canonicalExtendedHost P [] newRight input).code.signatureCode old.1).1 =
          false} :=
  Equiv.ofBijective (canonicalBaseLeftVertex P newRight input)
    (canonicalBaseLeftVertex_bijective P newRight input)

/-- The base left vertices of the canonical extension are as many as the left rows of the input. -/
theorem canonicalBaseLeftVertex_card :
    Fintype.card {old : PhysicalBaseVertex P [] newRight
        (canonicalExtendedHost P [] newRight input) //
        ((canonicalExtendedHost P [] newRight input).code.signatureCode old.1).1 =
          false} = input.val.left.length := by
  rw [Fintype.card_congr
    (canonicalBaseLeftVertexEquiv P newRight input).symm]
  simp

end SymPlGH.Bridge
