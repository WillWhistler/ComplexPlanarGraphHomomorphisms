module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalBaseRight

/-!
# Exhaustive ordinary right-vertex roster of the physical host

The initial closed host has all left vertices before its right vertices.
An original true-side vertex survives the foreign-label elimination
exactly when its source right-row label belongs to the base palette.
The order equivalence here identifies that surviving roster with the
ordinary source right rows, including repeated labels and nullary rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))

/-- The ordinary source right-row subtype, indexed by its literal
position in the original right list. -/
abbrev CanonicalBaseRightIndex :=
  {index : Fin input.val.right.length //
    (input.val.right.get index).label < P.palette.right.length}

/-- The true-side part of the original physical base-vertex subtype.
These are exactly the ordinary right rows. -/
abbrev CanonicalTrueBaseVertex :=
  {old : PhysicalBaseVertex P [] newRight
      (canonicalExtendedHost P [] newRight input) //
    ((canonicalExtendedHost P [] newRight input).code.signatureCode old.1).1 =
      true}

noncomputable def canonicalBaseRightIndexToVertex
    (index : CanonicalBaseRightIndex P newRight input) :
    CanonicalTrueBaseVertex P newRight input :=
  ⟨canonicalBaseRightVertex P newRight input index.1 index.2,
    congrArg Prod.fst
      (canonicalBaseRightVertex_label P newRight input index.1 index.2)⟩

theorem canonicalBaseRightIndexToVertex_bijective :
    Function.Bijective (canonicalBaseRightIndexToVertex P newRight input) := by
  constructor
  · intro first second heq
    apply Subtype.ext
    exact Fin.natAdd_injective _ _
      (congrArg (fun old : CanonicalTrueBaseVertex P newRight input =>
        old.1.1) heq)
  · rintro ⟨old, hside⟩
    have hright : input.val.left.length ≤ old.1.val := by
      have hside' : (closedVertexLabel input.val old.1).1 = true := hside
      refine Fin.addCases (fun vertex h => ?_)
        (fun vertex h => ?_) old.1 hside'
      · simp at h
      · simp
    let index : Fin input.val.right.length :=
      ⟨old.1.val - input.val.left.length, by
        have hbound := old.1.isLt
        change old.1.val < input.val.left.length +
          input.val.right.length at hbound
        omega⟩
    have hvertex : Fin.natAdd input.val.left.length index = old.1 := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      change input.val.left.length +
        (old.1.val - input.val.left.length) = old.1.val
      omega
    have hbase : (input.val.right.get index).label <
        P.palette.right.length := by
      have hnonforeign := old.2
      change ¬ IsForeignLabel P.palette
        (closedVertexLabel input.val old.1) at hnonforeign
      rw [← hvertex, closedVertexLabel_right] at hnonforeign
      change ¬ P.palette.right.length ≤
        (input.val.right.get index).label at hnonforeign
      omega
    refine ⟨⟨index, hbase⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hvertex

/-- Original ordinary right-row positions are equivalent to every
true-side physical base vertex; no base true row is omitted. -/
noncomputable def canonicalBaseRightVertexEquiv :
    CanonicalBaseRightIndex P newRight input ≃
      CanonicalTrueBaseVertex P newRight input :=
  Equiv.ofBijective (canonicalBaseRightIndexToVertex P newRight input)
    (canonicalBaseRightIndexToVertex_bijective P newRight input)

/-- The roster equivalence preserves and reflects strict physical
row order, regardless of repeated labels. -/
theorem canonicalBaseRightVertexEquiv_lt_iff
    (first second : CanonicalBaseRightIndex P newRight input) :
    ((canonicalBaseRightVertexEquiv P newRight input first).1.1 <
      (canonicalBaseRightVertexEquiv P newRight input second).1.1) ↔
      first.1 < second.1 := by
  change Fin.natAdd input.val.left.length first.1 <
    Fin.natAdd input.val.left.length second.1 ↔ first.1 < second.1
  simp only [Fin.lt_def, Fin.val_natAdd]
  omega

end SymPlGH.Bridge
