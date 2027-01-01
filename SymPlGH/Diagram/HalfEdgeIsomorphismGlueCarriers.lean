module

public import SymPlGH.Diagram.Glue
public import SymPlGH.Diagram.Isomorphism

/-!
# Surviving carriers under ordered half-edge isomorphism

Deleting two matched boundary labels restricts an isomorphism to the
remaining flags and boundary labels. These equivalences are the
carrier-level part of pair-gluing naturality.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge.Isomorphism

universe u

variable {R : Type u} {d : ℕ}
variable {B C : Type}
variable [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]
variable {first : HalfEdge R d B} {second : HalfEdge R d C}

/-- A boundary is retained precisely when its image is retained. -/
noncomputable def survivingBoundaryEquiv
    (iso : Isomorphism first second) (left right : B) :
    SurvivingBoundary B left right ≃
      SurvivingBoundary C (iso.boundaryEquiv left)
        (iso.boundaryEquiv right) where
  toFun boundary :=
    ⟨iso.boundaryEquiv boundary.val,
      fun h => boundary.property.1 (iso.boundaryEquiv.injective h),
      fun h => boundary.property.2 (iso.boundaryEquiv.injective h)⟩
  invFun boundary :=
    ⟨iso.boundaryEquiv.symm boundary.val,
      fun h => boundary.property.1 (by
        have hv := congrArg iso.boundaryEquiv h
        simpa using hv),
      fun h => boundary.property.2 (by
        have hv := congrArg iso.boundaryEquiv h
        simpa using hv)⟩
  left_inv boundary := by
    apply Subtype.ext
    exact iso.boundaryEquiv.symm_apply_apply boundary.val
  right_inv boundary := by
    apply Subtype.ext
    exact iso.boundaryEquiv.apply_symm_apply boundary.val

/-- An ordered diagram isomorphism restricts to the flags left after
removing two matched boundary flags. -/
noncomputable def survivingFlagEquiv
    (iso : Isomorphism first second) (left right : B) :
    SurvivingFlag first left right ≃
      SurvivingFlag second (iso.boundaryEquiv left)
        (iso.boundaryEquiv right) where
  toFun flag :=
    ⟨iso.flagEquiv flag.val,
      fun h => flag.property.1 (iso.flagEquiv.injective (by
        exact h.trans (iso.boundaryFlag_commutes left))),
      fun h => flag.property.2 (iso.flagEquiv.injective (by
        exact h.trans (iso.boundaryFlag_commutes right)))⟩
  invFun flag :=
    ⟨iso.flagEquiv.symm flag.val,
      fun h => flag.property.1 (by
        have hv := congrArg iso.flagEquiv h
        simpa [iso.boundaryFlag_commutes] using hv),
      fun h => flag.property.2 (by
        have hv := congrArg iso.flagEquiv h
        simpa [iso.boundaryFlag_commutes] using hv)⟩
  left_inv flag := by
    apply Subtype.ext
    exact iso.flagEquiv.symm_apply_apply flag.val
  right_inv flag := by
    apply Subtype.ext
    exact iso.flagEquiv.apply_symm_apply flag.val

/-- The surviving flag equivalence is the restriction of the flag equivalence of the isomorphism. -/
@[simp] theorem survivingFlagEquiv_val
    (iso : Isomorphism first second) (left right : B)
    (flag : SurvivingFlag first left right) :
    (survivingFlagEquiv iso left right flag).val =
      iso.flagEquiv flag.val := rfl

/-- The surviving boundary equivalence acts by the boundary isomorphism. -/
@[simp] theorem survivingBoundaryEquiv_val
    (iso : Isomorphism first second) (left right : B)
    (boundary : SurvivingBoundary B left right) :
    (survivingBoundaryEquiv iso left right boundary).val =
      iso.boundaryEquiv boundary.val := rfl

/-- Glued attachments commute with the restricted flag, vertex and
boundary equivalences. -/
theorem glueAttach_commutes
    (iso : Isomorphism first second) (left right : B)
    (flag : SurvivingFlag first left right) :
    glueAttach second (iso.boundaryEquiv left)
        (iso.boundaryEquiv right)
        (survivingFlagEquiv iso left right flag) =
      (glueAttach first left right flag).map iso.vertexEquiv
        (survivingBoundaryEquiv iso left right) := by
  apply Function.Injective.sumMap Function.injective_id Subtype.val_injective
  calc
    (glueAttach second (iso.boundaryEquiv left)
        (iso.boundaryEquiv right)
        (survivingFlagEquiv iso left right flag)).map id Subtype.val =
      second.attach (iso.flagEquiv flag.val) :=
        glueAttach_spec second _ _ _
    _ = (first.attach flag.val).map iso.vertexEquiv
          iso.boundaryEquiv := iso.attach_commutes flag.val
    _ = ((glueAttach first left right flag).map iso.vertexEquiv
          (survivingBoundaryEquiv iso left right)).map id
            Subtype.val := by
      rw [← glueAttach_spec first left right flag]
      cases glueAttach first left right flag <;> rfl

/-- Every retained boundary label keeps its flag under the
restricted isomorphism. -/
theorem glueBoundaryFlag_commutes
    (iso : Isomorphism first second) (left right : B)
    (boundary : SurvivingBoundary B left right) :
    survivingFlagEquiv iso left right
        (glueBoundaryFlag first left right boundary) =
      glueBoundaryFlag second (iso.boundaryEquiv left)
        (iso.boundaryEquiv right)
        (survivingBoundaryEquiv iso left right boundary) := by
  apply Subtype.ext
  exact (iso.boundaryFlag_commutes boundary.val).symm

end SymPlGH.Diagram.HalfEdge.Isomorphism
