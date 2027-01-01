module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalStageRowOrder

/-!
# Lexicographic physical order of inserted gadget vertices

Every actual gadget insertion retains its own vertex order, while
earlier insertion stages precede later stages. The converse requires
that the stage ordinal and local gadget index uniquely name a
cumulative physical origin, even when foreign labels repeat.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- An insertion path is uniquely specified by its zero-based
elimination depth and its original vertex index inside that stage's
gadget. -/
theorem PhysicalInsertedOrigin.eq_of_depth_local_eq
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (first second : PhysicalInsertedOrigin P newLeft newRight family host)
    (hdepth : first.depth = second.depth)
    (hlocal : first.localVertexIndex = second.localVertexIndex) :
    first = second := by
  induction first with
  | now hpositive first_vertex =>
      cases second with
      | now hpositive' second_vertex =>
          have hproof : hpositive = hpositive' := Subsingleton.elim _ _
          subst hpositive'
          have hvertex : first_vertex = second_vertex := Fin.ext hlocal
          cases hvertex
          rfl
      | later _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
  | later hpositive rest ih =>
      cases second with
      | now _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
      | later hpositive' other =>
          have hproof : hpositive = hpositive' := Subsingleton.elim _ _
          subst hpositive'
          have hrest : rest.depth = other.depth := by
            simpa [PhysicalInsertedOrigin.depth] using hdepth
          have hvertex : rest.localVertexIndex =
              other.localVertexIndex := hlocal
          exact congrArg (PhysicalInsertedOrigin.later hpositive)
            (ih other hrest hvertex)

/-- The final physical vertex order is precisely the lexicographic
order of elimination depth and gadget-local vertex index. -/
theorem PhysicalInsertedOrigin.finalVertex_lt_iff_depth_local_lt
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (first second : PhysicalInsertedOrigin P newLeft newRight family host) :
    first.finalVertex < second.finalVertex ↔
      first.depth < second.depth ∨
        (first.depth = second.depth ∧
          first.localVertexIndex < second.localVertexIndex) := by
  constructor
  · intro hvertex
    rcases lt_trichotomy first.depth second.depth with
      hdepth | hdepth | hdepth
    · exact Or.inl hdepth
    · right
      refine ⟨hdepth, ?_⟩
      rcases lt_trichotomy first.localVertexIndex
        second.localVertexIndex with hlocal | hlocal | hlocal
      · exact hlocal
      · have heq := PhysicalInsertedOrigin.eq_of_depth_local_eq
          P newLeft newRight family first second hdepth hlocal
        subst second
        exact False.elim ((lt_irrefl _) hvertex)
      · have hreverse :=
          PhysicalInsertedOrigin.finalVertex_lt_of_same_depth_local_lt
            P newLeft newRight family second first hdepth.symm hlocal
        exact False.elim ((not_lt_of_ge hvertex.le) hreverse)
    · have hreverse :=
        PhysicalInsertedOrigin.finalVertex_lt_of_depth_lt
          P newLeft newRight family second first hdepth
      exact False.elim ((not_lt_of_ge hvertex.le) hreverse)
  · rintro (hdepth | ⟨hdepth, hlocal⟩)
    · exact PhysicalInsertedOrigin.finalVertex_lt_of_depth_lt
        P newLeft newRight family first second hdepth
    · exact PhysicalInsertedOrigin.finalVertex_lt_of_same_depth_local_lt
        P newLeft newRight family first second hdepth hlocal

end SymPlGH.Bridge
