module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalVertexCoverage

/-!
# Enumerating physical gadget origins by elimination ordinal

The cumulative origin type is the disjoint union of the actual
selected gadget vertices, in the physical scanner's order. This
equivalence retains both the source occurrence ordinal and each
gadget's own ordered vertex index.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

namespace PhysicalInsertionStage

/-- Every cumulative physical origin is uniquely one vertex of the
gadget selected at its zero-based foreign-occurrence ordinal. -/
noncomputable def ordinalGadgetEquiv
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (Σ ordinal : Fin (foreignVertexCount P.palette host.code),
      GadgetVertex P newLeft newRight family
        (atOrdinal P newLeft newRight family host ordinal)) ≃
      PhysicalInsertedOrigin P newLeft newRight family host := by
  let toOriginAt :
      (Σ ordinal : Fin (foreignVertexCount P.palette host.code),
        GadgetVertex P newLeft newRight family
          (atOrdinal P newLeft newRight family host ordinal)) →
      PhysicalInsertedOrigin P newLeft newRight family host :=
    fun pair => toOrigin P newLeft newRight family
      (atOrdinal P newLeft newRight family host pair.1) pair.2
  apply Equiv.ofBijective toOriginAt
  constructor
  · intro first second heq
    obtain ⟨firstOrdinal, first_vertex⟩ := first
    obtain ⟨secondOrdinal, second_vertex⟩ := second
    have hord : firstOrdinal = secondOrdinal := by
      apply Fin.ext
      have hdepth := congrArg
        (fun origin : PhysicalInsertedOrigin P newLeft newRight
          family host => origin.depth) heq
      simpa [toOriginAt,
        toOrigin_depth P newLeft newRight family] using hdepth
    subst secondOrdinal
    have hvertex : first_vertex = second_vertex :=
      toOrigin_injective P newLeft newRight family
        (atOrdinal P newLeft newRight family host firstOrdinal) heq
    cases hvertex
    rfl
  · intro origin
    obtain ⟨vertex, hvertex⟩ :=
      atOrdinal_covers_origin P newLeft newRight family origin
    exact ⟨⟨origin.ordinal, vertex⟩, hvertex⟩

end PhysicalInsertionStage

end SymPlGH.Bridge
