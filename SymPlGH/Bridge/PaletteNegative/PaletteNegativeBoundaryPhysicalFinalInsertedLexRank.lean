module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalInsertedRank
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginLexOrder

/-!
# Occurrence-major rank of a generated physical right row

The exact earlier-origin count splits into all right gadget vertices
from earlier scanner occurrences and the earlier right vertices in
the selected gadget. This is the physical side of the mixed writer's
occurrence-major right-row slot.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- Earlier inserted right vertices split disjointly by smaller
occurrence depth or smaller gadget-local vertex index at equal depth. -/
theorem canonicalInsertedEarlier_card_split
    (origin : CanonicalTrueInsertedOrigin P newRight input family) :
    Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family //
      prior.1.finalVertex < origin.1.finalVertex} =
      Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family //
        prior.1.depth < origin.1.depth} +
      Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} := by
  let depthEarlier : CanonicalTrueInsertedOrigin P newRight input family → Prop :=
    fun prior => prior.1.depth < origin.1.depth
  let localEarlier : CanonicalTrueInsertedOrigin P newRight input family → Prop :=
    fun prior => prior.1.depth = origin.1.depth ∧
      prior.1.localVertexIndex < origin.1.localVertexIndex
  have hlex :
      {prior : CanonicalTrueInsertedOrigin P newRight input family //
        prior.1.finalVertex < origin.1.finalVertex} ≃
      {prior : CanonicalTrueInsertedOrigin P newRight input family //
        depthEarlier prior ∨ localEarlier prior} :=
    (Equiv.refl _).subtypeEquiv (by
      intro prior
      exact PhysicalInsertedOrigin.finalVertex_lt_iff_depth_local_lt
        P [] newRight family prior.1 origin.1)
  have hdisjoint : Disjoint depthEarlier localEarlier := by
    apply disjoint_iff_inf_le.mpr
    intro prior hboth
    exact (ne_of_lt hboth.1) hboth.2.1
  calc
    Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family //
      prior.1.finalVertex < origin.1.finalVertex} =
        Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family //
          depthEarlier prior ∨ localEarlier prior} :=
      Fintype.card_congr hlex
    _ = Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family // depthEarlier prior} +
        Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family // localEarlier prior} :=
      Fintype.card_subtype_or_disjoint _ _ hdisjoint
    _ = _ := rfl

/-- Final numeric row number as ordinary-row count, earlier
exceptional occurrences, and earlier right vertices within the
current actual gadget. -/
theorem canonicalFinalRightRowEquiv_inserted_lex_rank
    (origin : CanonicalTrueInsertedOrigin P newRight input family) :
    (canonicalFinalRightRowEquiv P newRight input family
      (.inr origin)).val =
      Fintype.card (CanonicalBaseRightIndex P newRight input) +
      Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family // prior.1.depth < origin.1.depth} +
      Fintype.card {prior : CanonicalTrueInsertedOrigin
        P newRight input family //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} := by
  rw [canonicalFinalRightRowEquiv_inserted_rank,
    canonicalInsertedEarlier_card_split]
  omega

end SymPlGH.Bridge
