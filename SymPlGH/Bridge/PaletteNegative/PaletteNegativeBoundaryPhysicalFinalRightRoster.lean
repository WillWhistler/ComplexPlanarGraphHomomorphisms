module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseRightEquiv
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalVertexCoverage

/-!
# Final true-side row provenance for the canonical physical host

Every final right vertex is either an ordinary source right row or a
right vertex of one inserted gadget. This is an exact equivalence on
physical vertices, before choosing numeric row ranks or edge names.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- The right-side part of the actual cumulative inserted-origin type. -/
abbrev CanonicalTrueInsertedOrigin :=
  {origin : PhysicalInsertedOrigin P [] newRight family
      (canonicalExtendedHost P [] newRight input) //
    origin.sourceLabel.1 = true}

noncomputable def canonicalFinalTrueVertex
    (source : CanonicalBaseRightIndex P newRight input ⊕
      CanonicalTrueInsertedOrigin P newRight input family) :
    {vertex : Fin (eliminateForeignLabels P [] newRight family
      (canonicalExtendedHost P [] newRight input)).final.code.shape.vertexCount //
      labelledVertexSide
        (eliminateForeignLabels P [] newRight family
          (canonicalExtendedHost P [] newRight input)).final.code vertex =
        true} := by
  cases source with
  | inl index =>
      let old := canonicalBaseRightVertexEquiv P newRight input index
      refine ⟨eliminateForeignLabelsBaseVertex P [] newRight family
        (canonicalExtendedHost P [] newRight input) old.1, ?_⟩
      exact (congrArg Prod.fst
        (eliminateForeignLabelsBaseVertex_label P [] newRight family
          (canonicalExtendedHost P [] newRight input) old.1)).trans old.2
  | inr origin =>
      refine ⟨origin.1.finalVertex, ?_⟩
      exact (congrArg Prod.fst
        (origin.1.finalVertex_label P [] newRight)).trans origin.2

theorem canonicalFinalTrueVertex_bijective :
    Function.Bijective
      (canonicalFinalTrueVertex P newRight input family) := by
  constructor
  · intro first second heq
    have hvertex := congrArg Subtype.val heq
    cases first with
    | inl index =>
        cases second with
        | inl other =>
            have hold := eliminateForeignLabelsBaseVertex_injective
              P [] newRight family
              (canonicalExtendedHost P [] newRight input) hvertex
            have hsub :
                canonicalBaseRightVertexEquiv P newRight input index =
                  canonicalBaseRightVertexEquiv P newRight input other :=
              Subtype.ext hold
            exact congrArg Sum.inl
              ((canonicalBaseRightVertexEquiv P newRight input).injective hsub)
        | inr origin =>
            exact False.elim
              ((origin.1.finalVertex_ne_base P [] newRight
                (canonicalBaseRightVertexEquiv P newRight input index).1)
                hvertex.symm)
    | inr origin =>
        cases second with
        | inl index =>
            exact False.elim
              ((origin.1.finalVertex_ne_base P [] newRight
                (canonicalBaseRightVertexEquiv P newRight input index).1)
                hvertex)
        | inr other =>
            exact congrArg Sum.inr
              (Subtype.ext
                (PhysicalInsertedOrigin.finalVertex_injective
                  P [] newRight hvertex))
  · rintro ⟨vertex, hside⟩
    rcases eliminateForeignLabels_finalVertex_covered
        P [] newRight family
        (canonicalExtendedHost P [] newRight input) vertex with
      ⟨old, hold⟩ | ⟨origin, horigin⟩
    · have hsourceSide :
          ((canonicalExtendedHost P [] newRight input).code.signatureCode
            old.1).1 = true := by
        have hlabel := congrArg Prod.fst
          (eliminateForeignLabelsBaseVertex_label P [] newRight family
            (canonicalExtendedHost P [] newRight input) old)
        rw [hold] at hlabel
        exact hlabel.symm.trans hside
      let old' : CanonicalTrueBaseVertex P newRight input :=
        ⟨old, hsourceSide⟩
      let index :=
        (canonicalBaseRightVertexEquiv P newRight input).symm old'
      refine ⟨.inl index, Subtype.ext ?_⟩
      change eliminateForeignLabelsBaseVertex P [] newRight family
        (canonicalExtendedHost P [] newRight input)
          (canonicalBaseRightVertexEquiv P newRight input index).1 = vertex
      have hindex := (canonicalBaseRightVertexEquiv P newRight input
        ).apply_symm_apply old'
      exact congrArg Subtype.val hindex ▸ hold
    · have hsourceSide : origin.sourceLabel.1 = true := by
        have hlabel := congrArg Prod.fst
          (origin.finalVertex_label P [] newRight)
        rw [horigin] at hlabel
        exact hlabel.symm.trans hside
      refine ⟨.inr ⟨origin, hsourceSide⟩, Subtype.ext ?_⟩
      exact horigin

/-- Complete typed roster of the final right-side physical vertices.
Its left summand is the original ordinary constraints, and its right
summand is the actual inserted gadget vertices of true side. -/
noncomputable def canonicalFinalTrueVertexEquiv :
    (CanonicalBaseRightIndex P newRight input ⊕
      CanonicalTrueInsertedOrigin P newRight input family) ≃
    {vertex : Fin (eliminateForeignLabels P [] newRight family
      (canonicalExtendedHost P [] newRight input)).final.code.shape.vertexCount //
      labelledVertexSide
        (eliminateForeignLabels P [] newRight family
          (canonicalExtendedHost P [] newRight input)).final.code vertex =
        true} :=
  Equiv.ofBijective (canonicalFinalTrueVertex P newRight input family)
    (canonicalFinalTrueVertex_bijective P newRight input family)

/-- Every ordinary right row precedes every inserted gadget right row
in the actual final physical order. -/
theorem canonicalFinalTrueVertexEquiv_base_lt_inserted
    (index : CanonicalBaseRightIndex P newRight input)
    (origin : CanonicalTrueInsertedOrigin P newRight input family) :
    (canonicalFinalTrueVertexEquiv P newRight input family
      (.inl index)).1 <
    (canonicalFinalTrueVertexEquiv P newRight input family
      (.inr origin)).1 := by
  change eliminateForeignLabelsBaseVertex P [] newRight family
      (canonicalExtendedHost P [] newRight input)
        (canonicalBaseRightVertexEquiv P newRight input index).1 <
    origin.1.finalVertex
  exact origin.1.baseFinal_lt_origin P [] newRight family
    (canonicalBaseRightVertexEquiv P newRight input index).1

/-- The same complete roster, transported through the actual recovery
enumeration to a numeric right-row index. This is the exact row
permutation boundary for the mixed CSP writer. -/
noncomputable def canonicalFinalRightRowEquiv :
    (CanonicalBaseRightIndex P newRight input ⊕
      CanonicalTrueInsertedOrigin P newRight input family) ≃
    Fin (((eliminateForeignLabels P [] newRight family
      (canonicalExtendedHost P [] newRight input)).final
        ).recoveredInput P).val.right.length := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight input)).final
  exact (canonicalFinalTrueVertexEquiv P newRight input family).trans
    ((labelledSideVertexEquiv final.code true).trans
      (Fin.castOrderIso
        (recoverClosedRawCode_rowCounts final.code final.plane.wellFormed
          final.closed final.plane.colorConsistent.2).2.symm).toEquiv)

/-- For an ordinary row, the complete numeric roster returns exactly
the final recovered right-row index already attached to its physical
base vertex. -/
theorem canonicalFinalRightRowEquiv_base
    (index : CanonicalBaseRightIndex P newRight input) :
    canonicalFinalRightRowEquiv P newRight input family (.inl index) =
      PhysicalBaseVertex.finalRecoveredRightIndex
        P [] newRight family
        (canonicalExtendedHost P [] newRight input)
        (canonicalBaseRightVertexEquiv P newRight input index).1
        (canonicalBaseRightVertexEquiv P newRight input index).2 := by
  rfl

/-- For a generated row, the same numeric roster returns the actual
cumulative origin's final right-row index. -/
theorem canonicalFinalRightRowEquiv_inserted
    (origin : CanonicalTrueInsertedOrigin P newRight input family) :
    canonicalFinalRightRowEquiv P newRight input family (.inr origin) =
      origin.1.finalRecoveredRightIndex P [] newRight origin.2 := by
  rfl

end SymPlGH.Bridge
