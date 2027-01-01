module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseLeftEquiv
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalVertexCoverage
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionFinalRows

/-!
# Complete final left-row provenance

The physical left shore consists of original source variable rows and
inserted false-side gadget vertices. The equivalence keeps literal
source variable positions and every inserted origin, including a
zero-arity gadget vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (source : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- Inserted origins on the false side. -/
abbrev CanonicalFalseInsertedOrigin :=
  {origin : PhysicalInsertedOrigin P [] newRight family
      (canonicalExtendedHost P [] newRight source) //
    origin.sourceLabel.1 = false}

/-- Original variables and inserted left gadget vertices are exactly
all final physical left vertices. -/
noncomputable def canonicalFinalFalseVertexEquiv :
    (Fin source.val.left.length ⊕
      CanonicalFalseInsertedOrigin P newRight source family) ≃
    {vertex : Fin (eliminateForeignLabels P [] newRight family
      (canonicalExtendedHost P [] newRight source)).final.code.shape.vertexCount //
      labelledVertexSide
        (eliminateForeignLabels P [] newRight family
          (canonicalExtendedHost P [] newRight source)).final.code vertex =
        false} := by
  let host := canonicalExtendedHost P [] newRight source
  let final := (eliminateForeignLabels P [] newRight family host).final
  let e := eliminateForeignLabelsFinalVertexEquiv P []
    newRight family host
  let sourceSide :
      (PhysicalBaseVertex P [] newRight host ⊕
        PhysicalInsertedOrigin P [] newRight family host) → Bool :=
    Sum.elim (fun old => (host.code.signatureCode old.1).1)
      (fun origin => origin.sourceLabel.1)
  have hside (src : PhysicalBaseVertex P [] newRight host ⊕
      PhysicalInsertedOrigin P [] newRight family host) :
      sourceSide src = labelledVertexSide final.code (e src) := by
    cases src with
    | inl old =>
        exact (congrArg Prod.fst
          (eliminateForeignLabelsBaseVertex_label
            P [] newRight family host old)).symm
    | inr origin =>
        exact (congrArg Prod.fst
          (origin.finalVertex_label P [] newRight)).symm
  let base := canonicalBaseLeftVertexEquiv P newRight source
  let first : (Fin source.val.left.length ⊕
      CanonicalFalseInsertedOrigin P newRight source family) ≃
      ({old : PhysicalBaseVertex P [] newRight host //
          (host.code.signatureCode old.1).1 = false} ⊕
        {origin : PhysicalInsertedOrigin P [] newRight family host //
          origin.sourceLabel.1 = false}) :=
    Equiv.sumCongr base (Equiv.refl _)
  let second :
      ({old : PhysicalBaseVertex P [] newRight host //
          (host.code.signatureCode old.1).1 = false} ⊕
        {origin : PhysicalInsertedOrigin P [] newRight family host //
          origin.sourceLabel.1 = false}) ≃
      {src : PhysicalBaseVertex P [] newRight host ⊕
          PhysicalInsertedOrigin P [] newRight family host //
        sourceSide src = false} :=
    (Equiv.subtypeSum (p := fun src => sourceSide src = false)).symm
  exact first.trans (second.trans (e.subtypeEquiv (fun src => by
    rw [hside src])))

/-- Every original source variable precedes every inserted gadget
left vertex in the final physical vertex order. -/
theorem canonicalFinalFalseVertexEquiv_base_lt_inserted
    (index : Fin source.val.left.length)
    (origin : CanonicalFalseInsertedOrigin P newRight source family) :
    (canonicalFinalFalseVertexEquiv P newRight source family
      (.inl index)).1 <
    (canonicalFinalFalseVertexEquiv P newRight source family
      (.inr origin)).1 := by
  change eliminateForeignLabelsBaseVertex P [] newRight family
      (canonicalExtendedHost P [] newRight source)
        (canonicalBaseLeftVertexEquiv P newRight source index).1 <
    origin.1.finalVertex
  exact origin.1.baseFinal_lt_origin P [] newRight family
    (canonicalBaseLeftVertexEquiv P newRight source index).1

/-- The same complete roster indexed by the actual recovered left-row
order. This is the typed boundary for the final OpenCSP variable
permutation and free-circle interleaving. -/
noncomputable def canonicalFinalLeftRowEquiv :
    (Fin source.val.left.length ⊕
      CanonicalFalseInsertedOrigin P newRight source family) ≃
    Fin (((eliminateForeignLabels P [] newRight family
      (canonicalExtendedHost P [] newRight source)).final
        ).recoveredInput P).val.left.length := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight source)).final
  exact (canonicalFinalFalseVertexEquiv P newRight source family).trans
    ((labelledSideVertexEquiv final.code false).trans
      (Fin.castOrderIso
        (recoverClosedRawCode_rowCounts final.code final.plane.wellFormed
          final.closed final.plane.colorConsistent.2).1.symm).toEquiv)

end SymPlGH.Bridge
