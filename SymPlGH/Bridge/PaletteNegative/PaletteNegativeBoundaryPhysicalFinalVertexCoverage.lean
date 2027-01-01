module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginCoverage

/-!
# Exhaustive physical vertex provenance after gadget elimination

The cumulative trace already injects original base vertices and
inserted gadget origins into the final physical code. The theorem in
this file supplies the missing surjectivity: every final vertex comes
from exactly one of those two classes. This is independent of the
numeric CSP row order used by the final planar writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- At one actual replacement, every base-palette vertex of the new
code is either a surviving base-palette host vertex or a vertex of
the inserted gadget. -/
theorem ClosedPalettePlaneCode.replaceForeignBaseVertex_or_inserted
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed))
    (vertex : PhysicalBaseVertex P newLeft newRight
      (host.replaceForeign P newLeft newRight family removed hforeign)) :
    (∃ old : PhysicalBaseVertex P newLeft newRight host,
      host.replaceForeignBaseVertex P newLeft newRight family
        removed hforeign old = vertex) ∨
    (∃ new : Fin (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.vertexCount,
      host.replaceForeignInsertedBaseVertex P newLeft newRight
        family removed hforeign new = vertex) := by
  classical
  let ledger := host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign
  obtain ⟨source, hsource⟩ :=
    ledger.vertices.every_output_vertex vertex.1
  have hledger : ledger.vertices.vertices =
      host.replaceForeignVertexEquiv P newLeft newRight family
        removed hforeign := rfl
  cases source with
  | inl survivor =>
      let original :=
        (host.code.shape.survivingVertexEquiv removed).symm survivor
      have hbase : ¬ IsForeignLabel P.palette
          (host.code.signatureCode original.1) := by
        intro hbad
        apply vertex.2
        rw [← hsource]
        change IsForeignLabel P.palette
          ((host.replaceForeign P newLeft newRight family
            removed hforeign).code.signatureCode
              (ledger.vertices.survivor survivor))
        rw [ledger.survivorLabel]
        exact hbad
      let old : PhysicalBaseVertex P newLeft newRight host :=
        ⟨original.1, hbase⟩
      left
      refine ⟨old, Subtype.ext ?_⟩
      rw [hledger] at hsource
      simpa [old, original,
        ClosedPalettePlaneCode.replaceForeignBaseVertex,
        ClosedPalettePlaneCode.replaceForeignLabelLedger,
        ClosedPalettePlaneCode.replaceForeignVertexLedger,
        OrientedReplacementVertexLedger.survivor] using hsource
  | inr new =>
      right
      refine ⟨new, Subtype.ext ?_⟩
      rw [hledger] at hsource
      simpa [ClosedPalettePlaneCode.replaceForeignInsertedBaseVertex,
        ClosedPalettePlaneCode.replaceForeignLabelLedger,
        ClosedPalettePlaneCode.replaceForeignVertexLedger,
        OrientedReplacementVertexLedger.inserted] using hsource

/-- Every vertex of the final physical query is accounted for by an
original base-palette host vertex or one vertex of an actual gadget
insertion. In particular, no untracked row remains after repeatedly
removing equal or distinct foreign labels. -/
theorem eliminateForeignLabels_finalVertex_covered
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (vertex : Fin (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.vertexCount) :
    (∃ old : PhysicalBaseVertex P newLeft newRight host,
      eliminateForeignLabelsBaseVertex P newLeft newRight family
        host old = vertex) ∨
    (∃ origin : PhysicalInsertedOrigin P newLeft newRight family host,
      origin.finalVertex = vertex) := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · have hcode := eliminateForeignLabels_finalCode_zero
      P newLeft newRight family host hzero
    let current : Fin host.code.shape.vertexCount :=
      Fin.cast (congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount) hcode) vertex
    have hbase : ¬ IsForeignLabel P.palette
        (host.code.signatureCode current) := by
      intro hforeign
      have hpositive := foreignVertexCount_pos_of_foreign
        P.palette host.code current hforeign
      omega
    let old : PhysicalBaseVertex P newLeft newRight host :=
      ⟨current, hbase⟩
    left
    refine ⟨old, ?_⟩
    rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_left hzero]
    apply Fin.ext
    rfl
  · have hpositive : 0 < foreignVertexCount P.palette
        host.code := Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    have hcode := eliminateForeignLabels_finalCode_step
      P newLeft newRight family host hpositive
    let nextVertex : Fin
        (eliminateForeignLabels P newLeft newRight family
          next).final.code.shape.vertexCount :=
      Fin.cast (congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount) hcode) vertex
    obtain (⟨oldNext, hnext⟩ | ⟨rest, hrest⟩) :=
      eliminateForeignLabels_finalVertex_covered next nextVertex
    · obtain (⟨old, hold⟩ | ⟨new, hnew⟩) :=
        ClosedPalettePlaneCode.replaceForeignBaseVertex_or_inserted
          P newLeft newRight family host removed hforeign oldNext
      · left
        refine ⟨old, ?_⟩
        rw [eliminateForeignLabelsBaseVertex.eq_1]
        simp only [dite_eq_right hzero]
        rw [hold, hnext]
        simp [nextVertex]
      · right
        refine ⟨.now hpositive new, ?_⟩
        change eliminateForeignLabelsInsertedVertex
          P newLeft newRight family host hpositive new = vertex
        unfold eliminateForeignLabelsInsertedVertex
        change Fin.cast (congrArg
          (fun code : LabelledCode (fun _ => Bool × ℕ) =>
            code.shape.vertexCount) hcode).symm
          (eliminateForeignLabelsBaseVertex P newLeft newRight
            family next
              (host.replaceForeignInsertedBaseVertex P newLeft
                newRight family removed hforeign new)) = vertex
        rw [hnew, hnext]
        simp [nextVertex]
    · right
      refine ⟨.later hpositive rest, ?_⟩
      change Fin.cast (congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount) hcode).symm rest.finalVertex = vertex
      rw [hrest]
      simp [nextVertex]
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

/-- Complete final-row provenance as a typed equivalence. The two
summands are disjoint and each maps injectively to the final physical
vertex roster. -/
noncomputable def eliminateForeignLabelsFinalVertexEquiv
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    (PhysicalBaseVertex P newLeft newRight host ⊕
      PhysicalInsertedOrigin P newLeft newRight family host) ≃
      Fin (eliminateForeignLabels P newLeft newRight family
        host).final.code.shape.vertexCount := by
  let encode :
      (PhysicalBaseVertex P newLeft newRight host ⊕
        PhysicalInsertedOrigin P newLeft newRight family host) →
        Fin (eliminateForeignLabels P newLeft newRight family
          host).final.code.shape.vertexCount
    | .inl old => eliminateForeignLabelsBaseVertex
        P newLeft newRight family host old
    | .inr origin => origin.finalVertex
  apply Equiv.ofBijective encode
  constructor
  · intro first second heq
    cases first with
    | inl old =>
        cases second with
        | inl other =>
            exact congrArg Sum.inl
              (eliminateForeignLabelsBaseVertex_injective
                P newLeft newRight family host heq)
        | inr origin =>
            exact False.elim
              ((PhysicalInsertedOrigin.finalVertex_ne_base
                P newLeft newRight origin old) heq.symm)
    | inr origin =>
        cases second with
        | inl old =>
            exact False.elim
              ((PhysicalInsertedOrigin.finalVertex_ne_base
                P newLeft newRight origin old) heq)
        | inr other =>
            exact congrArg Sum.inr
              (PhysicalInsertedOrigin.finalVertex_injective
                P newLeft newRight heq)
  · intro vertex
    rcases eliminateForeignLabels_finalVertex_covered
        P newLeft newRight family host vertex with
      ⟨old, hold⟩ | ⟨origin, horigin⟩
    · exact ⟨.inl old, hold⟩
    · exact ⟨.inr origin, horigin⟩

end SymPlGH.Bridge
