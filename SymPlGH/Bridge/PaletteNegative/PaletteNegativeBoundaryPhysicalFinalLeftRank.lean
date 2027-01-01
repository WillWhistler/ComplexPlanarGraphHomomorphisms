module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftRoster
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginLexOrder
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginDepthCard
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftOrigins
public import SymPlGH.Diagram.ClosedBipartiteVertexRank

/-!
# Exact numeric rank of an inserted final left row

The recovered left rows enumerate final false-side physical vertices
in increasing order. All original source variables precede inserted
vertices. The generated rank therefore splits into the source
variable count and the number of earlier inserted false-side origins.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (source : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- Every final generated left row follows the complete source
variable prefix; its remaining rank counts precisely earlier
false-side inserted origins. -/
theorem canonicalFinalLeftRowEquiv_inserted_rank
    (origin : CanonicalFalseInsertedOrigin P newRight source family) :
    (canonicalFinalLeftRowEquiv P newRight source family
      (.inr origin)).val =
      source.val.left.length +
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family //
        prior.1.finalVertex < origin.1.finalVertex} := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight source)).final
  let E := canonicalFinalFalseVertexEquiv P newRight source family
  let target := E (.inr origin)
  let earlier :
      {src : Fin source.val.left.length ⊕
        CanonicalFalseInsertedOrigin P newRight source family //
        E src < target} ≃
      {vertex :
        {v : Fin final.code.shape.vertexCount //
          labelledVertexSide final.code v = false} // vertex < target} :=
    E.subtypeEquiv (fun _ => Iff.rfl)
  have hcard :
      Fintype.card {vertex :
        {v : Fin final.code.shape.vertexCount //
          labelledVertexSide final.code v = false} // vertex < target} =
        Fintype.card {index : Fin source.val.left.length //
          E (.inl index) < target} +
        Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family // E (.inr prior) < target} := by
    calc
      _ = Fintype.card {src : Fin source.val.left.length ⊕
            CanonicalFalseInsertedOrigin P newRight source family //
            E src < target} := Fintype.card_congr earlier.symm
      _ = _ := by
        rw [Fintype.card_congr
          (Equiv.subtypeSum (p := fun src => E src < target)),
          Fintype.card_sum]
  have hbase :
      Fintype.card {index : Fin source.val.left.length //
        E (.inl index) < target} = source.val.left.length := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun index : Fin source.val.left.length =>
          E (.inl index) < target)) = Finset.univ := by
      ext index
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro
        (canonicalFinalFalseVertexEquiv_base_lt_inserted
          P newRight source family index origin)
    rw [hfilter]
    simp
  have hinserted :
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family // E (.inr prior) < target} =
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family //
        prior.1.finalVertex < origin.1.finalVertex} := by
    rfl
  have hrank := ShapeCode.orderIsoFinOfCardEq_symm_val_eq_card_lt
    {v : Fin final.code.shape.vertexCount //
      labelledVertexSide final.code v = false} target
  calc
    (canonicalFinalLeftRowEquiv P newRight source family
        (.inr origin)).val =
        ((labelledSideVertexEquiv final.code false) target).val := rfl
    _ = Fintype.card {vertex :
          {v : Fin final.code.shape.vertexCount //
            labelledVertexSide final.code v = false} //
          vertex < target} := by
          change ((Fintype.orderIsoFinOfCardEq _ rfl).symm target).val = _
          simpa only [Nat.card_eq_fintype_card] using hrank
    _ = _ := by rw [hcard, hbase, hinserted]

/-- The inserted-left rank splits into earlier occurrence blocks and
earlier false-side gadget vertices in the current occurrence. -/
theorem canonicalFinalLeftRowEquiv_inserted_lex_rank
    (origin : CanonicalFalseInsertedOrigin P newRight source family) :
    (canonicalFinalLeftRowEquiv P newRight source family
      (.inr origin)).val =
      source.val.left.length +
      Fintype.card {prior : CanonicalFalseInsertedOrigin
        P newRight source family // prior.1.depth < origin.1.depth} +
      Fintype.card {prior : CanonicalFalseInsertedOrigin
        P newRight source family //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} := by
  rw [canonicalFinalLeftRowEquiv_inserted_rank]
  let depthEarlier : CanonicalFalseInsertedOrigin P newRight source family →
      Prop := fun prior => prior.1.depth < origin.1.depth
  let localEarlier : CanonicalFalseInsertedOrigin P newRight source family →
      Prop := fun prior => prior.1.depth = origin.1.depth ∧
        prior.1.localVertexIndex < origin.1.localVertexIndex
  have hlex :
      {prior : CanonicalFalseInsertedOrigin P newRight source family //
        prior.1.finalVertex < origin.1.finalVertex} ≃
      {prior : CanonicalFalseInsertedOrigin P newRight source family //
        depthEarlier prior ∨ localEarlier prior} :=
    (Equiv.refl _).subtypeEquiv (by
      intro prior
      exact PhysicalInsertedOrigin.finalVertex_lt_iff_depth_local_lt
        P [] newRight family prior.1 origin.1)
  have hdisjoint : Disjoint depthEarlier localEarlier := by
    apply disjoint_iff_inf_le.mpr
    intro prior hboth
    exact (ne_of_lt hboth.1) hboth.2.1
  have hsplit :
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family //
        prior.1.finalVertex < origin.1.finalVertex} =
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family // depthEarlier prior} +
      Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family // localEarlier prior} := by
    calc
      _ = Fintype.card {prior : CanonicalFalseInsertedOrigin
          P newRight source family //
          depthEarlier prior ∨ localEarlier prior} :=
        Fintype.card_congr hlex
      _ = _ := Fintype.card_subtype_or_disjoint _ _ hdisjoint
  rw [hsplit]
  dsimp only [depthEarlier, localEarlier]
  omega

/-- Each earlier selected occurrence contributes exactly the fixed
number of false-side actual gadget vertices. -/
theorem actualOriginLeft_earlier_card
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (ordinal : Fin (foreignVertexCount Q.palette host.code)) :
    Fintype.card {origin :
        {origin : PhysicalInsertedOrigin Q []
            [caiFuActualTernarySignature table]
            (caiFuActualTernaryPhysicalFamily
              Q table actual scalar hscalar htable) host //
          origin.sourceLabel.1 = false} //
      origin.1.depth < ordinal.val} =
        ordinal.val *
          Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} := by
  let roster := actualOriginLeftEquiv Q table actual
    scalar hscalar htable host
  have hdepth : ∀ origin, (roster origin).1 = origin.1.ordinal := by
    intro origin
    apply Fin.ext
    exact actualOriginLeftEquiv_depth Q table actual
      scalar hscalar htable host origin
  have hcard := card_earlier_fibers_of_equiv roster
    (fun origin => origin.1.ordinal) hdepth ordinal
  exact (Fintype.card_congr
    ((Equiv.refl _).subtypeEquiv (by intro x; rfl))).trans hcard

/-- Exact actual generated left-row rank before applying the fixed
local variable permutation or interleaving free circles. -/
theorem actualCanonicalInsertedLeft_physicalRank
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    (canonicalFinalLeftRowEquiv Q
      [caiFuActualTernarySignature table] source family
        (.inr origin)).val =
      source.val.left.length +
      origin.1.depth *
        Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} +
      Fintype.card {prior : CanonicalFalseInsertedOrigin Q
          [caiFuActualTernarySignature table] source family //
        prior.1.depth = origin.1.depth ∧
          prior.1.localVertexIndex < origin.1.localVertexIndex} := by
  dsimp only
  rw [canonicalFinalLeftRowEquiv_inserted_lex_rank]
  have hcount :
      Fintype.card {prior : CanonicalFalseInsertedOrigin Q
          [caiFuActualTernarySignature table] source
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) //
        prior.1.depth < origin.1.depth} =
        origin.1.depth *
          Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} := by
    convert (actualOriginLeft_earlier_card Q table actual scalar
      hscalar htable
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)
      origin.1.ordinal) using 1
    · exact Fintype.card_congr (Equiv.refl _)
    · rfl
  rw [hcount]

end SymPlGH.Bridge
