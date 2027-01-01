module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightRoster
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSideCount
public import SymPlGH.Diagram.ClosedBipartiteVertexRank

/-!
# Exact numeric rank of a generated physical right row

Every original ordinary right row precedes every generated right row.
The generated row number is therefore the ordinary-row count plus the
number of earlier right-side inserted origins. The latter count can be
refined to occurrence and local gadget order separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- The final recovered index of an inserted right row is the entire
ordinary right block followed by its rank among earlier inserted
right-side origins. This formula is exact for nullary and repeated
gadget vertices. -/
theorem canonicalFinalRightRowEquiv_inserted_rank
    (origin : CanonicalTrueInsertedOrigin P newRight input family) :
    (canonicalFinalRightRowEquiv P newRight input family
      (.inr origin)).val =
      Fintype.card (CanonicalBaseRightIndex P newRight input) +
      Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family //
        prior.1.finalVertex < origin.1.finalVertex} := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight input)).final
  let E := canonicalFinalTrueVertexEquiv P newRight input family
  let target := E (.inr origin)
  let earlier :
      {src : CanonicalBaseRightIndex P newRight input ⊕
        CanonicalTrueInsertedOrigin P newRight input family //
        E src < target} ≃
      {vertex :
        {v : Fin final.code.shape.vertexCount //
          labelledVertexSide final.code v = true} // vertex < target} :=
    E.subtypeEquiv (fun _ => Iff.rfl)
  have hcard :
      Fintype.card {vertex :
        {v : Fin final.code.shape.vertexCount //
          labelledVertexSide final.code v = true} // vertex < target} =
        Fintype.card {index : CanonicalBaseRightIndex P newRight input //
          E (.inl index) < target} +
        Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family // E (.inr prior) < target} := by
    calc
      _ = Fintype.card {src : CanonicalBaseRightIndex P newRight input ⊕
            CanonicalTrueInsertedOrigin P newRight input family //
            E src < target} := Fintype.card_congr earlier.symm
      _ = _ := by
        rw [Fintype.card_congr
          (Equiv.subtypeSum (p := fun src => E src < target)),
          Fintype.card_sum]
  have hleft :
      Fintype.card {index : CanonicalBaseRightIndex P newRight input //
        E (.inl index) < target} =
      Fintype.card (CanonicalBaseRightIndex P newRight input) := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter
          (fun index : CanonicalBaseRightIndex P newRight input =>
            E (.inl index) < target)) = Finset.univ := by
      ext index
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro
        (canonicalFinalTrueVertexEquiv_base_lt_inserted
          P newRight input family index origin)
    rw [hfilter]
    simp
  have hright :
      Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family // E (.inr prior) < target} =
      Fintype.card {prior : CanonicalTrueInsertedOrigin
          P newRight input family //
        prior.1.finalVertex < origin.1.finalVertex} := by
    rfl
  have hrank := ShapeCode.orderIsoFinOfCardEq_symm_val_eq_card_lt
    {v : Fin final.code.shape.vertexCount //
      labelledVertexSide final.code v = true} target
  calc
    (canonicalFinalRightRowEquiv P newRight input family
        (.inr origin)).val =
        ((labelledSideVertexEquiv final.code true) target).val := rfl
    _ = Fintype.card {vertex :
          {v : Fin final.code.shape.vertexCount //
            labelledVertexSide final.code v = true} // vertex < target} := by
          change ((Fintype.orderIsoFinOfCardEq _ rfl).symm target).val = _
          simpa only [Nat.card_eq_fintype_card] using hrank
    _ = _ := by rw [hcard, hleft, hright]

end SymPlGH.Bridge
