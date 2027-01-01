module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightRoster
public import SymPlGH.Diagram.ClosedBipartiteVertexRank

/-!
# Exact numeric rank of an ordinary physical right row

The final physical recovery enumerates true-side vertices in increasing
order. All original ordinary right rows precede all inserted right
vertices. Hence the final numeric rank of an ordinary row is exactly
the number of earlier ordinary source rows. This is the rank needed to
compare the physical printer with the mixed CSP ordinary prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (input : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

/-- Earlier ordinary source rows are precisely the final true-side
vertices below the selected ordinary row. -/
private noncomputable def canonicalEarlierBaseRightEquiv
    (index : CanonicalBaseRightIndex P newRight input) :
    {prior : CanonicalBaseRightIndex P newRight input //
      prior.1 < index.1} ≃
    {vertex :
      {v : Fin (eliminateForeignLabels P [] newRight family
        (canonicalExtendedHost P [] newRight input)).final.code.shape.vertexCount //
        labelledVertexSide
          (eliminateForeignLabels P [] newRight family
            (canonicalExtendedHost P [] newRight input)).final.code v = true} //
      vertex < canonicalFinalTrueVertexEquiv P newRight input family
        (.inl index)} := by
  let E := canonicalFinalTrueVertexEquiv P newRight input family
  let encode :
      {prior : CanonicalBaseRightIndex P newRight input //
        prior.1 < index.1} →
      {vertex :
        {v : Fin (eliminateForeignLabels P [] newRight family
          (canonicalExtendedHost P [] newRight input)).final.code.shape.vertexCount //
          labelledVertexSide
            (eliminateForeignLabels P [] newRight family
              (canonicalExtendedHost P [] newRight input)).final.code v = true} //
        vertex < E (.inl index)} :=
    fun prior => ⟨E (.inl prior.1), by
      change eliminateForeignLabelsBaseVertex P [] newRight family
          (canonicalExtendedHost P [] newRight input)
            (canonicalBaseRightVertexEquiv P newRight input prior.1).1 <
        eliminateForeignLabelsBaseVertex P [] newRight family
          (canonicalExtendedHost P [] newRight input)
            (canonicalBaseRightVertexEquiv P newRight input index).1
      exact eliminateForeignLabelsBaseVertex_lt P [] newRight family
        (canonicalExtendedHost P [] newRight input) _ _
        ((canonicalBaseRightVertexEquiv_lt_iff
          P newRight input prior.1 index).2 prior.2)⟩
  apply Equiv.ofBijective encode
  constructor
  · intro first second heq
    have he : E (.inl first.1) = E (.inl second.1) :=
      congrArg Subtype.val heq
    have hsource := E.injective he
    exact Subtype.ext (Sum.inl.inj hsource)
  · rintro ⟨vertex, hbelow⟩
    obtain ⟨source, hsource⟩ := E.surjective vertex
    cases source with
    | inl prior =>
        have hprior : prior.1 < index.1 := by
          by_contra hnot
          have hge : index.1 ≤ prior.1 := le_of_not_gt hnot
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hsame : prior = index := Subtype.ext heq.symm
            subst prior
            exact (lt_irrefl (E (.inl index))) (hsource ▸ hbelow)
          · have hreverse : E (.inl index) < E (.inl prior) := by
              change eliminateForeignLabelsBaseVertex P [] newRight family
                  (canonicalExtendedHost P [] newRight input)
                    (canonicalBaseRightVertexEquiv P newRight input index).1 <
                eliminateForeignLabelsBaseVertex P [] newRight family
                  (canonicalExtendedHost P [] newRight input)
                    (canonicalBaseRightVertexEquiv P newRight input prior).1
              exact eliminateForeignLabelsBaseVertex_lt P [] newRight family
                (canonicalExtendedHost P [] newRight input) _ _
                ((canonicalBaseRightVertexEquiv_lt_iff
                  P newRight input index prior).2 hlt)
            exact (not_lt_of_ge hreverse.le) (hsource ▸ hbelow)
        refine ⟨⟨prior, hprior⟩, ?_⟩
        exact Subtype.ext hsource
    | inr origin =>
        have hreverse := canonicalFinalTrueVertexEquiv_base_lt_inserted
          P newRight input family index origin
        exact False.elim
          ((not_lt_of_ge hreverse.le) (hsource ▸ hbelow))

/-- The final recovered row number of an original ordinary right row
is exactly the count of earlier ordinary source right rows. -/
theorem canonicalFinalRightRowEquiv_base_rank
    (index : CanonicalBaseRightIndex P newRight input) :
    (canonicalFinalRightRowEquiv P newRight input family
      (.inl index)).val =
      Nat.card {prior : CanonicalBaseRightIndex P newRight input //
        prior.1 < index.1} := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight input)).final
  let target := canonicalFinalTrueVertexEquiv P newRight input family
    (.inl index)
  have hcard := Nat.card_congr
    (canonicalEarlierBaseRightEquiv P newRight input family index)
  calc
    (canonicalFinalRightRowEquiv P newRight input family
        (.inl index)).val =
        ((labelledSideVertexEquiv final.code true) target).val := rfl
    _ = Nat.card {vertex :
          {v : Fin final.code.shape.vertexCount //
            labelledVertexSide final.code v = true} // vertex < target} := by
          exact ShapeCode.orderIsoFinOfCardEq_symm_val_eq_card_lt _ target
    _ = Nat.card {prior : CanonicalBaseRightIndex P newRight input //
          prior.1 < index.1} := hcard.symm

end SymPlGH.Bridge
