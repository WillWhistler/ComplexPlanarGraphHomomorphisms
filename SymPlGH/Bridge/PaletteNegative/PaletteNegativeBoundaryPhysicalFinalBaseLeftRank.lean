module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftRoster
public import SymPlGH.Diagram.ClosedBipartiteVertexRank

/-!
# Literal source-variable prefix in the final physical left shore

The initial left vertices survive every foreign replacement in their
original order, and all inserted gadget vertices follow them. Thus
the recovered left-row index of a source variable remains unchanged,
even when that variable is isolated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))
  (source : PlaneInput (P.extend [] newRight))
  (family : FixedPaletteSubstitution P [] newRight)

private theorem canonicalFinalFalseVertex_base_order
    (first second : Fin source.val.left.length)
    (h : first < second) :
    canonicalFinalFalseVertexEquiv P newRight source family (.inl first) <
      canonicalFinalFalseVertexEquiv P newRight source family (.inl second) := by
  change eliminateForeignLabelsBaseVertex P [] newRight family
      (canonicalExtendedHost P [] newRight source)
        (canonicalBaseLeftVertexEquiv P newRight source first).1 <
    eliminateForeignLabelsBaseVertex P [] newRight family
      (canonicalExtendedHost P [] newRight source)
        (canonicalBaseLeftVertexEquiv P newRight source second).1
  apply eliminateForeignLabelsBaseVertex_lt
  change Fin.castAdd source.val.right.length first <
    Fin.castAdd source.val.right.length second
  exact h

private noncomputable def canonicalEarlierBaseLeftEquiv
    (index : Fin source.val.left.length) :
    {prior : Fin source.val.left.length // prior < index} ≃
    {vertex :
      {v : Fin (eliminateForeignLabels P [] newRight family
        (canonicalExtendedHost P [] newRight source)).final.code.shape.vertexCount //
        labelledVertexSide
          (eliminateForeignLabels P [] newRight family
            (canonicalExtendedHost P [] newRight source)).final.code v = false} //
      vertex < canonicalFinalFalseVertexEquiv P newRight source family
        (.inl index)} := by
  let E := canonicalFinalFalseVertexEquiv P newRight source family
  let encode :
      {prior : Fin source.val.left.length // prior < index} →
      {vertex :
        {v : Fin (eliminateForeignLabels P [] newRight family
          (canonicalExtendedHost P [] newRight source)).final.code.shape.vertexCount //
          labelledVertexSide
            (eliminateForeignLabels P [] newRight family
              (canonicalExtendedHost P [] newRight source)).final.code v = false} //
        vertex < E (.inl index)} :=
    fun prior => ⟨E (.inl prior.1),
      canonicalFinalFalseVertex_base_order P newRight source family
        prior.1 index prior.2⟩
  apply Equiv.ofBijective encode
  constructor
  · intro first second heq
    have he : E (.inl first.1) = E (.inl second.1) :=
      congrArg Subtype.val heq
    have hsource := E.injective he
    exact Subtype.ext (Sum.inl.inj hsource)
  · rintro ⟨vertex, hbelow⟩
    obtain ⟨src, hsrc⟩ := E.surjective vertex
    cases src with
    | inl prior =>
        have hprior : prior < index := by
          by_contra hnot
          have hge : index ≤ prior := le_of_not_gt hnot
          rcases eq_or_lt_of_le hge with heq | hlt
          · subst prior
            exact (lt_irrefl (E (.inl index))) (hsrc ▸ hbelow)
          · have hreverse := canonicalFinalFalseVertex_base_order
              P newRight source family index prior hlt
            exact (not_lt_of_ge hreverse.le) (hsrc ▸ hbelow)
        refine ⟨⟨prior, hprior⟩, ?_⟩
        exact Subtype.ext hsrc
    | inr origin =>
        have hreverse := canonicalFinalFalseVertexEquiv_base_lt_inserted
          P newRight source family index origin
        exact False.elim ((not_lt_of_ge hreverse.le)
          (hsrc ▸ hbelow))

/-- The final recovered left-row index of an original source
variable is its literal source variable index. -/
theorem canonicalFinalLeftRowEquiv_base_val
    (index : Fin source.val.left.length) :
    (canonicalFinalLeftRowEquiv P newRight source family
      (.inl index)).val = index.val := by
  let final := (eliminateForeignLabels P [] newRight family
    (canonicalExtendedHost P [] newRight source)).final
  let target := canonicalFinalFalseVertexEquiv P newRight source family
    (.inl index)
  have hcard := Fintype.card_congr
    (canonicalEarlierBaseLeftEquiv P newRight source family index)
  have hfin :
      Fintype.card {prior : Fin source.val.left.length //
        prior < index} = index.val := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter
        (fun prior : Fin source.val.left.length => prior < index)) =
          Finset.Iio index := by
      ext prior
      simp
    rw [hset]
    exact Fin.card_Iio index
  calc
    (canonicalFinalLeftRowEquiv P newRight source family
        (.inl index)).val =
        ((labelledSideVertexEquiv final.code false) target).val := rfl
    _ = Fintype.card {vertex :
          {v : Fin final.code.shape.vertexCount //
            labelledVertexSide final.code v = false} //
          vertex < target} := by
          change ((Fintype.orderIsoFinOfCardEq _ rfl).symm target).val = _
          simpa only [Nat.card_eq_fintype_card] using
            ShapeCode.orderIsoFinOfCardEq_symm_val_eq_card_lt _ target
    _ = Fintype.card {prior : Fin source.val.left.length //
          prior < index} := hcard.symm
    _ = index.val := hfin

end SymPlGH.Bridge
