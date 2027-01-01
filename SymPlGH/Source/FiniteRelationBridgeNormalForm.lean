/-
Adapted from `undec-formal/Undec/Core/Holant/Source/FiniteRelationBridgeNormalForm.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`; module-system wrappers removed; imports resolved to SymPlGH modules.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.FiniteRelationBridge

/-!
# Exact normal form for one added component edge

The bridge quotient equivalence identifies a newly joined class
with an old class, after replacing the second selected old class by the
first.  Here we expose its pointwise if-and-only-if form for use in finite
contraction traces.
-/

@[expose] public section

namespace SymPlGH.Source.FiniteRelation

open Permutation

variable {α : Type*}

/-- Adding an edge between distinct generated classes identifies exactly
those old classes selected by `normaliseBridgeClass`. -/
theorem eqvGen_bridge_iff_normaliseBridgeClass
    (relation : α → α → Prop)
    (first second left right : α)
    (hseparate : ¬ Relation.EqvGen relation first second) :
    Relation.EqvGen (Bridge relation first second) left right ↔
      normaliseBridgeClass relation first second
          (⟦left⟧ : ClosureQuotient relation) =
        normaliseBridgeClass relation first second
          (⟦right⟧ : ClosureQuotient relation) := by
  constructor
  · exact normaliseBridgeClass_eq_of_eqvGen hseparate
  · intro hnormal
    have himage := congrArg
      (oldClassToBridgeClass relation first second) hnormal
    have hleft :=
      oldClassToBridgeClass_bridgeClassToOldComplement
        relation first second hseparate
        (⟦left⟧ : ClosureQuotient
          (Bridge relation first second))
    have hright :=
      oldClassToBridgeClass_bridgeClassToOldComplement
        relation first second hseparate
        (⟦right⟧ : ClosureQuotient
          (Bridge relation first second))
    exact Quotient.exact (hleft.symm.trans (himage.trans hright))

/-- Bridge endpoints may be replaced by representatives of their old
generated classes. This avoids depending on which darts of two vertices
are selected by a physical edge. -/
theorem eqvGen_bridge_iff_of_related_endpoints
    (relation : α → α → Prop)
    (first second first' second' left right : α)
    (hfirst : Relation.EqvGen relation first first')
    (hsecond : Relation.EqvGen relation second second') :
    Relation.EqvGen (Bridge relation first second) left right ↔
      Relation.EqvGen (Bridge relation first' second') left right := by
  have hforward :
      ∀ x y, Bridge relation first second x y →
        Relation.EqvGen (Bridge relation first' second') x y := by
    intro x y h
    rcases h with hr | ⟨hx, hy⟩
    · exact (eqvGen_le_bridge relation first' second' x y)
        (Relation.EqvGen.rel _ _ hr)
    · simpa [hx, hy] using
        (Relation.EqvGen.trans _ _ _
          ((eqvGen_le_bridge relation first' second' first first') hfirst)
          (Relation.EqvGen.trans _ _ _
            (eqvGen_bridge_selected relation first' second')
            ((eqvGen_le_bridge relation first' second' second' second) hsecond.symm)))
  have hbackward :
      ∀ x y, Bridge relation first' second' x y →
        Relation.EqvGen (Bridge relation first second) x y := by
    intro x y h
    rcases h with hr | ⟨hx, hy⟩
    · exact (eqvGen_le_bridge relation first second x y)
        (Relation.EqvGen.rel _ _ hr)
    · simpa [hx, hy] using
        (Relation.EqvGen.trans _ _ _
          ((eqvGen_le_bridge relation first second first' first) hfirst.symm)
          (Relation.EqvGen.trans _ _ _
            (eqvGen_bridge_selected relation first second)
            ((eqvGen_le_bridge relation first second second second') hsecond)))
  constructor
  · exact eqvGen_map_of_rel id hforward
  · exact eqvGen_map_of_rel id hbackward

end SymPlGH.Source.FiniteRelation
