module

public import SymPlGH.Problem.ShoreRestriction
public import Mathlib.Logic.Equiv.Sum

/-!
# The two sides of a closed vertex selection

The kept and discarded sets partition both shores and all edge
occurrences. Since each edge stays inside one part, the degree of
a retained vertex agrees with its original degree.
-/

@[expose] public section

noncomputable section

open Classical

namespace SymPlGH.TwoSorted.GraphCode.ClosedSelection

variable {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)

/-- The complementary closed selection. -/
def complement : g.ClosedSelection valid where
  vertices := S.verticesᶜ
  edgeClosed e := not_congr (S.edgeClosed e)

/-- The left vertices split between a closed selection and its complement. -/
def leftSplit : Fin S.code.leftVertices ⊕ Fin S.complement.code.leftVertices ≃ Fin g.leftVertices :=
  (Equiv.sumCongr S.leftNumbering S.complement.leftNumbering).trans
    (Equiv.sumCompl (fun v : Fin g.leftVertices => Sum.inl v ∈ S.vertices))

/-- The right vertices split between a closed selection and its complement. -/
def rightSplit : Fin S.code.rightVertices ⊕ Fin S.complement.code.rightVertices ≃ Fin g.rightVertices :=
  (Equiv.sumCongr S.rightNumbering S.complement.rightNumbering).trans
    (Equiv.sumCompl (fun v : Fin g.rightVertices => Sum.inr v ∈ S.vertices))

/-- The edges split between a closed selection and its complement. -/
def edgeSplit : Fin S.code.edges.length ⊕ Fin S.complement.code.edges.length ≃ Fin g.edges.length :=
  (Equiv.sumCongr S.edgeEquiv S.complement.edgeEquiv).trans
    (Equiv.sumCompl (fun e : Fin g.edges.length => (g.toGraph valid).src e ∈ S.vertices))

/-- Kept left vertices keep their numbers. -/
@[simp] theorem leftSplit_inl (v : Fin S.code.leftVertices) :
    S.leftSplit (.inl v) = (S.leftNumbering v).val := rfl

/-- Discarded left vertices keep their numbers. -/
@[simp] theorem leftSplit_inr (v : Fin S.complement.code.leftVertices) :
    S.leftSplit (.inr v) = (S.complement.leftNumbering v).val := rfl

/-- Kept right vertices keep their numbers. -/
@[simp] theorem rightSplit_inl (v : Fin S.code.rightVertices) :
    S.rightSplit (.inl v) = (S.rightNumbering v).val := rfl

/-- Discarded right vertices keep their numbers. -/
@[simp] theorem rightSplit_inr (v : Fin S.complement.code.rightVertices) :
    S.rightSplit (.inr v) = (S.complement.rightNumbering v).val := rfl

/-- The edge split sends an edge of the selection to its lift. -/
@[simp] theorem edgeSplit_inl (e : Fin S.code.edges.length) :
    S.edgeSplit (.inl e) = S.edgeLift e := rfl

/-- The edge split sends an edge of the complement to its lift. -/
@[simp] theorem edgeSplit_inr (e : Fin S.complement.code.edges.length) :
    S.edgeSplit (.inr e) = S.complement.edgeLift e := rfl

/-- The left numbering sends the source of a restricted edge to the source of its lifted edge. -/
theorem source_numbering (e : Fin S.code.edges.length) :
    (S.leftNumbering ⟨(S.code.edges.get e).1, (S.code_valid e).1⟩).val =
      ⟨(g.edges.get (S.edgeLift e)).1, (valid (S.edgeLift e)).1⟩ :=
  Sum.inl.inj (S.vertexLift_source e)

/-- The right numbering sends the target of a restricted edge to the target of its lifted edge. -/
theorem target_numbering (e : Fin S.code.edges.length) :
    (S.rightNumbering ⟨(S.code.edges.get e).2, (S.code_valid e).2⟩).val =
      ⟨(g.edges.get (S.edgeLift e)).2, (valid (S.edgeLift e)).2⟩ :=
  Sum.inr.inj (S.vertexLift_target e)

/-- A left vertex of the restriction has its original left degree. -/
theorem leftDegree (v : Fin S.code.leftVertices) :
    S.code.leftDegree v = g.leftDegree (S.leftNumbering v).val := by
  let old := (S.leftNumbering v).val
  let count (e : Fin g.edges.length) := if (g.edges.get e).1 = old.val then 1 else 0
  let active (e : Fin S.code.edges.length) := if (S.code.edges.get e).1 = v.val then 1 else 0
  have activeRead (e : Fin S.code.edges.length) : count (S.edgeLift e) = active e := by
    let site : Fin S.code.leftVertices := ⟨(S.code.edges.get e).1, (S.code_valid e).1⟩
    have read : (S.leftNumbering site).val.val = (g.edges.get (S.edgeLift e)).1 :=
      congrArg Fin.val (S.source_numbering e)
    have same : ((S.leftNumbering site).val.val = old.val) ↔ site.val = v.val :=
      ⟨fun h => congrArg Fin.val (S.leftNumbering.injective (Subtype.ext (Fin.ext h))),
       fun h => congrArg (fun i => (S.leftNumbering i).val.val) (Fin.ext h)⟩
    change (if (g.edges.get (S.edgeLift e)).1 = old.val then 1 else 0) =
      (if site.val = v.val then 1 else 0)
    rw [← read]; simp only [same]
  have inactiveRead (e : Fin S.complement.code.edges.length) : count (S.complement.edgeLift e) = 0 := by
    have notEq : (g.edges.get (S.complement.edgeLift e)).1 ≠ old.val := by
      intro eq
      have hmem := (S.complement.edgeEquiv e).property
      apply hmem
      have same : (⟨(g.edges.get (S.complement.edgeLift e)).1,
          (valid (S.complement.edgeLift e)).1⟩ : Fin g.leftVertices) = old := Fin.ext eq
      change Sum.inl (⟨(g.edges.get (S.complement.edgeLift e)).1, _⟩ : Fin g.leftVertices) ∈ S.vertices
      rw [same]
      exact (S.leftNumbering v).property
    exact ite_eq_right notEq
  simp only [GraphCode.leftDegree, Finset.card_filter]
  change (∑ e, active e) = ∑ e, count e
  rw [← S.edgeSplit.sum_comp count, Fintype.sum_sum_type]
  simp only [edgeSplit_inl, edgeSplit_inr, activeRead, inactiveRead, Finset.sum_const_zero, add_zero]

/-- A right vertex of the restriction has its original right degree. -/
theorem rightDegree (v : Fin S.code.rightVertices) :
    S.code.rightDegree v = g.rightDegree (S.rightNumbering v).val := by
  let old := (S.rightNumbering v).val
  let count (e : Fin g.edges.length) := if (g.edges.get e).2 = old.val then 1 else 0
  let active (e : Fin S.code.edges.length) := if (S.code.edges.get e).2 = v.val then 1 else 0
  have activeRead (e : Fin S.code.edges.length) : count (S.edgeLift e) = active e := by
    let site : Fin S.code.rightVertices := ⟨(S.code.edges.get e).2, (S.code_valid e).2⟩
    have read : (S.rightNumbering site).val.val = (g.edges.get (S.edgeLift e)).2 :=
      congrArg Fin.val (S.target_numbering e)
    have same : ((S.rightNumbering site).val.val = old.val) ↔ site.val = v.val :=
      ⟨fun h => congrArg Fin.val (S.rightNumbering.injective (Subtype.ext (Fin.ext h))),
       fun h => congrArg (fun i => (S.rightNumbering i).val.val) (Fin.ext h)⟩
    change (if (g.edges.get (S.edgeLift e)).2 = old.val then 1 else 0) =
      (if site.val = v.val then 1 else 0)
    rw [← read]; simp only [same]
  have inactiveRead (e : Fin S.complement.code.edges.length) : count (S.complement.edgeLift e) = 0 := by
    have notEq : (g.edges.get (S.complement.edgeLift e)).2 ≠ old.val := by
      intro eq
      have hmem := (S.complement.edgeClosed (S.complement.edgeLift e)).mp (S.complement.edgeEquiv e).property
      apply hmem
      have same : (⟨(g.edges.get (S.complement.edgeLift e)).2,
          (valid (S.complement.edgeLift e)).2⟩ : Fin g.rightVertices) = old := Fin.ext eq
      change Sum.inr (⟨(g.edges.get (S.complement.edgeLift e)).2, _⟩ : Fin g.rightVertices) ∈ S.vertices
      rw [same]
      exact (S.rightNumbering v).property
    exact ite_eq_right notEq
  simp only [GraphCode.rightDegree, Finset.card_filter]
  change (∑ e, active e) = ∑ e, count e
  rw [← S.edgeSplit.sum_comp count, Fintype.sum_sum_type]
  simp only [edgeSplit_inl, edgeSplit_inr, activeRead, inactiveRead, Finset.sum_const_zero, add_zero]

end SymPlGH.TwoSorted.GraphCode.ClosedSelection
