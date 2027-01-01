module

public import SymPlGH.Problem.Bipartite.BipartiteVertexLists
public import PlanarHom.GraphComponentMachines

/-!
# Numeric shore ranks agree with canonical typed numbering

The executable shore lists enumerate each shore in increasing public
vertex order. Their first-occurrence indices are precisely the typed
indices used by `shoreNumbering` and `numberedCode`.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

noncomputable section

/-- The left tag number is the index in the left vertex list. -/
theorem leftTagNumber_eq_vertexList_idxOf
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin input.val.vertices)
    (hside : side vertex = false) :
    leftTagNumber (shoreTag input side vertex) =
      (((leftVertexSet input side).sort (· ≤ ·)).map Fin.val).idxOf vertex.val := by
  let shore := leftVertexSet input side
  obtain ⟨index, htag⟩ := shoreTag_left input side vertex hside
  have hnumber : shoreNumbering input side (Sum.inl index) = vertex := by
    have h := (shoreNumbering input side).apply_symm_apply vertex
    change shoreNumbering input side (shoreTag input side vertex) = vertex at h
    rw [htag] at h
    exact h
  have hget : (shore.sort (· ≤ ·))[index.val]'(by
      simpa [shore, leftVertexCount] using index.isLt) = vertex := by
    change (shore.orderEmbOfFin rfl index) = vertex at hnumber
    exact hnumber
  have hlen : index.val < ((shore.sort (· ≤ ·)).map Fin.val).length := by
    simpa [shore, leftVertexCount] using index.isLt
  have hgetVal : ((shore.sort (· ≤ ·)).map Fin.val)[index.val]'hlen =
      vertex.val := by
    simpa only [List.getElem_map] using congrArg Fin.val hget
  have hnodup : ((shore.sort (· ≤ ·)).map Fin.val).Nodup :=
    (shore.sort_nodup (· ≤ ·)).map Fin.val_injective
  calc
    leftTagNumber (shoreTag input side vertex) = index.val := by
      rw [htag]
      rfl
    _ = ((shore.sort (· ≤ ·)).map Fin.val).idxOf vertex.val := by
      rw [← hgetVal]
      exact (hnodup.idxOf_getElem index.val hlen).symm

/-- The right tag number is the index in the right vertex list. -/
theorem rightTagNumber_eq_vertexList_idxOf
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (vertex : Fin input.val.vertices)
    (hside : side vertex = true) :
    rightTagNumber (shoreTag input side vertex) =
      ((((leftVertexSet input side)ᶜ).sort (· ≤ ·)).map Fin.val).idxOf vertex.val := by
  let shore := (leftVertexSet input side)ᶜ
  obtain ⟨index, htag⟩ := shoreTag_right input side vertex hside
  have hnumber : shoreNumbering input side (Sum.inr index) = vertex := by
    have h := (shoreNumbering input side).apply_symm_apply vertex
    change shoreNumbering input side (shoreTag input side vertex) = vertex at h
    rw [htag] at h
    exact h
  have hget : (shore.sort (· ≤ ·))[index.val]'(by
      simpa [shore, rightVertexCount] using index.isLt) = vertex := by
    change (shore.orderEmbOfFin rfl index) = vertex at hnumber
    exact hnumber
  have hlen : index.val < ((shore.sort (· ≤ ·)).map Fin.val).length := by
    simpa [shore, rightVertexCount] using index.isLt
  have hgetVal : ((shore.sort (· ≤ ·)).map Fin.val)[index.val]'hlen =
      vertex.val := by
    simpa only [List.getElem_map] using congrArg Fin.val hget
  have hnodup : ((shore.sort (· ≤ ·)).map Fin.val).Nodup :=
    (shore.sort_nodup (· ≤ ·)).map Fin.val_injective
  calc
    rightTagNumber (shoreTag input side vertex) = index.val := by
      rw [htag]
      rfl
    _ = ((shore.sort (· ≤ ·)).map Fin.val).idxOf vertex.val := by
      rw [← hgetVal]
      exact (hnodup.idxOf_getElem index.val hlen).symm

/-- The numeric endpoint rank read by the physical writer. It returns
the list length when the supplied number is absent. -/
def bipartiteVertexRank (input : PlaneGraphInput)
    (shore : Bool) (vertex : ℕ) : ℕ :=
  (bipartiteVertexNumbers input shore).idxOf vertex

/-- The left rank is the tag number. -/
theorem bipartiteLeftRank_eq_tag
    (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices)
    (hside : bipartiteSide input vertex = false) :
    bipartiteVertexRank input false vertex.val =
      leftTagNumber (shoreTag input (bipartiteSide input) vertex) := by
  rw [bipartiteVertexRank, bipartiteVertexNumbers_false_eq_sorted]
  exact (leftTagNumber_eq_vertexList_idxOf input
    (bipartiteSide input) vertex hside).symm

/-- The right rank is the tag number. -/
theorem bipartiteRightRank_eq_tag
    (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices)
    (hside : bipartiteSide input vertex = true) :
    bipartiteVertexRank input true vertex.val =
      rightTagNumber (shoreTag input (bipartiteSide input) vertex) := by
  rw [bipartiteVertexRank, bipartiteVertexNumbers_true_eq_sorted]
  exact (rightTagNumber_eq_vertexList_idxOf input
    (bipartiteSide input) vertex hside).symm

end
end SymPlGH.GHStatement
