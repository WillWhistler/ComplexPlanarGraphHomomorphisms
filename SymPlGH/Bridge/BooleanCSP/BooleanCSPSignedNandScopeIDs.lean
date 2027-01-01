module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandIncidenceWord

/-!
# Exact flattened port IDs of the signed-NAND mixed source

The generic CSP incidence printer numbers ports by flattening the
constraint scopes. These lemmas identify that numbering directly with
the original ordered mixed edge and unary occurrences, including
loops and repetitions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The scope occurrence row of the binary-unary instance of a mixed code lists both endpoints of
    each edge, then the vertex of each unary. -/
theorem caiFuSignedNand_scopeOccurrenceRow
    (g : MixedCode) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow =
      (g.edges.flatMap (fun edge => [edge.1, edge.2.1])) ++
        g.unaries.map Prod.fst := by
  simp [RawInstance.scopeOccurrenceRow, mixedToBinaryUnaryRaw,
    List.flatMap_append, List.flatMap_map]
  rw [List.map_eq_flatMap]

private theorem flatMap_pair_first?
    {α : Type*} (pairs : List α) (first second : α → ℕ) (i : ℕ) :
    (pairs.flatMap (fun pair => [first pair, second pair]))[2 * i]? =
      (pairs[i]?).map first := by
  induction pairs generalizing i with
  | nil => simp
  | cons pair rest ih =>
      cases i with
      | zero => rfl
      | succ j =>
          have hle : 2 ≤ 2 * (j + 1) := by omega
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp [hle])]
          simp only [List.length_cons, List.length_nil, Nat.zero_add]
          have hsub : 2 * (j + 1) - 2 = 2 * j := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact ih j

private theorem flatMap_pair_second?
    {α : Type*} (pairs : List α) (first second : α → ℕ) (i : ℕ) :
    (pairs.flatMap (fun pair => [first pair, second pair]))[2 * i + 1]? =
      (pairs[i]?).map second := by
  induction pairs generalizing i with
  | nil => simp
  | cons pair rest ih =>
      cases i with
      | zero => rfl
      | succ j =>
          have hle : 2 ≤ 2 * (j + 1) + 1 := by omega
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp [hle])]
          simp only [List.length_cons, List.length_nil, Nat.zero_add]
          have hsub : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact ih j

private theorem flatMap_pair_length
    {α : Type*} (pairs : List α) (first second : α → ℕ) :
    (pairs.flatMap (fun pair => [first pair, second pair])).length =
      2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      simp [ih, Nat.mul_add, Nat.add_comm]
      omega

/-- The first port of mixed edge occurrence `i` has the public CSP
scope ID `2*i`. For a loop this remains separate from its second port. -/
theorem caiFuSignedNand_edgeFirstScopeID
    (g : MixedCode) (i : Fin g.edges.length) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[2 * i.val]? =
      some (g.edges[i.val].1) := by
  rw [caiFuSignedNand_scopeOccurrenceRow]
  have hpre : 2 * i.val <
      (g.edges.flatMap (fun edge => [edge.1, edge.2.1])).length := by
    rw [flatMap_pair_length]
    omega
  rw [List.getElem?_append_left hpre]
  rw [flatMap_pair_first?]
  simp

/-- The second port of mixed edge occurrence `i` has the public CSP
scope ID `2*i+1`, even if the two endpoint names are equal. -/
theorem caiFuSignedNand_edgeSecondScopeID
    (g : MixedCode) (i : Fin g.edges.length) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[2 * i.val + 1]? =
      some (g.edges[i.val].2.1) := by
  rw [caiFuSignedNand_scopeOccurrenceRow]
  have hpre : 2 * i.val + 1 <
      (g.edges.flatMap (fun edge => [edge.1, edge.2.1])).length := by
    rw [flatMap_pair_length]
    omega
  rw [List.getElem?_append_left hpre]
  rw [flatMap_pair_second?]
  simp

/-- Unary occurrence `j` follows all binary ports and has public CSP
scope ID `2*|E|+j`. Repeated unary placements retain distinct IDs. -/
theorem caiFuSignedNand_unaryScopeID
    (g : MixedCode) (j : Fin g.unaries.length) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[
      2 * g.edges.length + j.val]? =
        some (g.unaries[j.val].1) := by
  rw [caiFuSignedNand_scopeOccurrenceRow]
  have hpre :
      (g.edges.flatMap (fun edge => [edge.1, edge.2.1])).length ≤
        2 * g.edges.length + j.val := by
    rw [flatMap_pair_length]
    omega
  rw [List.getElem?_append_right hpre]
  rw [flatMap_pair_length]
  have hsub : 2 * g.edges.length + j.val - 2 * g.edges.length =
      j.val := by omega
  rw [hsub, List.getElem?_map,
    List.getElem?_eq_getElem j.isLt]
  rfl

end SymPlGH.Bridge
