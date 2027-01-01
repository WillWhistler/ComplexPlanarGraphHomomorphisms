module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandLeafControls
public import Mathlib.Data.List.Sort

/-!
# Prefixes of the physical signed-NAND unary rotations

The grouped source printer keeps unary scope IDs in increasing source
order. These lemmas identify the exact row before each marker insertion,
including a first unary at a vertex with no binary incidence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

private theorem sorted_filter_lt_succ (row : List ℕ)
    (hrow : row.SortedLT) (bound : ℕ) :
    row.filter (fun id => decide (id < bound + 1)) =
      row.filter (fun id => decide (id < bound)) ++
        if bound ∈ row then [bound] else [] := by
  induction row with
  | nil => simp
  | cons head tail ih =>
      have htail : tail.SortedLT := hrow.pairwise.tail.sortedLT
      have hhead : ∀ id ∈ tail, head < id := by
        intro id hid
        exact List.rel_of_pairwise_cons hrow.pairwise hid
      by_cases hless : head < bound
      · have hne : head ≠ bound := by omega
        have hnext : head < bound + 1 := by omega
        rw [List.filter_cons, List.filter_cons, ih htail]
        simp [hless, hnext, hne.symm]
      · by_cases heq : head = bound
        · subst head
          have htailLarge : ∀ id ∈ tail, ¬ id < bound + 1 := by
            intro id hid
            have := hhead id hid
            omega
          have htailOld : ∀ id ∈ tail, ¬ id < bound := by
            intro id hid
            have := hhead id hid
            omega
          have hnew : tail.filter (fun id => decide (id < bound + 1)) = [] :=
            List.filter_eq_nil_iff.mpr (by
              intro id hid
              simp [htailLarge id hid])
          have hold : tail.filter (fun id => decide (id < bound)) = [] :=
            List.filter_eq_nil_iff.mpr (by
              intro id hid
              simp [htailOld id hid])
          simp only [List.filter_cons]
          rw [hnew, hold]
          simp
        · have hlarge : bound < head := by omega
          have htailLarge : ∀ id ∈ tail, ¬ id < bound + 1 := by
            intro id hid
            have := hhead id hid
            omega
          have htailOld : ∀ id ∈ tail, ¬ id < bound := by
            intro id hid
            have := hhead id hid
            omega
          have hnot : bound ∉ tail := by
            intro hid
            have := hhead bound hid
            omega
          have hnew : tail.filter (fun id => decide (id < bound + 1)) = [] :=
            List.filter_eq_nil_iff.mpr (by
              intro id hid
              simp [htailLarge id hid])
          have hold : tail.filter (fun id => decide (id < bound)) = [] :=
            List.filter_eq_nil_iff.mpr (by
              intro id hid
              simp [htailOld id hid])
          simp only [List.filter_cons]
          rw [hnew, hold]
          have hne' : bound ≠ head := Ne.symm heq
          simp [hnot, hne', hlarge, hless]

/-- The source-paid occurrence printer retains original flattened
scope positions in their increasing order. -/
theorem caiFuSignedNandVariableOccurrenceIdsProgram_sorted
    (vertex : ℕ) (entries : List ℕ) :
    (caiFuSignedNandVariableOccurrenceIdsProgram.run
      (vertex, entries)).SortedLT := by
  rw [caiFuSignedNandVariableOccurrenceIdsProgram_run]
  have hfull :
      ((entries.mapIdx (fun id value => (id, value))).map
        Prod.fst) = List.range entries.length := by
    simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map,
      List.map_map, Function.comp_def]
  have hsub : List.Sublist
      (((entries.mapIdx (fun id value => (id, value))).filter
        (fun entry => vertex = entry.2)).map Prod.fst)
          (List.range entries.length) := by
    rw [← hfull]
    exact (List.filter_sublist (l :=
      entries.mapIdx (fun id value => (id, value)))).map _
  exact ((List.sortedLT_range entries.length).pairwise.sublist
    hsub).sortedLT

/-- Filtering to the unary suffix leaves a strictly increasing list
of public scope IDs at every source variable. -/
theorem caiFuSignedNandUnaryRowsProgram_sorted
    (g : MixedCode) (vertex : Fin g.vertices) :
    ((caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt)).SortedLT := by
  let code := mixedToBinaryUnaryRaw g
  have hvertex : vertex.val < code.variableCount := by
    simp [code, mixedToBinaryUnaryRaw]
  have hrow := caiFuSignedNandAllOccurrenceRowsProgram_get
    code ⟨vertex.val, hvertex⟩
  have hrowLength : vertex.val <
      (caiFuSignedNandAllOccurrenceRowsProgram.run code).length := by
    simpa using hvertex
  rw [List.getElem?_eq_getElem hrowLength] at hrow
  have hrow' :
      (caiFuSignedNandAllOccurrenceRowsProgram.run code)[vertex.val]'hrowLength =
        caiFuSignedNandVariableOccurrenceIdsProgram.run
          (vertex.val, code.scopeOccurrenceRow) :=
    Option.some.inj hrow
  simp only [caiFuSignedNandUnaryRowsProgram_run,
    List.getElem_map]
  rw [hrow']
  exact ((caiFuSignedNandVariableOccurrenceIdsProgram_sorted
    vertex.val code.scopeOccurrenceRow).pairwise.filter _).sortedLT

/-- Advancing across unary occurrence `index` appends its public
port ID to exactly the row of its original source variable. The
statement includes repeated unary labels and repeated placements. -/
theorem caiFuSignedNandUnaryRow_prefix_succ
    (g : MixedCode) (vertex : Fin g.vertices)
    (index : Fin g.unaries.length) :
    let row := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt)
    row.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val + 1)) =
      row.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val)) ++
      if g.unaries[index.val].1 = vertex.val then
        [2 * g.edges.length + index.val] else [] := by
  dsimp
  let row := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
    rw [caiFuSignedNandUnaryRowsProgram_length]
    exact vertex.isLt)
  have hmem :
      2 * g.edges.length + index.val ∈ row ↔
        g.unaries[index.val].1 = vertex.val := by
    rw [caiFuSignedNandUnaryRowsProgram_mem]
    constructor
    · rintro ⟨_, hindex, hvalue⟩
      have hoption :
          (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[
            2 * g.edges.length + index.val]? = some vertex.val := by
        rw [List.getElem?_eq_getElem hindex, hvalue]
      rw [caiFuSignedNand_unaryScopeID g index] at hoption
      exact Option.some.inj hoption
    · intro hvalue
      have hindex : 2 * g.edges.length + index.val <
          (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
        rw [caiFuSignedNand_scopeOccurrenceRow_length]
        omega
      refine ⟨by omega, hindex, ?_⟩
      have hoption := caiFuSignedNand_unaryScopeID g index
      rw [List.getElem?_eq_getElem hindex] at hoption
      exact Option.some.inj hoption |>.trans hvalue
  rw [sorted_filter_lt_succ row
    (caiFuSignedNandUnaryRowsProgram_sorted g vertex)
    (2 * g.edges.length + index.val)]
  simp only [hmem]
  rfl

/-- One physical unary step extends the printed candidate cyclic row
at exactly its source variable, after all already present ports.
The binary LR prefix is unaffected by this source index. -/
theorem caiFuSignedNandCandidateRow_prefix_succ
    (g : MixedCode) (hg : g.Valid 1 1)
    (vertex : Fin g.vertices)
    (index : Fin g.unaries.length) :
    let row := (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt)
    row.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val + 1)) =
      row.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val)) ++
      if g.unaries[index.val].1 = vertex.val then
        [2 * g.edges.length + index.val] else [] := by
  dsimp
  rw [caiFuSignedNandPlanarCandidateRows_get]
  simp only [List.filter_append]
  let binary := (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
    rw [caiFuSignedNandLREdgeRows_length]
    exact vertex.isLt)
  have hbinary (count : ℕ) :
      binary.filter (fun id =>
        decide (id < 2 * g.edges.length + count)) = binary := by
    apply List.filter_eq_self.mpr
    intro id hmem
    have hsmall := caiFuSignedNandLREdgeRows_id_lt
      g hg vertex id hmem
    exact decide_eq_true (by omega)
  simp only [Nat.add_assoc]
  rw [hbinary (index.val + 1), hbinary index.val]
  simp only [← Nat.add_assoc]
  rw [caiFuSignedNandUnaryRow_prefix_succ g vertex index]
  simp only [List.append_assoc]

end SymPlGH.Bridge
