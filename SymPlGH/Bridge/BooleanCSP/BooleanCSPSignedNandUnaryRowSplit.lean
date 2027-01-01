module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandSelectedRotation

/-!
# Splitting a signed-NAND variable row at one unary occurrence

The source printer places unary scope IDs in increasing order after
the binary LR ports. At a selected unary, the complete final row is
its already printed prefix, followed immediately by that unary port
and any later ports. This keeps duplicate unary labels separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- In a strictly increasing natural-number list, all entries below
an existing value form exactly the list prefix before that value. -/
theorem sortedLT_split_at_member
    (row : List ℕ) (hrow : row.SortedLT)
    (value : ℕ) (hmem : value ∈ row) :
    ∃ suffix : List ℕ,
      row = row.filter (fun id => decide (id < value)) ++
        value :: suffix := by
  induction row with
  | nil => cases hmem
  | cons head tail ih =>
      have htail : tail.SortedLT := hrow.pairwise.tail.sortedLT
      have hhead : ∀ id ∈ tail, head < id := by
        intro id hid
        exact List.rel_of_pairwise_cons hrow.pairwise hid
      by_cases heq : head = value
      · subst head
        have hnone : tail.filter (fun id => decide (id < value)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro id hid
          have hlarge := hhead id hid
          simp [show ¬ id < value by omega]
        refine ⟨tail, ?_⟩
        simp [hnone]
      · have htailMem : value ∈ tail := by
          have hne : value ≠ head := Ne.symm heq
          simpa only [List.mem_cons, hne, false_or] using hmem
        have hless : head < value := by
          have h := hhead value htailMem
          omega
        obtain ⟨suffix, hsplit⟩ := ih htail htailMem
        refine ⟨suffix, ?_⟩
        have hfilter :
            (head :: tail).filter (fun id => decide (id < value)) =
              head :: tail.filter (fun id => decide (id < value)) := by
          simp [hless]
        rw [hfilter]
        exact congrArg (List.cons head) hsplit

/-- The final left row at unary occurrence `index` has exactly its
physical pre-insertion row, then the newly inserted public scope ID,
then the unaries that occur later at that same variable. -/
theorem caiFuSignedNandCandidateRow_split_at_unary
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length) :
    let vertex := caiFuSignedNandUnaryVertex g hg index
    ∃ suffix : List ℕ,
      (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact vertex.isLt) =
      caiFuSignedNandUnaryPriorPorts g hg index ++
        (2 * g.edges.length + index.val) :: suffix := by
  dsimp
  let vertex := caiFuSignedNandUnaryVertex g hg index
  let unary := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
    rw [caiFuSignedNandUnaryRowsProgram_length]
    exact vertex.isLt)
  have hscopeBound :
      2 * g.edges.length + index.val <
        (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length]
    omega
  have hscope :
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[
        2 * g.edges.length + index.val] = vertex.val := by
    have h := caiFuSignedNand_unaryScopeID g index
    rw [List.getElem?_eq_getElem hscopeBound] at h
    exact Option.some.inj h
  have hmem : 2 * g.edges.length + index.val ∈ unary :=
    (caiFuSignedNandUnaryRowsProgram_mem g vertex _).mpr
      ⟨by omega, ⟨hscopeBound, hscope⟩⟩
  obtain ⟨suffix, hsplit⟩ := sortedLT_split_at_member unary
    (caiFuSignedNandUnaryRowsProgram_sorted g vertex)
    (2 * g.edges.length + index.val) hmem
  refine ⟨suffix, ?_⟩
  rw [caiFuSignedNandPlanarCandidateRows_get,
    caiFuSignedNandUnaryPriorPorts_eq g hg index]
  simpa only [List.append_assoc] using congrArg
    (fun row =>
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) ++ row) hsplit

end SymPlGH.Bridge
