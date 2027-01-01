module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandFinalNearComparison
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnselectedTargetRotation

/-!
# Next unary occurrence at one signed-NAND source variable

If a unary is not the last one naming its variable, the next unary
there physically attaches after its public scope port. This is the
remaining source-order case for the complete even rotation table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- Every non-final unary's public port is an actual attachment site
for the next unary at the same source variable. -/
theorem caiFuSignedNandUnaryPort_nextSite
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.unaries.length)
    (hnotfinal : ∃ later : Fin g.unaries.length,
      index.val < later.val ∧
        g.unaries[later.val].1 =
          g.unaries[index.val].1) :
    ∃ later : Fin g.unaries.length,
      caiFuSignedNandUnaryLeafSite g hg later =
        some (2 * g.edges.length + index.val) := by
  let vertex := caiFuSignedNandUnaryVertex g hg index
  let unary :=
    (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt)
  let current := 2 * g.edges.length + index.val
  have hcurrentBound : current <
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length]
    dsimp [current]
    omega
  have hcurrentScope :
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[current] =
        vertex.val := by
    have h := caiFuSignedNand_unaryScopeID g index
    change (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[current]? =
      some vertex.val at h
    rw [List.getElem?_eq_getElem hcurrentBound] at h
    exact Option.some.inj h
  have hcurrentMem : current ∈ unary :=
    (caiFuSignedNandUnaryRowsProgram_mem
      g vertex current).mpr
      ⟨by dsimp [current]; omega,
        ⟨hcurrentBound, hcurrentScope⟩⟩
  obtain ⟨suffix, hsplit⟩ := sortedLT_split_at_member
    unary (caiFuSignedNandUnaryRowsProgram_sorted g vertex)
    current hcurrentMem
  let before := unary.filter (fun id => decide (id < current))
  change unary = before ++ current :: suffix at hsplit
  obtain ⟨witness, hafter, hsame⟩ := hnotfinal
  let witnessID := 2 * g.edges.length + witness.val
  have hwitnessBound : witnessID <
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length]
    dsimp [witnessID]
    omega
  have hwitnessScope :
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[witnessID] =
        vertex.val := by
    have h := caiFuSignedNand_unaryScopeID g witness
    change (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[witnessID]? =
      some g.unaries[witness.val].1 at h
    rw [List.getElem?_eq_getElem hwitnessBound] at h
    exact (Option.some.inj h).trans hsame
  have hwitnessMem : witnessID ∈ unary :=
    (caiFuSignedNandUnaryRowsProgram_mem
      g vertex witnessID).mpr
      ⟨by dsimp [witnessID]; omega,
        ⟨hwitnessBound, hwitnessScope⟩⟩
  have hsuffixNonempty : suffix ≠ [] := by
    intro hempty
    have hmem : witnessID ∈ before ++ [current] := by
      simpa [hsplit, hempty] using hwitnessMem
    rcases List.mem_append.mp hmem with hbefore | hlast
    · have hless := (List.mem_filter.mp hbefore).2
      have hless' : witnessID < current :=
        of_decide_eq_true hless
      dsimp [witnessID, current] at hless'
      omega
    · have heq : witnessID = current := by simpa using hlast
      dsimp [witnessID, current] at heq
      omega
  obtain ⟨next, tail, hsuffix⟩ :=
    List.exists_cons_of_ne_nil hsuffixNonempty
  have hrow : unary = before ++ current :: next :: tail := by
    rw [hsuffix] at hsplit
    exact hsplit
  have hnextMem : next ∈ unary := by
    rw [hrow]
    exact List.mem_append_right _ (by simp)
  obtain ⟨hnextBase, ⟨hnextBound, hnextScope⟩⟩ :=
    (caiFuSignedNandUnaryRowsProgram_mem
      g vertex next).mp hnextMem
  let nextNumber := next - 2 * g.edges.length
  have hnextNumber : nextNumber < g.unaries.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length] at hnextBound
    dsimp [nextNumber]
    omega
  let later : Fin g.unaries.length :=
    ⟨nextNumber, hnextNumber⟩
  have hnextID : next = 2 * g.edges.length + later.val := by
    dsimp [later, nextNumber]
    omega
  have hvertexLater :
      caiFuSignedNandUnaryVertex g hg later = vertex := by
    apply Fin.ext
    have h := caiFuSignedNand_unaryScopeID g later
    rw [← hnextID] at h
    rw [List.getElem?_eq_getElem hnextBound] at h
    exact (Option.some.inj h).symm.trans hnextScope
  have htailSorted :
      (current :: next :: tail).Pairwise (· < ·) := by
    have h :=
      (caiFuSignedNandUnaryRowsProgram_sorted
        g vertex).pairwise.drop (i := before.length)
    change (unary.drop before.length).Pairwise (· < ·) at h
    rw [hrow, List.drop_append_length] at h
    exact h
  have hcurrentNext : current < next :=
    List.rel_of_pairwise_cons htailSorted (by simp)
  have hnextTail : ∀ id ∈ tail, next < id := by
    intro id hid
    exact List.rel_of_pairwise_cons
      htailSorted.tail hid
  have hfilter :
      unary.filter (fun id => decide (id < next)) =
        before ++ [current] := by
    rw [hrow, List.filter_append]
    have hbefore :
        before.filter (fun id => decide (id < next)) =
          before := by
      apply List.filter_eq_self.mpr
      intro id hid
      have hless : id < current :=
        of_decide_eq_true (List.mem_filter.mp hid).2
      exact decide_eq_true (by omega)
    have htail :
        tail.filter (fun id => decide (id < next)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro id hid
      simp only [decide_eq_true_eq]
      have := hnextTail id hid
      omega
    simp [hbefore, htail, hcurrentNext]
  refine ⟨later, ?_⟩
  unfold caiFuSignedNandUnaryLeafSite
  rw [caiFuSignedNandUnaryPriorPorts_eq g hg later]
  simp only [hvertexLater]
  rw [show 2 * g.edges.length + later.val = next from
    hnextID.symm, hfilter]
  simp [current]

end SymPlGH.Bridge
