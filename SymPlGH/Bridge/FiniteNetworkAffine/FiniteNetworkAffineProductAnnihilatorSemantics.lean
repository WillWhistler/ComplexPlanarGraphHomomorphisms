module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductAnnihilatorRows

/-!
# Numeric meaning of product-factor annihilator rows

The fixed-width split used by the label decoder and the sparse flat
variable indices used by the row printer read the same numeric entries.
This identifies the printed system's solution predicate with the
canonical product-label membership predicate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open FiniteNetworkCyclicSmith
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private def wordAt (word : List ℕ) (index : ℕ) : ℕ :=
  word[index]?.getD 0

private theorem splitLengths_flat_index
    (edgeCount width : ℕ) (word : List ℕ)
    (edge : Fin edgeCount) (factor : Fin width) :
    wordAt
      ((getElem?
        ((List.replicate edgeCount width).splitLengths word)
        edge.val).getD []) factor.val =
      wordAt word (edge.val * width + factor.val) := by
  induction edgeCount generalizing word with
  | zero => exact Fin.elim0 edge
  | succ edgeCount ih =>
      cases edge using Fin.cases with
      | zero =>
          simp [wordAt, List.replicate_succ,
            List.splitLengths_cons,
            factor.isLt]
      | succ edge =>
          have htail := ih (word.drop width) edge
          simpa [wordAt, List.replicate_succ,
            List.splitLengths_cons,
            List.getElem?_drop, Nat.succ_mul,
            Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using htail

private theorem annihilatorRows_equations_iff
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    (edgeCount : ℕ) (word : List ℕ) :
    (∀ row ∈ C.annihilatorRows edgeCount,
      ((row.1.map fun term =>
        term.2 * wordAt word term.1).sum % C.commonModulus) =
          row.2) ↔
      ∀ (edge : Fin edgeCount) (factor : Fin C.factorCount),
        (C.order factor *
          wordAt word (C.variableIndex edge.val factor.val)) %
            C.commonModulus = 0 := by
  constructor
  · intro hrow edge factor
    have hmem : C.annihilatorRow edge.val factor ∈
        C.annihilatorRows edgeCount := by
      apply List.mem_flatMap.mpr
      refine ⟨edge.val, by simp, ?_⟩
      exact List.mem_ofFn.mpr ⟨factor, rfl⟩
    exact (C.annihilatorRow_equation_iff edge.val factor
      (wordAt word)).mp (hrow _ hmem)
  · intro hfactor row hrow
    obtain ⟨edge, hedge, hentry⟩ :=
      List.mem_flatMap.mp hrow
    obtain ⟨factor, heq⟩ := List.mem_ofFn.mp hentry
    subst row
    exact (C.annihilatorRow_equation_iff edge factor
      (wordAt word)).mpr
        (hfactor ⟨edge, List.mem_range.mp hedge⟩ factor)

/-- The actual sparse numeric `SystemSolution` predicate for the
printed annihilator rows is exactly the fixed product label-word
membership condition. This is the no-extra-coordinate property used
by later affine system assembly. -/
theorem FixedAffineProductPresentation.annihilatorSystem_solution_iff
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    (edgeCount : ℕ) (word : List ℕ) :
    SystemSolution C.commonModulus
        (edgeCount * C.factorCount,
          C.annihilatorRows edgeCount) word ↔
      C.LabelWordValid edgeCount word := by
  let blocks :=
    (List.replicate edgeCount C.factorCount).splitLengths word
  have hblocksLength : blocks.length = edgeCount := by
    simp [blocks]
  have hsum :
      (List.replicate edgeCount C.factorCount).sum =
        edgeCount * C.factorCount := by simp
  constructor
  · rintro ⟨_, hwordLength, hcanonical, hequations⟩
    have hrowLengths :
        blocks.map List.length =
          List.replicate edgeCount C.factorCount := by
      exact List.map_splitLengths_length word _
        (by rw [hsum, hwordLength])
    refine ⟨hwordLength, ?_⟩
    intro row hrow
    have hlength : row.length = C.factorCount := by
      have hmem : row.length ∈ blocks.map List.length :=
        List.mem_map.mpr ⟨row, hrow, rfl⟩
      rw [hrowLengths] at hmem
      exact (List.mem_replicate.mp hmem).2
    refine ⟨hlength, ?_⟩
    obtain ⟨edgeIndex, hedgeIndex, hselected⟩ :=
      List.mem_iff_getElem.mp hrow
    let edge : Fin edgeCount :=
      ⟨edgeIndex, by simpa [hblocksLength] using hedgeIndex⟩
    intro factor
    have hsplit := splitLengths_flat_index edgeCount
      C.factorCount word edge factor
    have hrowValue :
        wordAt row factor.val =
          wordAt word (C.variableIndex edge.val factor.val) := by
      rw [List.getElem?_eq_getElem hedgeIndex,
        hselected] at hsplit
      simpa [FixedAffineProductPresentation.variableIndex]
        using hsplit
    constructor
    · change wordAt row factor.val < C.commonModulus
      rw [hrowValue]
      have hindex := C.variableIndex_lt edgeCount edge factor
      have hindexWord :
          C.variableIndex edge.val factor.val < word.length := by
        rw [hwordLength]
        exact hindex
      have hlookup :
          wordAt word (C.variableIndex edge.val factor.val) =
            word[C.variableIndex edge.val factor.val] := by
        simp [wordAt, List.getElem?_eq_getElem hindexWord]
      rw [hlookup]
      exact hcanonical _ (List.getElem_mem hindexWord)
    · change (C.order factor * wordAt row factor.val) %
          C.commonModulus = 0
      rw [hrowValue]
      exact (annihilatorRows_equations_iff C edgeCount word).mp
        hequations edge factor
  · intro hvalid
    have hrows : ∀ row ∈ blocks, C.StateRowValid row :=
      hvalid.2
    have hflatten : blocks.flatten = word := by
      exact List.flatten_splitLengths word
        (List.replicate edgeCount C.factorCount)
        (by rw [hsum, hvalid.1])
    refine ⟨C.annihilatorRows_systemValid edgeCount,
      hvalid.1, ?_, ?_⟩
    · intro value hvalue
      rw [← hflatten] at hvalue
      obtain ⟨row, hrow, hentry⟩ :=
        List.mem_flatten.mp hvalue
      obtain ⟨index, hindex, heq⟩ :=
        List.mem_iff_getElem.mp hentry
      let factor : Fin C.factorCount :=
        ⟨index, by simpa [(hrows row hrow).1] using hindex⟩
      have hbound := (hrows row hrow).2 factor |>.1
      change row[index]?.getD 0 < C.commonModulus at hbound
      rw [List.getElem?_eq_getElem hindex, heq] at hbound
      exact hbound
    · apply (annihilatorRows_equations_iff C edgeCount word).mpr
      intro edge factor
      have hedge : edge.val < blocks.length := by
        simp [hblocksLength, edge.isLt]
      let row := blocks[edge.val]
      have hrow : row ∈ blocks := List.getElem_mem hedge
      have hkernel := (hrows row hrow).2 factor |>.2
      have hsplit := splitLengths_flat_index edgeCount
        C.factorCount word edge factor
      rw [List.getElem?_eq_getElem hedge] at hsplit
      change wordAt row factor.val =
        wordAt word (edge.val * C.factorCount + factor.val)
        at hsplit
      change (C.order factor *
        wordAt word (edge.val * C.factorCount + factor.val)) %
          C.commonModulus = 0
      rw [← hsplit]
      exact hkernel

end SymPlGH.Bridge
