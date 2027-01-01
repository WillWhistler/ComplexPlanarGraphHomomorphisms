module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackVisitCoordinates

/-!
# Recover the installed fan operands from a numbered stack visit

The source is an earlier register. Both aliases belong to the
allocated range, and the occupied operands retain their original types.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.ProjectedHostCornerContext

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

/-- The actual numbered path supplies a live source and both
occupied endpoints for the shared-registry fan writer. -/
theorem cornerStackOccupiedVisit_registered
    (directory : ℕ → NativeArchivedHostStrip words ports sources one)
    (mark : LiveHostProjectorMark) (registry : List ℕ) (context : ProjectedHostCornerContext)
    (original : I) (chosen : CornerStackChoice directory context)
    (fits : (context.atMark mark).StripsBelow registry.length)
    (registered : ∀ i < registry.length, registry[i]? = some (directory i).wordAddress.val)
    (visit : BlackCornerOccupiedVisit directory)
    (used : visit ∈ cornerStackOccupiedVisits directory registry.length original context chosen) :
    let shared := context.cornerStackRegistry registry
    let placed := cornerStackDirectory directory registry.length context chosen
    let source := placed visit.address
    visit.address < shared.length ∧ visit.firstAlias+1 < shared.length ∧
      (∀ i < shared.length, shared[i]? = some (placed i).wordAddress.val) ∧
      source = directory visit.address ∧
      ∃ (u v : source.Carrier), HEq u visit.lower ∧ HEq v visit.upper ∧
        placed visit.firstAlias = source.withEnds source.target u ∧
        placed (visit.firstAlias+1) = source.withEnds v source.source := by
  intro shared placed source
  let old := directory visit.address
  let slots := (context.splitCornerStack registry.length).visits
  have visitNo : visit.numbered directory ∈ slots := by
    change _ ∈ (context.splitCornerStack registry.length).visits
    rw [← cornerStackOccupiedVisits_numbered directory registry.length original context chosen]
    exact List.mem_map_of_mem used
  have originalAddress : visit.address ∈ context.enclosingStripAddresses := by
    have sourceAt := List.mem_map_of_mem (f := Prod.fst) visitNo
    change visit.address ∈ ((context.splitCornerStack registry.length).visits.map Prod.fst) at sourceAt
    rw [context.splitCornerStack_sources,List.mem_reverse] at sourceAt
    exact sourceAt
  have earlier := context.enclosingStripAddresses_below mark registry.length fits visit.address originalAddress
  have sourceExact : source = old := cornerStackDirectory_outside directory registry.length context chosen _ (Or.inl
      earlier)
  have full : shared.length = registry.length+2*slots.length := context.cornerStackRegistry_length registry
  obtain ⟨j,read⟩ := List.mem_iff_get.mp visitNo
  have numbered := context.splitCornerStack_numbered registry.length j
  change (slots.get j).2 = registry.length+2*j.val at numbered
  rw [read] at numbered
  have lastFits : visit.firstAlias+1 < shared.length := by
    change visit.firstAlias = registry.length+2*j.val at numbered
    have bound : j.val < slots.length := j.isLt
    omega
  have sourceFits : visit.address < shared.length := by omega
  have fullRegistration := cornerStackRegistry_reads directory registry context chosen registered
    (context.enclosingStripAddresses_below mark registry.length fits)
  obtain ⟨left, right⟩ := cornerStackOccupiedVisits_atAliases directory registry.length original context chosen visit
      used
  have sameOperands (physical : NativeArchivedHostStrip words ports sources one) (eq : physical = old) :
      ∃ (u v : physical.Carrier), HEq u visit.lower ∧ HEq v visit.upper ∧
        placed visit.firstAlias = physical.withEnds physical.target u ∧
        placed (visit.firstAlias+1) = physical.withEnds v physical.source := by
    subst physical
    exact ⟨visit.lower,visit.upper,HEq.rfl,HEq.rfl,left,right⟩
  exact ⟨sourceFits,lastFits,fullRegistration,sourceExact,sameOperands source sourceExact⟩

end SymPlGH.Record.ProjectedHostCornerContext
