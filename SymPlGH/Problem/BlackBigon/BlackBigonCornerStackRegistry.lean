module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanValue

/-!
# Read the original packet at each successively split frame

The coordinate choice for each layer uses the carrier at that
layer's literal old source. Two aliases keep one exterior endpoint
each and carry the chosen internal coordinates in their physical order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

namespace ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

/-- Each unary frame chooses two coordinates and the one colour
between the two new cut segments. Product frames add no choice. -/
abbrev CornerStackChoice : ProjectedHostCornerContext → Type
  | .hole _ => Unit
  | .strip address _ child => CornerStackChoice child × (directory address).Carrier × (directory address).Carrier × I
  | .leftFactor _ child _ | .rightFactor _ _ child => CornerStackChoice child

/-- `CornerStackChoice directory context` is finite. -/
instance cornerStackChoiceFintype (context : ProjectedHostCornerContext) :
    Fintype (CornerStackChoice directory context) := by
  induction context with
  | hole => exact inferInstanceAs (Fintype Unit)
  | strip address hints child ih =>
    letI := ih
    exact inferInstanceAs (Fintype (CornerStackChoice directory child × (directory address).Carrier ×
      (directory address).Carrier × I))
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih

/-- The colour of a corner context. -/
def cornerStackColour (original : I) : (context : ProjectedHostCornerContext) → CornerStackChoice directory context → I
  | .hole _, _ => original
  | .strip _ _ _, chosen => chosen.2.2.2
  | .leftFactor _ child _, chosen | .rightFactor _ _ child, chosen => cornerStackColour original child chosen

/-- The directory entry of a corner context. -/
def cornerStackDirectory (first : ℕ) :
    (context : ProjectedHostCornerContext) → CornerStackChoice directory context →
      ℕ → NativeArchivedHostStrip words letters sources one
  | .hole _, _ => directory
  | .strip address _ child, chosen => fun i =>
    let old := directory address
    let fresh := first+2*(child.splitCornerStack first).visits.length
    if i = fresh then old.withEnds old.target chosen.2.1
    else if i = fresh+1 then old.withEnds chosen.2.2.1 old.source
    else cornerStackDirectory first child chosen.1 i
  | .leftFactor _ child _, chosen | .rightFactor _ _ child, chosen => cornerStackDirectory first child chosen

/-- Every directory entry outside the newly allocated interval
still carries its previous exact native packet and both endpoints. -/
theorem cornerStackDirectory_outside (first : ℕ) (context : ProjectedHostCornerContext)
    (chosen : CornerStackChoice directory context) (i : ℕ)
    (outside : i < first ∨ first+2*(context.splitCornerStack first).visits.length ≤ i) :
    cornerStackDirectory directory first context chosen i = directory i := by
  induction context with
  | hole => rfl
  | strip address hints child ih =>
    let fresh := first+2*(child.splitCornerStack first).visits.length
    have atLeast : first ≤ fresh := Nat.le_add_right _ _
    have width : first+2*((ProjectedHostCornerContext.strip address hints child).splitCornerStack first).visits.length =
        fresh+2 := by
      simp only [splitCornerStack,List.length_append,List.length_singleton,fresh,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [width] at outside
    have apart : i ≠ fresh ∧ i ≠ fresh+1 := by omega
    have tail : i < first ∨ fresh ≤ i := by omega
    change (if i = fresh then _ else if i = fresh+1 then _ else _) = _
    rw [ite_eq_right apart.1,ite_eq_right apart.2]
    exact ih chosen.1 tail
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih chosen outside

/-- The outermost aliases keep the old exterior coordinates and
use the two chosen internal coordinates on that same carrier. -/
theorem cornerStackDirectory_newVisits (first address : ℕ) (hints : List Unit)
    (child : ProjectedHostCornerContext) (chosen : CornerStackChoice directory (.strip address hints child)) :
    let old := directory address
    let fresh := first+2*(child.splitCornerStack first).visits.length
    let read := cornerStackDirectory directory first (.strip address hints child) chosen
    read fresh = old.withEnds old.target chosen.2.1 ∧ read (fresh+1) = old.withEnds chosen.2.2.1 old.source := by
  simp only [cornerStackDirectory,ite_true,Nat.add_one_ne_self,ite_false,true_and]

/-- The numerical registry stores the original signed word once
at each of its two alias addresses. Only the typed endpoints vary. -/
def cornerStackRegistry (registry : List ℕ) (context : ProjectedHostCornerContext) : List ℕ :=
  registry ++ ((context.splitCornerStack registry.length).visits.flatMap fun visit =>
    let word := registry[visit.1]?.getD 0
    [word,word])

/-- The corner stack registry extends the given registry by two entries per visit of the split
    corner stack. -/
theorem cornerStackRegistry_length (registry : List ℕ) (context : ProjectedHostCornerContext) :
    (cornerStackRegistry registry context).length = registry.length+2*(context.splitCornerStack
        registry.length).visits.length := by
  unfold cornerStackRegistry
  rw [List.length_append]
  congr 1
  generalize (context.splitCornerStack registry.length).visits = visits
  induction visits with
  | nil => rfl
  | cons visit rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

/-- Each entry of the corner stack registry reads the original packet at the visit. -/
theorem cornerStackRegistry_reads (registry : List ℕ) (context : ProjectedHostCornerContext)
    (chosen : CornerStackChoice directory context)
    (registered : ∀ i < registry.length, registry[i]? = some (directory i).wordAddress.val)
    (sourceFits : ∀ i ∈ context.enclosingStripAddresses, i < registry.length) :
    ∀ i < (cornerStackRegistry registry context).length, (cornerStackRegistry registry context)[i]? =
      some (cornerStackDirectory directory registry.length context chosen i).wordAddress.val := by
  induction context with
  | hole hints =>
    simpa only [cornerStackRegistry, splitCornerStack, List.flatMap_nil, List.append_nil,
        cornerStackDirectory] using registered
  | strip address hints child ih =>
    let fresh := registry.length+2*(child.splitCornerStack registry.length).visits.length
    let old := cornerStackRegistry registry child
    let current := cornerStackRegistry registry (.strip address hints child)
    let value := (directory address).wordAddress.val
    have atSource : registry[address]? = some value := registered _ (sourceFits _ List.mem_cons_self)
    have previous : ∀ i ∈ child.enclosingStripAddresses, i < registry.length :=
      fun i found => sourceFits i (List.mem_cons_of_mem _ found)
    have oldSize : old.length = fresh := cornerStackRegistry_length registry child
    have added : current = old ++ [value,value] := by
      simp only [current, old, cornerStackRegistry, splitCornerStack, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil,
        List.append_nil,List.append_assoc,atSource,Option.getD_some]
    have newSize : current.length = fresh+2 := by rw [added,List.length_append,oldSize]; rfl
    intro i used
    change i < current.length at used
    change current[i]? = _
    by_cases earlier : i < fresh
    · have inOld : i < old.length := oldSize.symm ▸ earlier
      rw [added,List.getElem?_append_left inOld]
      have kept : cornerStackDirectory directory registry.length (.strip address hints child) chosen i =
          cornerStackDirectory directory registry.length child chosen.1 i := by
        change (if i = fresh then _ else if i = fresh+1 then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt earlier),ite_eq_right (by omega : i ≠ fresh+1)]
      rw [kept]
      exact ih chosen.1 previous i inOld
    · have atNew : i = fresh ∨ i = fresh+1 := by omega
      obtain ⟨first,last⟩ := cornerStackDirectory_newVisits directory registry.length address hints child chosen
      rcases atNew with rfl | rfl
      · rw [first,added,← oldSize,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
        rfl
      · rw [last,added,← oldSize,List.getElem?_append_right (Nat.le_succ _),
          show old.length.succ-old.length = 1 by omega,
          List.getElem?_cons_succ,List.getElem?_cons_zero]
        rfl
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih chosen sourceFits

end ProjectedHostCornerContext

end SymPlGH.Record
