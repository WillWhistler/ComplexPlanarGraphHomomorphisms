module

public import SymPlGH.Algorithm.Pfaffian.MatchingSignedFiber

/-!
# Reorienting labelled graph edges

Reversing an edge preserves its weight, incidence relation and perfect
matching predicate. It negates that edge's direction sign when the edge
fits an ordered matching pair. A collection of reversals therefore
multiplies each matching sign by the product of `-1` over the reversed
edges *in that matching*.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical
open scoped symmDiff

noncomputable section

/-- Reverse an oriented graph edge without changing its identity or
weight. -/
def Edge.reverse {K : Type} {n : ℕ} (edge : Edge K n) : Edge K n where
  source := edge.target
  target := edge.source
  distinct := edge.distinct.symm
  weight := edge.weight

/-- Reversing an edge twice gives the edge back. -/
@[simp] theorem Edge.reverse_reverse {K : Type} {n : ℕ}
    (edge : Edge K n) : edge.reverse.reverse = edge := by
  cases edge
  rfl

/-- A reversed edge fits a pair of vertices exactly when the edge does. -/
theorem Edge.fits_reverse_iff {K : Type} {n : ℕ}
    (edge : Edge K n) (first second : Fin n) :
    edge.reverse.Fits first second ↔ edge.Fits first second := by
  simp only [Edge.Fits, Edge.reverse]
  tauto

/-- A reversed edge is incident to a vertex exactly when the edge is. -/
theorem Edge.incident_reverse_iff {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n) :
    edge.reverse.Incident vertex ↔ edge.Incident vertex := by
  simp only [Edge.Incident, Edge.reverse]
  tauto

/-- Reversing an edge negates its direction sign at a fitting pair. -/
theorem directionSign_reverse_of_fits {K : Type} {n : ℕ}
    (edge : Edge K n) (first second : Fin n)
    (hfits : edge.Fits first second) :
    directionSign edge.reverse first second =
      -directionSign edge first second := by
  rcases hfits with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [directionSign, Edge.reverse, edge.distinct]
  · simp [directionSign, Edge.reverse, edge.distinct]

/-- Reverse exactly the labelled edges marked by `flip`. -/
def reorientEdges {K : Type} {n e : ℕ}
    (edges : Fin e → Edge K n) (flip : Fin e → Bool) :
    Fin e → Edge K n :=
  fun row => if flip row then (edges row).reverse else edges row

/-- A reoriented edge fits a pair exactly when the original edge does. -/
theorem reorientEdges_fits_iff {K : Type} {n e : ℕ}
    (edges : Fin e → Edge K n) (flip : Fin e → Bool)
    (row : Fin e) (first second : Fin n) :
    (reorientEdges edges flip row).Fits first second ↔
      (edges row).Fits first second := by
  by_cases hflip : flip row = true
  · simp [reorientEdges, hflip, Edge.fits_reverse_iff]
  · have hfalse : flip row = false := by cases h : flip row <;> simp_all
    simp [reorientEdges, hfalse]

/-- A reoriented edge is incident to a vertex exactly when the original edge is. -/
theorem reorientEdges_incident_iff {K : Type} {n e : ℕ}
    (edges : Fin e → Edge K n) (flip : Fin e → Bool)
    (row : Fin e) (vertex : Fin n) :
    (reorientEdges edges flip row).Incident vertex ↔
      (edges row).Incident vertex := by
  by_cases hflip : flip row = true
  · simp [reorientEdges, hflip, Edge.incident_reverse_iff]
  · have hfalse : flip row = false := by cases h : flip row <;> simp_all
    simp [reorientEdges, hfalse]

/-- Reorienting an edge keeps its weight. -/
theorem reorientEdges_weight {K : Type} {n e : ℕ}
    (edges : Fin e → Edge K n) (flip : Fin e → Bool)
    (row : Fin e) :
    (reorientEdges edges flip row).weight = (edges row).weight := by
  by_cases hflip : flip row = true
  · simp [reorientEdges, hflip, Edge.reverse]
  · have hfalse : flip row = false := by cases h : flip row <;> simp_all
    simp [reorientEdges, hfalse]

/-- Reorienting the edges does not change the matching choices. -/
theorem isMatchingChoice_reorient_iff {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e) :
    IsMatchingChoice (reorientEdges edges flip) σ choice ↔
      IsMatchingChoice edges σ choice := by
  simp only [IsMatchingChoice, reorientEdges_fits_iff]

/-- Reorienting edges does not change which edge sets are perfect matchings. -/
theorem isPerfectSelection_reorient_iff {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (selected : Finset (Fin e)) :
    IsPerfectSelection (reorientEdges edges flip) selected ↔
      IsPerfectSelection edges selected := by
  simp only [IsPerfectSelection, reorientEdges_incident_iff]

/-- Reorienting edges keeps the ordered representations of a selected
perfect edge set, with the same permutation and labelled-edge choices. -/
def orderedRepresentationReorientEquiv {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool)
    (selected : Finset (Fin e)) :
    OrderedRepresentation edges selected ≃
      OrderedRepresentation (reorientEdges edges flip) selected where
  toFun representation :=
    ⟨representation.val,
      (isMatchingChoice_reorient_iff edges flip _ _).mpr
        representation.property.1,
      representation.property.2⟩
  invFun representation :=
    ⟨representation.val,
      (isMatchingChoice_reorient_iff edges flip _ _).mp
        representation.property.1,
      representation.property.2⟩
  left_inv representation := by
    apply Subtype.ext
    rfl
  right_inv representation := by
    apply Subtype.ext
    rfl

/-- Reorientation preserves the collection of perfect labelled edge
sets. -/
def perfectSelectionReorientEquiv {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool) :
    {selected : Finset (Fin e) // IsPerfectSelection edges selected} ≃
      {selected : Finset (Fin e) //
        IsPerfectSelection (reorientEdges edges flip) selected} where
  toFun selected :=
    ⟨selected.val,
      (isPerfectSelection_reorient_iff edges flip selected.val).mpr
        selected.property⟩
  invFun selected :=
    ⟨selected.val,
      (isPerfectSelection_reorient_iff edges flip selected.val).mp
        selected.property⟩
  left_inv selected := by
    apply Subtype.ext
    rfl
  right_inv selected := by
    apply Subtype.ext
    rfl

/-- Reorienting an edge flips its direction sign exactly when the edge is flipped. -/
theorem directionSign_reorient_of_fits {K : Type} {n e : ℕ}
    (edges : Fin e → Edge K n) (flip : Fin e → Bool)
    (row : Fin e) (first second : Fin n)
    (hfits : (edges row).Fits first second) :
    directionSign (reorientEdges edges flip row) first second =
      (if flip row then -1 else 1 : ℤ) *
        directionSign (edges row) first second := by
  by_cases hflip : flip row = true
  · simp [reorientEdges, hflip,
      directionSign_reverse_of_fits (edges row) first second hfits]
  · have hfalse : flip row = false := by cases h : flip row <;> simp_all
    simp [reorientEdges, hfalse]

/-- Orientation parity of a labelled edge set. -/
def orientationCharacter {e : ℕ}
    (flip : Fin e → Bool) (selected : Finset (Fin e)) : ℤ :=
  ∏ row ∈ selected, if flip row then -1 else 1

/-- The orientation character of an edge set squares to one. -/
theorem orientationCharacter_sq_one {e : ℕ}
    (flip : Fin e → Bool) (selected : Finset (Fin e)) :
    orientationCharacter flip selected *
      orientationCharacter flip selected = 1 := by
  unfold orientationCharacter
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro row _
  cases flip row <;> simp

/-- Membership in a symmetric difference is parity of membership in
the two sets. This makes orientation characters multiplicative under
matching symmetric difference. -/
theorem orientationCharacter_symmDiff {e : ℕ}
    (flip : Fin e → Bool)
    (first second : Finset (Fin e)) :
    orientationCharacter flip (first ∆ second) =
      orientationCharacter flip first *
        orientationCharacter flip second := by
  classical
  have hprod (selected : Finset (Fin e)) :
      orientationCharacter flip selected =
        ∏ row : Fin e,
          if row ∈ selected then (if flip row then -1 else 1 : ℤ) else 1 := by
    unfold orientationCharacter
    conv_lhs =>
      rw [← Finset.filter_univ_mem selected]
    rw [Finset.prod_filter]
  rw [hprod, hprod first, hprod second,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro row _
  by_cases hfirst : row ∈ first
  · by_cases hsecond : row ∈ second
    · cases flip row <;>
        simp [hfirst, hsecond, Finset.mem_symmDiff]
    · cases flip row <;>
        simp [hfirst, hsecond, Finset.mem_symmDiff]
  · by_cases hsecond : row ∈ second
    · cases flip row <;>
        simp [hfirst, hsecond, Finset.mem_symmDiff]
    · cases flip row <;>
        simp [hfirst, hsecond, Finset.mem_symmDiff]

/-- The orientation character of the selected edges is the product of the signs of their flips. -/
theorem orientationCharacter_selectedEdges {m e : ℕ}
    {K : Type} (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m)))
    (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice)
    (flip : Fin e → Bool) :
    orientationCharacter flip (selectedEdges choice) =
      ∏ i : Fin m, (if flip (choice i) then -1 else 1 : ℤ) := by
  unfold orientationCharacter selectedEdges
  rw [Finset.prod_image]
  exact fun i _ j _ hij =>
    matchingChoice_injective edges σ choice hmatching hij

/-- Reorientation changes an ordered matching sign by the character of
its underlying selected edge set. -/
theorem matchingSign_reorient
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (flip : Fin e → Bool)
    (σ : Equiv.Perm (Fin (2 * m)))
    (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice) :
    matchingSign (reorientEdges edges flip) σ choice =
      orientationCharacter flip (selectedEdges choice) *
        matchingSign edges σ choice := by
  classical
  unfold matchingSign
  have hdirections :
      (∏ i : Fin m,
        directionSign (reorientEdges edges flip (choice i))
          (σ (blockFirst i)) (σ (blockSecond i))) =
      ∏ i : Fin m,
        (if flip (choice i) then -1 else 1 : ℤ) *
          directionSign (edges (choice i))
            (σ (blockFirst i)) (σ (blockSecond i)) := by
    apply Finset.prod_congr rfl
    intro i _
    exact directionSign_reorient_of_fits edges flip (choice i)
      (σ (blockFirst i)) (σ (blockSecond i)) (hmatching i)
  rw [hdirections, Finset.prod_mul_distrib,
    ← orientationCharacter_selectedEdges edges σ choice hmatching flip]
  ring

/-- The normalized signed coefficient transforms by the orientation
character of its selected edge set. -/
theorem matchingCoefficient_reorient
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (flip : Fin e → Bool) (selected : Finset (Fin e)) :
    matchingCoefficient (reorientEdges edges flip) selected =
      (orientationCharacter flip selected : K) *
        matchingCoefficient edges selected := by
  classical
  let equiv := orderedRepresentationReorientEquiv edges flip selected
  have hsum := (Equiv.sum_comp equiv
    (fun representation : OrderedRepresentation
      (reorientEdges edges flip) selected =>
        ((matchingSign (reorientEdges edges flip)
          representation.val.1 representation.val.2 : ℤ) : K))).symm
  unfold matchingCoefficient
  rw [hsum]
  have hterm (representation : OrderedRepresentation edges selected) :
      ((matchingSign (reorientEdges edges flip)
        (equiv representation).val.1 (equiv representation).val.2 : ℤ) : K) =
      (orientationCharacter flip selected : K) *
        ((matchingSign edges representation.val.1
          representation.val.2 : ℤ) : K) := by
    change ((matchingSign (reorientEdges edges flip)
      representation.val.1 representation.val.2 : ℤ) : K) = _
    rw [matchingSign_reorient edges flip representation.val.1
      representation.val.2 representation.property.1,
      representation.property.2]
    simp only [Int.cast_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

/-- The unsigned matching partition is independent of edge directions. -/
theorem normalizedMatchingPartition_reorient
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) (flip : Fin e → Bool) :
    normalizedMatchingPartition (reorientEdges edges flip) =
      normalizedMatchingPartition edges := by
  classical
  rw [normalizedMatchingPartition_eq_perfectSelections,
    normalizedMatchingPartition_eq_perfectSelections]
  let equiv := perfectSelectionReorientEquiv edges flip
  have hsum := (Equiv.sum_comp equiv
    (fun selected : {selected : Finset (Fin e) //
      IsPerfectSelection (reorientEdges edges flip) selected} =>
      ∏ row ∈ selected.val, (reorientEdges edges flip row).weight)).symm
  change (∑ selected : {selected : Finset (Fin e) //
      IsPerfectSelection (reorientEdges edges flip) selected},
        ∏ row ∈ selected.val, (reorientEdges edges flip row).weight) = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro selected _
  apply Finset.prod_congr rfl
  intro row _
  exact reorientEdges_weight edges flip row

end
end SymPlGH.Algorithm.Pfaffian
