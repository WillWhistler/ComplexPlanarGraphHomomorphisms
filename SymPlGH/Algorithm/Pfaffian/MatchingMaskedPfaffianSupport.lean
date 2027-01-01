module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign
public import SymPlGH.Algorithm.Pfaffian.MinimalHomogeneousSupport

/-!
# Pfaffian support after deleting labelled edges

Deleting an edge means setting its weight to zero while retaining its
identity and endpoints. Thus all perfect-selection coefficients stay
fixed, and the Pfaffian is a homogeneous finite sum in the allowed edge
set. Parallel edges have separate labels throughout.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- The edge list with the weights of the edges outside the allowed set replaced by zero. -/
def maskEdgeWeights
    {K : Type} [Zero K] {n e : ℕ}
    (edges : Fin e → Edge K n) (allowed : Finset (Fin e)) :
    Fin e → Edge K n :=
  fun row =>
    { source := (edges row).source
      target := (edges row).target
      distinct := (edges row).distinct
      weight := if row ∈ allowed then (edges row).weight else 0 }

/-- Masking the edge weights does not change the perfect selections. -/
theorem isPerfectSelection_maskEdgeWeights_iff
    {K : Type} [Zero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed selected : Finset (Fin e)) :
    IsPerfectSelection (maskEdgeWeights edges allowed) selected ↔
      IsPerfectSelection edges selected := by
  rfl

/-- Masking the edge weights does not change the matching coefficient of a selection. -/
theorem matchingCoefficient_maskEdgeWeights
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed selected : Finset (Fin e)) :
    matchingCoefficient (maskEdgeWeights edges allowed) selected =
      matchingCoefficient edges selected := by
  rfl

private theorem masked_weight_product
    {K : Type} [CommMonoidWithZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed selected : Finset (Fin e)) :
    (∏ edge ∈ selected,
      (maskEdgeWeights edges allowed edge).weight) =
      if selected ⊆ allowed then
        ∏ edge ∈ selected, (edges edge).weight else 0 := by
  classical
  by_cases hsubset : selected ⊆ allowed
  · simp only [ite_eq_left hsubset]
    apply Finset.prod_congr rfl
    intro edge hedge
    simp [maskEdgeWeights, hsubset hedge]
  · simp only [ite_eq_right hsubset]
    obtain ⟨edge, hedge, hnot⟩ := Finset.not_subset.mp hsubset
    apply Finset.prod_eq_zero hedge
    simp [maskEdgeWeights, hnot]

/-- The sets of edges that form perfect matchings of the `2m` vertices. -/
def perfectSelectionSupports
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    Finset (Finset (Fin e)) :=
  Finset.univ.filter (IsPerfectSelection edges)

/-- The coefficient of a selected edge set in the Pfaffian expansion of the edge-weighted skew
    matrix. -/
def perfectSelectionCoefficient
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) : K :=
  matchingCoefficient edges selected *
    ∏ edge ∈ selected, (edges edge).weight

/-- Every perfect selection has exactly `m` edges. -/
theorem perfectSelectionSupports_degree
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hselected : selected ∈ perfectSelectionSupports edges) :
    selected.card = m := by
  exact perfectSelection_card edges selected (by
    simpa [perfectSelectionSupports] using hselected)

/-- The Pfaffian of the masked skew adjacency matrix is the homogeneous support sum of the perfect
    selections over the allowed edges. -/
theorem pfaffian_maskEdgeWeights_eq_homogeneousSupportSum
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed : Finset (Fin e)) :
    pfaffian (skewAdjacency (maskEdgeWeights edges allowed)) =
      homogeneousSupportSum (perfectSelectionSupports edges)
        (perfectSelectionCoefficient edges) allowed := by
  classical
  rw [pfaffian_eq_signed_perfectSelections]
  unfold homogeneousSupportSum perfectSelectionSupports
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro selected _
  simp only [isPerfectSelection_maskEdgeWeights_iff] at selected
  rw [matchingCoefficient_maskEdgeWeights,
    masked_weight_product]
  split_ifs <;> simp [perfectSelectionCoefficient]

/-- A minimal set of allowed edges with nonzero masked Pfaffian has exactly `m` edges. -/
theorem minimal_nonzero_maskedPfaffian_card
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed : Finset (Fin e))
    (hnonzero :
      pfaffian (skewAdjacency (maskEdgeWeights edges allowed)) ≠ 0)
    (hminimal : ∀ edge ∈ allowed,
      pfaffian (skewAdjacency
        (maskEdgeWeights edges (allowed.erase edge))) = 0) :
    allowed.card = m := by
  apply minimal_nonzero_homogeneous_support_card
    (perfectSelectionSupports edges)
    (perfectSelectionCoefficient edges)
    allowed m
    (perfectSelectionSupports_degree edges)
  · simpa only [← pfaffian_maskEdgeWeights_eq_homogeneousSupportSum]
      using hnonzero
  · intro edge hedge
    simpa only [← pfaffian_maskEdgeWeights_eq_homogeneousSupportSum]
      using hminimal edge hedge

/-- Minimal nonzero support is itself a supported perfect matching.
This supplies the reference matching required by the planar sign theorem. -/
theorem minimal_nonzero_maskedPfaffian_perfect
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (allowed : Finset (Fin e))
    (hnonzero :
      pfaffian (skewAdjacency (maskEdgeWeights edges allowed)) ≠ 0)
    (hminimal : ∀ edge ∈ allowed,
      pfaffian (skewAdjacency
        (maskEdgeWeights edges (allowed.erase edge))) = 0) :
    IsPerfectSelection edges allowed ∧
      (∏ edge ∈ allowed, (edges edge).weight) ≠ 0 := by
  classical
  have hcard := minimal_nonzero_maskedPfaffian_card
    edges allowed hnonzero hminimal
  have hsupportNonzero :
      homogeneousSupportSum (perfectSelectionSupports edges)
        (perfectSelectionCoefficient edges) allowed ≠ 0 := by
    rwa [← pfaffian_maskEdgeWeights_eq_homogeneousSupportSum]
  have hexists : ∃ selected ∈ perfectSelectionSupports edges,
      selected ⊆ allowed ∧
        perfectSelectionCoefficient edges selected ≠ 0 := by
    by_contra h
    apply hsupportNonzero
    unfold homogeneousSupportSum
    apply Finset.sum_eq_zero
    intro selected hselected
    by_cases hsubset : selected ⊆ allowed
    · have hzero : perfectSelectionCoefficient edges selected = 0 := by
        by_contra hnonzero'
        exact h ⟨selected, hselected, hsubset, hnonzero'⟩
      simp [hsubset, hzero]
    · simp [hsubset]
  obtain ⟨selected, hselected, hsubset, hcoeff⟩ := hexists
  have heq : selected = allowed :=
    Finset.eq_of_subset_of_card_le hsubset (by
      rw [perfectSelectionSupports_degree edges selected hselected,
        hcard])
  subst allowed
  have hperfect : IsPerfectSelection edges selected := by
    simpa [perfectSelectionSupports] using hselected
  constructor
  · exact hperfect
  · intro hweight
    apply hcoeff
    simp [perfectSelectionCoefficient, hweight]

end
end SymPlGH.Algorithm.Pfaffian
