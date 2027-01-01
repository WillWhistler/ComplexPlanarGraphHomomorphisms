module

public import SymPlGH.Problem.Matching.MatchingInducedEdgeFamily
public import SymPlGH.Algorithm.Pfaffian.MatchingNormalization
public import SymPlGH.Algorithm.Pfaffian.MatchingSignedFiber

/-!
# Perfect matchings under retained-vertex reindexing

Original perfect selected edge sets on an even retained vertex set are
equivalent to perfect selected sets of its induced labelled graph. Their
weight products agree. This identifies the boundary matching value with
the normalized matching expansion and gives the principal-Pfaffian
formula when the induced matching signs are constant.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical
noncomputable section

/-- Original edge labels corresponding to a selected induced edge set. -/
def liftInducedSelection
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (selected : Finset (Fin (activeEdgeSet edges active).card)) :
    Finset (Fin e) :=
  selected.image (activeEdgePlacement edges active)

/-- Incidence of an induced edge is incidence of its original edge at the
corresponding retained vertex. -/
theorem inducedEdgeFamily_incident_iff
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (row : Fin (activeEdgeSet edges active).card)
    (vertex : Fin (2 * m)) :
    (inducedEdgeFamily edges active hactive row).Incident vertex ↔
      (edges (activeEdgePlacement edges active row)).Incident
        (activeVertexPlacement active hactive vertex) := by
  let p := activeVertexPlacement active hactive
  let reduced := inducedEdgeFamily edges active hactive row
  let original := edges (activeEdgePlacement edges active row)
  have hsource : p reduced.source = original.source :=
    inducedEdgeFamily_source edges active hactive row
  have htarget : p reduced.target = original.target :=
    inducedEdgeFamily_target edges active hactive row
  have hsourceEq : vertex = reduced.source ↔
      p vertex = original.source := by
    rw [← hsource]
    exact (p.injective.eq_iff).symm
  have htargetEq : vertex = reduced.target ↔
      p vertex = original.target := by
    rw [← htarget]
    exact (p.injective.eq_iff).symm
  change (vertex = reduced.source ∨ vertex = reduced.target) ↔
    (p vertex = original.source ∨ p vertex = original.target)
  exact or_congr hsourceEq htargetEq

/-- Every lifted selected row has both endpoints in the active vertex set. -/
theorem liftInducedSelection_ends_active
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (selected : Finset (Fin (activeEdgeSet edges active).card))
    (row : Fin e) (hrow : row ∈ liftInducedSelection edges active selected) :
    (edges row).source ∈ active ∧ (edges row).target ∈ active := by
  obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp hrow
  exact (mem_activeEdgeSet edges active _).mp
    ((activeEdgeSet edges active).orderEmbOfFin_mem rfl index)

/-- A perfect selection of induced labelled edges lifts to a perfect
selection on the original active vertices. -/
theorem isPerfectSelectionOn_lift_of_induced
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (selected : Finset (Fin (activeEdgeSet edges active).card))
    (hperfect : IsPerfectSelection
      (inducedEdgeFamily edges active hactive) selected) :
    IsPerfectSelectionOn edges active
      (liftInducedSelection edges active selected) := by
  refine ⟨liftInducedSelection_ends_active edges active selected, ?_⟩
  intro originalVertex hvertex
  let iso := active.orderIsoOfFin hactive
  let vertex : Fin (2 * m) := iso.symm ⟨originalVertex, hvertex⟩
  have hvertexEq : activeVertexPlacement active hactive vertex =
      originalVertex := by
    change (iso (iso.symm ⟨originalVertex, hvertex⟩)).val = originalVertex
    simp
  obtain ⟨⟨row, hrow⟩, hinc, huniq⟩ := hperfect vertex
  let liftedRow : {row : Fin e // row ∈
      liftInducedSelection edges active selected} :=
    ⟨activeEdgePlacement edges active row,
      Finset.mem_image.mpr ⟨row, hrow, rfl⟩⟩
  refine ⟨liftedRow, ?_, ?_⟩
  · change (edges (activeEdgePlacement edges active row)).Incident
      originalVertex
    rw [← hvertexEq]
    exact (inducedEdgeFamily_incident_iff
      edges active hactive row vertex).mp hinc
  · intro other hother
    obtain ⟨otherIndex, hotherIndex, hotherEq⟩ :=
      Finset.mem_image.mp other.property
    have hotherInc :
        (inducedEdgeFamily edges active hactive otherIndex).Incident
          vertex := by
      apply (inducedEdgeFamily_incident_iff
        edges active hactive otherIndex vertex).mpr
      rw [hvertexEq, hotherEq]
      exact hother
    have hindexEq : otherIndex = row :=
      congrArg Subtype.val (huniq ⟨otherIndex, hotherIndex⟩ hotherInc)
    apply Subtype.ext
    exact hotherEq.symm.trans (congrArg
      (activeEdgePlacement edges active) hindexEq)

/-- Pull an original edge selection back along the sorted enumeration of
surviving edge rows. -/
def pullInducedSelection
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (selected : Finset (Fin e)) :
    Finset (Fin (activeEdgeSet edges active).card) :=
  Finset.univ.filter fun index =>
    activeEdgePlacement edges active index ∈ selected

/-- Every surviving original edge row occurs in the sorted induced list. -/
theorem activeEdgePlacement_surjective_on
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (row : Fin e) (hrow : row ∈ activeEdgeSet edges active) :
    ∃ index : Fin (activeEdgeSet edges active).card,
      activeEdgePlacement edges active index = row := by
  let iso := (activeEdgeSet edges active).orderIsoOfFin rfl
  refine ⟨iso.symm ⟨row, hrow⟩, ?_⟩
  change (iso (iso.symm ⟨row, hrow⟩)).val = row
  simp

/-- Lifting the pullback recovers every original selection whose edges
remain inside the active vertex set. -/
theorem lift_pullInducedSelection_eq
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (selected : Finset (Fin e))
    (hselected : selected ⊆ activeEdgeSet edges active) :
    liftInducedSelection edges active
      (pullInducedSelection edges active selected) = selected := by
  ext row
  constructor
  · intro hrow
    obtain ⟨index, hindex, heq⟩ := Finset.mem_image.mp hrow
    have hmem : activeEdgePlacement edges active index ∈ selected :=
      (Finset.mem_filter.mp hindex).2
    exact heq ▸ hmem
  · intro hrow
    obtain ⟨index, heq⟩ :=
      activeEdgePlacement_surjective_on edges active row (hselected hrow)
    apply Finset.mem_image.mpr
    refine ⟨index, ?_, heq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hrow⟩

/-- A perfect selection on the original active vertices pulls back to a
perfect selection of the induced graph. -/
theorem isPerfectSelection_pull_of_original
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelectionOn edges active selected) :
    IsPerfectSelection (inducedEdgeFamily edges active hactive)
      (pullInducedSelection edges active selected) := by
  let vertexIso := active.orderIsoOfFin hactive
  let edgeIso := (activeEdgeSet edges active).orderIsoOfFin rfl
  intro vertex
  have hvertexActive : activeVertexPlacement active hactive vertex ∈ active :=
    active.orderEmbOfFin_mem hactive vertex
  obtain ⟨⟨row, hrow⟩, hinc, huniq⟩ :=
    hperfect.2 (activeVertexPlacement active hactive vertex)
      hvertexActive
  have hrowActive : row ∈ activeEdgeSet edges active :=
    (mem_activeEdgeSet edges active row).mpr (hperfect.1 row hrow)
  let index : Fin (activeEdgeSet edges active).card :=
    edgeIso.symm ⟨row, hrowActive⟩
  have hindexEq : activeEdgePlacement edges active index = row := by
    change (edgeIso (edgeIso.symm ⟨row, hrowActive⟩)).val = row
    simp
  have hindexMem : index ∈ pullInducedSelection edges active selected := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hindexEq ▸ hrow⟩
  refine ⟨⟨index, hindexMem⟩, ?_, ?_⟩
  · apply (inducedEdgeFamily_incident_iff
      edges active hactive index vertex).mpr
    rw [hindexEq]
    exact hinc
  · intro other hother
    have hotherSelected :
        activeEdgePlacement edges active other.val ∈ selected :=
      (Finset.mem_filter.mp other.property).2
    have hotherInc :
        (edges (activeEdgePlacement edges active other.val)).Incident
          (activeVertexPlacement active hactive vertex) :=
      (inducedEdgeFamily_incident_iff
        edges active hactive other.val vertex).mp hother
    have hrowEq := congrArg Subtype.val
      (huniq ⟨activeEdgePlacement edges active other.val,
        hotherSelected⟩ hotherInc)
    apply Subtype.ext
    exact (activeEdgePlacement edges active).injective
      (hrowEq.trans hindexEq.symm)

/-- Pulling back a lifted induced selection returns the original set of
induced edge rows. -/
theorem pull_liftInducedSelection_eq
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N))
    (selected : Finset (Fin (activeEdgeSet edges active).card)) :
    pullInducedSelection edges active
      (liftInducedSelection edges active selected) = selected := by
  ext index
  simp [pullInducedSelection, liftInducedSelection,
    (activeEdgePlacement edges active).injective.eq_iff]

/-- Perfect selections of the induced graph are exactly the lifts of
perfect selections on the active original vertices. -/
theorem isPerfectSelectionOn_lift_iff_induced
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (selected : Finset (Fin (activeEdgeSet edges active).card)) :
    IsPerfectSelectionOn edges active
      (liftInducedSelection edges active selected) ↔
    IsPerfectSelection (inducedEdgeFamily edges active hactive)
      selected := by
  constructor
  · intro h
    have hpull := isPerfectSelection_pull_of_original
      edges active hactive _ h
    rwa [pull_liftInducedSelection_eq] at hpull
  · exact isPerfectSelectionOn_lift_of_induced
      edges active hactive selected

/-- Lifting a selected induced edge set preserves its weight product. -/
theorem liftInducedSelection_weightProduct
    {K : Type} [CommMonoid K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (selected : Finset (Fin (activeEdgeSet edges active).card)) :
    (∏ row ∈ liftInducedSelection edges active selected,
      (edges row).weight) =
    ∏ row ∈ selected,
      (inducedEdgeFamily edges active hactive row).weight := by
  unfold liftInducedSelection
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro row _
    exact (inducedEdgeFamily_weight edges active hactive row).symm
  · intro first _ second _ heq
    exact (activeEdgePlacement edges active).injective heq

/-- Bijection between perfect selected edge sets before and after the
sorted induced-graph reindexing. -/
def inducedPerfectSelectionEquiv
    {K : Type} {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m) :
    {selected : Finset (Fin (activeEdgeSet edges active).card) //
      IsPerfectSelection (inducedEdgeFamily edges active hactive) selected} ≃
    {selected : Finset (Fin e) //
      IsPerfectSelectionOn edges active selected} where
  toFun selected :=
    ⟨liftInducedSelection edges active selected.val,
      isPerfectSelectionOn_lift_of_induced edges active hactive
        selected.val selected.property⟩
  invFun selected :=
    ⟨pullInducedSelection edges active selected.val,
      isPerfectSelection_pull_of_original edges active hactive
        selected.val selected.property⟩
  left_inv selected := by
    apply Subtype.ext
    exact pull_liftInducedSelection_eq edges active selected.val
  right_inv selected := by
    apply Subtype.ext
    apply lift_pullInducedSelection_eq
    intro row hrow
    exact (mem_activeEdgeSet edges active row).mpr
      (selected.property.1 row hrow)

/-- The unsigned boundary matching sum on an even retained vertex set is
exactly the normalized perfect-matching sum of its induced edge family. -/
theorem matchingBoundaryValue_eq_normalizedInduced
    {K : Type} [Field K] [CharZero K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m) :
    matchingBoundaryValue edges active =
      normalizedMatchingPartition
        (inducedEdgeFamily edges active hactive) := by
  rw [normalizedMatchingPartition_eq_perfectSelections]
  unfold matchingBoundaryValue
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  have hsum := Fintype.sum_equiv
    (inducedPerfectSelectionEquiv edges active hactive)
    (fun selected =>
      ∏ row ∈ selected.val,
        (inducedEdgeFamily edges active hactive row).weight)
    (fun selected =>
      ∏ row ∈ selected.val, (edges row).weight)
    (fun selected =>
      (liftInducedSelection_weightProduct edges active hactive
        selected.val).symm)
  exact hsum.symm

/-- A constant supported matching coefficient on the induced labelled
graph gives the exact principal-Pfaffian expression for the unsigned
boundary value. Zero-weight matchings impose no sign equation. -/
theorem pfaffianSet_eq_sign_mul_matchingBoundaryValue
    {K : Type} [Field K] [CharZero K] {N e m : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (hactive : active.card = 2 * m)
    (sign : K)
    (hconstant : ∀ selected : Finset
        (Fin (activeEdgeSet edges active).card),
      ∀ _hperfect : IsPerfectSelection
        (inducedEdgeFamily edges active hactive) selected,
      (∏ row ∈ selected,
        (inducedEdgeFamily edges active hactive row).weight) ≠ 0 →
      matchingCoefficient
        (inducedEdgeFamily edges active hactive)
        selected = sign) :
    pfaffianSet (skewAdjacency edges) active =
      sign * matchingBoundaryValue edges active := by
  rw [pfaffianSet_skewAdjacency_eq_induced edges active hactive]
  rw [pfaffian_eq_sign_mul_normalizedMatchingPartition_of_supported_coefficients
    (inducedEdgeFamily edges active hactive) sign hconstant]
  rw [matchingBoundaryValue_eq_normalizedInduced edges active hactive]

end
end SymPlGH.GHStatement
