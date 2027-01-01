module

public import SymPlGH.Problem.Ising.IsingSpinSiteSolver

/-!
# High-temperature expansion with requested spin sites

The insertion parity selects edge subsets with the requested mod-two
incidence boundary. This algebraic identity remains valid at every
algebraic Ising weight, including singular values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

def spinValue {K : Type} [Field K] (colour : Fin 2) : K :=
  if colour = 0 then 1 else -1

private theorem spinValue_sum_pow {K : Type} [Field K]
    [CharZero K] (degree : ℕ) :
    (∑ colour : Fin 2, (spinValue colour : K) ^ degree) =
      if Even degree then 2 else 0 := by
  simp only [Fin.sum_univ_two]
  simp [spinValue, neg_one_pow_eq_ite]
  split_ifs <;> norm_num

/-- Endpoint incidence count of one edge subset. A loop contributes
twice and therefore has even incidence at its vertex. -/
def siteIncidenceDegree {V E : Type} [DecidableEq V]
    (graph : MultiGraph V E) (subset : Finset E) (vertex : V) : ℕ :=
  ∑ edge ∈ subset,
    ((if graph.src edge = vertex then 1 else 0) +
      (if graph.dst edge = vertex then 1 else 0))

/-- A selected edge subset has the requested mod-two boundary. -/
def SiteBoundary {V E : Type} [DecidableEq V]
    (graph : MultiGraph V E) (sites : V → Bool)
    (subset : Finset E) : Prop :=
  ∀ vertex, Even
    (siteIncidenceDegree graph subset vertex +
      if sites vertex then 1 else 0)

/-- Character orthogonality retains exactly the edge subsets whose
incidence boundary equals the requested sites. -/
theorem spinSiteSubset_sum
    {V E K : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    [Field K] [CharZero K]
    (graph : MultiGraph V E) (sites : V → Bool)
    (subset : Finset E) :
    (∑ assignment : V → Fin 2,
      (∏ vertex : V,
        (spinValue (assignment vertex) : K) ^
          (if sites vertex then 1 else 0)) *
        (∏ edge ∈ subset,
          (spinValue (assignment (graph.src edge)) : K) *
            spinValue (assignment (graph.dst edge)))) =
      if SiteBoundary graph sites subset then
        (2 : K) ^ Fintype.card V else 0 := by
  classical
  have hspin (assignment : V → Fin 2) :
      (∏ vertex : V,
        (spinValue (assignment vertex) : K) ^
          (if sites vertex then 1 else 0)) *
        (∏ edge ∈ subset,
          (spinValue (assignment (graph.src edge)) : K) *
            spinValue (assignment (graph.dst edge))) =
      ∏ vertex : V,
        (spinValue (assignment vertex) : K) ^
          (siteIncidenceDegree graph subset vertex +
            if sites vertex then 1 else 0) := by
    rw [prod_spin_endpoints_any graph.src graph.dst subset
      (fun vertex => (spinValue (assignment vertex) : K))]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro vertex _
    simp only [siteIncidenceDegree, pow_add]
    ring
  simp_rw [hspin]
  let term : V → Fin 2 → K := fun vertex colour =>
    spinValue colour ^
      (siteIncidenceDegree graph subset vertex +
        if sites vertex then 1 else 0)
  change (∑ assignment : V → Fin 2,
    ∏ vertex : V, term vertex (assignment vertex)) = _
  rw [← Fintype.prod_sum]
  change (∏ vertex : V,
    ∑ colour : Fin 2,
      (spinValue colour : K) ^
        (siteIncidenceDegree graph subset vertex +
          if sites vertex then 1 else 0)) = _
  simp_rw [spinValue_sum_pow]
  by_cases hboundary : SiteBoundary graph sites subset
  · rw [ite_eq_left hboundary]
    dsimp only [SiteBoundary] at hboundary
    simp [hboundary]
  · rw [ite_eq_right hboundary]
    have hvertex : ∃ vertex, ¬Even
        (siteIncidenceDegree graph subset vertex +
          if sites vertex then 1 else 0) := by
      simpa only [SiteBoundary, not_forall] using hboundary
    obtain ⟨vertex, hodd⟩ := hvertex
    exact Finset.prod_eq_zero (Finset.mem_univ vertex) (ite_eq_right hodd)

/-- The two-state edge interaction splits into a constant part and
one endpoint-spin character without a nonzero-weight hypothesis. -/
theorem spinSite_edge_factor
    {K : Type} [Field K] [CharZero K]
    (weight : K) (left right : Fin 2) :
    (if left = right then (1 : K) else weight) =
      ((1 - weight) / 2) *
        (spinValue left * spinValue right) +
          (1 + weight) / 2 := by
  fin_cases left <;> fin_cases right <;>
    simp [spinValue] <;> ring

/-- The Ising sum with prescribed spin insertions at vertices. -/
def siteInsertedIsingSum
    {V E K : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    [Field K] (graph : MultiGraph V E)
    (weight : E → K) (sites : V → Bool) : K :=
  ∑ assignment : V → Fin 2,
    (∏ vertex : V,
      (spinValue (assignment vertex) : K) ^
        (if sites vertex then 1 else 0)) *
      (∏ edge : E,
        if assignment (graph.src edge) = assignment (graph.dst edge)
        then 1 else weight edge)

/-- Every site-inserted Ising sum is a weighted sum over edge subsets
with exactly the requested incidence boundary. -/
theorem siteInsertedIsingSum_expansion
    {V E K : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    [Field K] [CharZero K]
    (graph : MultiGraph V E) (weight : E → K)
    (sites : V → Bool) :
    siteInsertedIsingSum graph weight sites =
      (2 : K) ^ Fintype.card V *
        ∑ subset : Finset E,
          if SiteBoundary graph sites subset then
            (∏ edge ∈ subset, (1 - weight edge) / 2) *
              (∏ edge ∈ Finset.univ \ subset,
                (1 + weight edge) / 2)
          else 0 := by
  let mean : E → K := fun edge => (1 + weight edge) / 2
  let diff : E → K := fun edge => (1 - weight edge) / 2
  let sign (assignment : V → Fin 2) : K :=
    ∏ vertex : V,
      (spinValue (assignment vertex) : K) ^
        (if sites vertex then 1 else 0)
  have hfactor (assignment : V → Fin 2) (edge : E) :
      (if assignment (graph.src edge) = assignment (graph.dst edge)
        then (1 : K) else weight edge) =
      diff edge *
        (spinValue (assignment (graph.src edge)) *
          spinValue (assignment (graph.dst edge))) +
        mean edge :=
    spinSite_edge_factor (weight edge) _ _
  unfold siteInsertedIsingSum
  simp_rw [hfactor]
  calc
    (∑ assignment : V → Fin 2,
      sign assignment *
        (∏ edge : E,
          (diff edge *
            ((spinValue (assignment (graph.src edge)) : K) *
              spinValue (assignment (graph.dst edge))) + mean edge))) =
      ∑ assignment : V → Fin 2,
        ∑ subset ∈ (Finset.univ : Finset E).powerset,
          sign assignment *
            ((∏ edge ∈ subset,
                diff edge *
                  (spinValue (assignment (graph.src edge)) *
                    spinValue (assignment (graph.dst edge)))) *
              ∏ edge ∈ Finset.univ \ subset, mean edge) := by
        apply Finset.sum_congr rfl
        intro assignment _
        rw [Finset.prod_add, Finset.mul_sum]
    _ = ∑ subset : Finset E,
          ((∏ edge ∈ subset, diff edge) *
            (∏ edge ∈ Finset.univ \ subset, mean edge)) *
          (∑ assignment : V → Fin 2,
            sign assignment *
              (∏ edge ∈ subset,
                (spinValue (assignment (graph.src edge)) : K) *
                  spinValue (assignment (graph.dst edge)))) := by
        rw [Finset.sum_comm]
        simp only [Finset.powerset_univ]
        apply Finset.sum_congr rfl
        intro subset _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro assignment _
        rw [Finset.prod_mul_distrib]
        ring
    _ = _ := by
      dsimp only [sign]
      simp_rw [spinSiteSubset_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro subset _
      by_cases hboundary : SiteBoundary graph sites subset <;>
        simp [hboundary, mean, diff] <;> ring

/-- If no edge subset has the requested boundary, the inserted Ising
sum vanishes for every edge-weight table. -/
theorem siteInsertedIsingSum_zero_of_no_boundary
    {V E K : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    [Field K] [CharZero K]
    (graph : MultiGraph V E) (weight : E → K)
    (sites : V → Bool)
    (hmissing : ¬∃ subset : Finset E,
      SiteBoundary graph sites subset) :
    siteInsertedIsingSum graph weight sites = 0 := by
  rw [siteInsertedIsingSum_expansion]
  have hzero :
      (∑ subset : Finset E,
        if SiteBoundary graph sites subset then
          (∏ edge ∈ subset, (1 - weight edge) / 2) *
            (∏ edge ∈ Finset.univ \ subset,
              (1 + weight edge) / 2)
        else (0 : K)) = 0 := by
    apply Finset.sum_eq_zero
    intro subset _
    have hnot : ¬SiteBoundary graph sites subset := by
      intro hboundary
      exact hmissing ⟨subset, hboundary⟩
    simp [hnot]
  rw [hzero, mul_zero]

/-- Public graph value with spin insertions requested at an arbitrary
Boolean set of vertices. -/
def requestedSpinIsingValue
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool) : field.K :=
  siteInsertedIsingSum
    (input.val.toGraph (Classical.choose input.property))
    (fun _ => weight) sites

end SymPlGH.GHStatement
