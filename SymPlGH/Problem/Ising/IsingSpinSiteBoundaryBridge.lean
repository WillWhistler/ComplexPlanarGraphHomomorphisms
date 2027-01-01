module

public import SymPlGH.Problem.Ising.IsingSpinSiteExpansion
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge

/-!
# Numeric incidence equations and Ising site boundaries

This bridge compares the Boolean Gaussian solver's ordered endpoint
rows with the character boundary in the spin-site expansion.
-/

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching


/-- A site-parity bit is the parity of a natural incidence count. -/
private theorem even_add_bit_iff_cast
    (degree : ℕ) (bit : Bool) :
    Even (degree + if bit then 1 else 0) ↔
      (degree : ZMod 2) = boolParityValue bit := by
  cases bit with
  | false =>
      simpa using (ZMod.natCast_eq_zero_iff_even (n := degree)).symm
  | true =>
      change Even (degree + 1) ↔ (degree : ZMod 2) = 1
      rw [Nat.even_add_one, Nat.not_even_iff_odd]
      exact (ZMod.natCast_eq_one_iff_odd (n := degree)).symm

/-- The numeric XOR coefficient at an edge is the two-end incidence
coefficient over the field with two elements. -/
private theorem numericIncidenceBit_cast
    (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices)
    (edge : Fin input.val.edges.length) :
    boolParityValue
      (numericIncidenceBit vertex.val (input.val.edges.get edge)) =
      ((if (input.val.toGraph (Classical.choose input.property)).src edge = vertex
        then 1 else 0) +
       (if (input.val.toGraph (Classical.choose input.property)).dst edge = vertex
        then 1 else 0) : ZMod 2) := by
  have hs :
      (input.val.toGraph (Classical.choose input.property)).src edge = vertex ↔
      (input.val.edges.get edge).1 = vertex.val := by
    simp [GraphCode.toGraph, Fin.ext_iff]
  have ht :
      (input.val.toGraph (Classical.choose input.property)).dst edge = vertex ↔
      (input.val.edges.get edge).2 = vertex.val := by
    simp [GraphCode.toGraph, Fin.ext_iff]
  by_cases hsrc : (input.val.edges.get edge).1 = vertex.val <;>
    by_cases hdst : (input.val.edges.get edge).2 = vertex.val <;>
      simp_all [numericIncidenceBit, boolParityValue,
        GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem]
  all_goals decide

/-- Incidence degree cast to characteristic two is the selected-edge
incidence row. -/
private theorem siteIncidenceDegree_cast
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (graph : MultiGraph V E) (subset : Finset E) (vertex : V) :
    (siteIncidenceDegree graph subset vertex : ZMod 2) =
      ∑ edge : E,
        ((if graph.src edge = vertex then (1 : ZMod 2) else 0) +
          (if graph.dst edge = vertex then 1 else 0)) *
            (if edge ∈ subset then 1 else 0) := by
  classical
  simp only [siteIncidenceDegree, Nat.cast_sum, Nat.cast_add,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp [mul_ite]

private theorem boolParityValue_eq_iff (first second : Bool) :
    first = second ↔
      boolParityValue first = boolParityValue second := by
  cases first <;> cases second <;> decide

/-- Numeric incidence dot products calculate the same mod-two
incidence degree as the edge-subset boundary. -/
private theorem numericIncidenceDot_cast
    (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices)
    (mask : Fin input.val.edges.length → Bool) :
    boolParityValue
      (boolDot
        (input.val.edges.map (numericIncidenceBit vertex.val))
        (List.ofFn mask)) =
      (siteIncidenceDegree
        (input.val.toGraph (Classical.choose input.property))
        (Finset.univ.filter fun edge => mask edge)
        vertex : ZMod 2) := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  let subset : Finset (Fin input.val.edges.length) :=
    Finset.univ.filter fun edge => mask edge
  have hcoeff :
      input.val.edges.map (numericIncidenceBit vertex.val) =
      List.ofFn (fun edge : Fin input.val.edges.length =>
        numericIncidenceBit vertex.val (input.val.edges.get edge)) := by
    calc
      input.val.edges.map (numericIncidenceBit vertex.val) =
          (List.ofFn input.val.edges.get).map
            (numericIncidenceBit vertex.val) := by rw [List.ofFn_get]
      _ = _ := by simp only [List.map_ofFn, Function.comp_def]
  have hmask (edge : Fin input.val.edges.length) :
      boolParityValue (mask edge) =
        (if edge ∈ subset then 1 else 0 : ZMod 2) := by
    simp only [subset, Finset.mem_filter, Finset.mem_univ, true_and]
    cases mask edge <;> decide
  rw [hcoeff, boolParityValue_boolDot_ofFn]
  change (∑ edge : Fin input.val.edges.length,
    boolParityValue
        (numericIncidenceBit vertex.val (input.val.edges.get edge)) *
      boolParityValue (mask edge)) =
    (siteIncidenceDegree graph subset vertex : ZMod 2)
  rw [siteIncidenceDegree_cast]
  apply Finset.sum_congr rfl
  intro edge _
  rw [numericIncidenceBit_cast, hmask edge]

/-- The solver's ordered Boolean incidence equations are exactly the
requested Ising spin-site boundary condition. -/
theorem numericIncidenceSolution_iff_siteBoundary
    (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool)
    (mask : Fin input.val.edges.length → Bool) :
    NumericIncidenceSolution
        (List.ofFn sites) input.val.edges (List.ofFn mask) ↔
      SiteBoundary
        (input.val.toGraph (Classical.choose input.property))
        sites (Finset.univ.filter fun edge => mask edge) := by
  classical
  have hsitesLength : (List.ofFn sites).length = input.val.vertices := by
    simp
  constructor
  · intro h vertex
    have hrow0 := h.2 (Fin.cast hsitesLength.symm vertex)
    have hrow :
        boolDot
            (input.val.edges.map (numericIncidenceBit vertex.val))
            (List.ofFn mask) = sites vertex := by
      simpa [Fin.cast, List.getElem_ofFn] using hrow0
    have hrow' := congrArg boolParityValue hrow
    rw [numericIncidenceDot_cast] at hrow'
    exact (even_add_bit_iff_cast _ _).2 hrow'
  · intro h
    refine ⟨by simp, ?_⟩
    intro vertex
    let v : Fin input.val.vertices := Fin.cast hsitesLength vertex
    have hrow :
        boolDot
            (input.val.edges.map (numericIncidenceBit v.val))
            (List.ofFn mask) = sites v := by
      apply (boolParityValue_eq_iff _ _).2
      rw [numericIncidenceDot_cast]
      exact (even_add_bit_iff_cast _ _).1 (h v)
    simpa [v, Fin.cast, List.getElem_ofFn] using hrow

/-- An inconsistent numeric incidence system has no edge subset with
the requested spin-site boundary. -/
theorem graphSpinSitesSolver_none_no_boundary
    (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool)
    (hresult : graphSpinSitesSolver
      (input.val.toPlanarHomCode, List.ofFn sites) = none) :
    ¬∃ subset : Finset (Fin input.val.edges.length),
      SiteBoundary
        (input.val.toGraph (Classical.choose input.property))
        sites subset := by
  classical
  intro ⟨subset, hboundary⟩
  let mask : Fin input.val.edges.length → Bool :=
    fun edge => decide (edge ∈ subset)
  have hsubset :
      (Finset.univ.filter fun edge => mask edge) = subset := by
    ext edge
    simp [mask]
  have hsolution :
      NumericIncidenceSolution
        (List.ofFn sites) input.val.edges (List.ofFn mask) :=
    (numericIncidenceSolution_iff_siteBoundary input sites mask).2
      (hsubset ▸ hboundary)
  exact (graphSpinSitesSolver_none input.val.toPlanarHomCode
    (List.ofFn sites) hresult) ⟨List.ofFn mask,
      by simpa [GraphCode.toPlanarHomCode] using hsolution⟩

private theorem isingSpin_pow_eq_of_boundary
    (field : ExactFieldPresentation) (colour : Fin 2)
    (degree : ℕ) (bit : Bool)
    (hboundary : Even (degree + if bit then 1 else 0)) :
    isingSpin field colour ^ degree =
      isingSpin field colour ^ (if bit then 1 else 0) := by
  cases bit with
  | false =>
      have heven : Even degree := by simpa using hboundary
      fin_cases colour <;>
        simp [isingSpin, Even.neg_one_pow heven]
  | true =>
      have hodd : ¬Even degree := by
        have h : Even (degree + 1) := by simpa using hboundary
        exact (Nat.even_add_one).1 h
      fin_cases colour <;>
        simp [isingSpin, neg_one_pow_eq_ite, hodd]

/-- A solved incidence mask turns the requested spin sites into
signed Ising edge weights, with no scalar correction. -/
theorem requestedSpinIsingValue_eq_spinInserted_of_boundary
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool)
    (mask : Fin input.val.edges.length → Bool)
    (hboundary : SiteBoundary
      (input.val.toGraph (Classical.choose input.property))
      sites (Finset.univ.filter fun edge => mask edge)) :
    requestedSpinIsingValue field weight input sites =
      spinInsertedIsingValue field weight input mask := by
  classical
  unfold requestedSpinIsingValue siteInsertedIsingSum
    spinInsertedIsingValue
  apply Finset.sum_congr rfl
  intro assignment _
  congr 1
  apply Finset.prod_congr rfl
  intro vertex _
  have hdegree :
      isingSelectedDegree input mask vertex =
        siteIncidenceDegree
          (input.val.toGraph (Classical.choose input.property))
          (Finset.univ.filter fun edge => mask edge)
          vertex := by
    rfl
  rw [hdegree]
  change isingSpin field (assignment vertex) ^
      (if sites vertex then 1 else 0) =
    isingSpin field (assignment vertex) ^
      siteIncidenceDegree
        (input.val.toGraph (Classical.choose input.property))
        (Finset.univ.filter fun edge => mask edge)
        vertex
  exact (isingSpin_pow_eq_of_boundary field (assignment vertex)
    _ (sites vertex) (hboundary vertex)).symm

/-- Gaussian inconsistency gives the exact zero answer for any
algebraic Ising weight, including singular weights. -/
theorem requestedSpinIsingValue_zero_of_solver_none
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool)
    (hresult : graphSpinSitesSolver
      (input.val.toPlanarHomCode, List.ofFn sites) = none) :
    requestedSpinIsingValue field weight input sites = 0 := by
  letI : CharZero field.K := Algebra.charZero_of_charZero ℚ field.K
  exact siteInsertedIsingSum_zero_of_no_boundary
    (input.val.toGraph (Classical.choose input.property))
    (fun _ => weight) sites
    (graphSpinSitesSolver_none_no_boundary input sites hresult)

end SymPlGH.GHStatement
