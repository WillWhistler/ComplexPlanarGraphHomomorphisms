module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphWalkConnectivity

/-!
# Incidence congruences on a finite bipartite multigraph

The labelled-edge connectivity relation is the one already used by the
Pfaffian parity solver. The same additive argument works over `ZMod M`
without any division, even when `M` is composite.
-/

@[expose] public section

namespace SymPlGH.IncidenceCongruence

open SymPlGH.Algorithm.Pfaffian
open Matrix
open scoped Classical BigOperators Matrix

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- The oriented incidence matrix over an arbitrary residue ring. -/
def signedIncidence (M : ℕ) (source target : E → V) :
    Matrix V E (ZMod M) :=
  fun vertex edge =>
    (if source edge = vertex then 1 else 0) -
      (if target edge = vertex then 1 else 0)

/-- One vertex's unit charge. -/
def vertexUnit (M : ℕ) (vertex : V) : V → ZMod M :=
  Pi.single vertex 1

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem signedIncidence_col_eq_difference
    (M : ℕ) (source target : E → V) (edge : E) :
    (signedIncidence M source target).col edge =
      vertexUnit M (source edge) - vertexUnit M (target edge) := by
  ext vertex
  simp [signedIncidence, vertexUnit, Matrix.col_apply,
    Pi.single_apply, eq_comm]

omit [Fintype V] [DecidableEq E] in
private theorem edgeDifference_mem_range
    (M : ℕ) (source target : E → V) (edge : E) :
    vertexUnit M (source edge) - vertexUnit M (target edge) ∈
      LinearMap.range (signedIncidence M source target).mulVecLin := by
  rw [← signedIncidence_col_eq_difference M source target edge,
    Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨edge, rfl⟩

omit [Fintype V] [DecidableEq E] in
/-- Every labelled walk supplies a solvable difference of endpoint
charges. Reversing or concatenating a walk uses only negation/addition. -/
theorem endpointDifference_mem_range
    (M : ℕ) (source target : E → V)
    {first last : V}
    (h : Relation.EqvGen (EndpointStep source target) first last) :
    vertexUnit M first - vertexUnit M last ∈
      LinearMap.range (signedIncidence M source target).mulVecLin := by
  induction h with
  | rel first last step =>
      obtain ⟨edge, hs, ht⟩ := step
      subst first
      subst last
      exact edgeDifference_mem_range M source target edge
  | refl vertex =>
      simp
  | symm first last _ ih =>
      have hneg :=
        (LinearMap.range (signedIncidence M source target).mulVecLin).neg_mem ih
      convert hneg using 1
      abel
  | trans first middle last _ _ ih₁ ih₂ =>
      have hsum :=
        (LinearMap.range (signedIncidence M source target).mulVecLin).add_mem ih₁ ih₂
      convert hsum using 1
      abel

omit [DecidableEq E] in
/-- On a connected labelled multigraph, any charge vector with total
sum zero is the oriented incidence of some edge weights modulo `M`. -/
theorem exists_signedEdgeWeights_of_balance
    (M : ℕ) (source target : E → V) (root : V)
    (hconnected : ∀ vertex : V,
      Relation.EqvGen (EndpointStep source target) vertex root)
    (charge : V → ZMod M)
    (hbalance : ∑ vertex : V, charge vertex = 0) :
    ∃ edgeWeight : E → ZMod M,
      signedIncidence M source target *ᵥ edgeWeight = charge := by
  let D := signedIncidence M source target
  have hdelta :
      (∑ vertex : V, charge vertex • vertexUnit M vertex) = charge := by
    ext other
    simp [vertexUnit, Pi.single_apply]
  have hrepresentation :
      charge = ∑ vertex : V,
        charge vertex •
          (vertexUnit M vertex - vertexUnit M root) := by
    calc
      charge = ∑ vertex : V, charge vertex • vertexUnit M vertex := hdelta.symm
      _ = (∑ vertex : V, charge vertex • vertexUnit M vertex) -
          (∑ vertex : V, charge vertex • vertexUnit M root) := by
            rw [← Finset.sum_smul, hbalance, zero_smul, sub_zero]
      _ = _ := by simp only [smul_sub, Finset.sum_sub_distrib]
  have hmem : charge ∈ LinearMap.range D.mulVecLin := by
    rw [hrepresentation]
    apply Submodule.sum_mem
    intro vertex _
    exact (LinearMap.range D.mulVecLin).smul_mem (charge vertex)
      (endpointDifference_mem_range M source target (hconnected vertex))
  obtain ⟨edgeWeight, hweight⟩ := hmem
  exact ⟨edgeWeight, by simpa only [Matrix.mulVecLin_apply] using hweight⟩

/-- The ordinary (unsigned) incidence matrix; for a bipartite edge,
its two endpoint contributions are at distinct vertices. -/
def unsignedIncidence (M : ℕ) (source target : E → V) :
    Matrix V E (ZMod M) :=
  fun vertex edge =>
    (if source edge = vertex then 1 else 0) +
      (if target edge = vertex then 1 else 0)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- An orientation from the false shore to the true shore turns the
signed incidence row into the unsigned row, with a minus sign on the
true shore. -/
theorem signedIncidence_eq_shoreSign_unsigned
    (M : ℕ) (source target : E → V) (side : V → Bool)
    (hsource : ∀ edge, side (source edge) = false)
    (htarget : ∀ edge, side (target edge) = true)
    (vertex : V) (edge : E) :
    signedIncidence M source target vertex edge =
      if side vertex = true then
        -unsignedIncidence M source target vertex edge
      else unsignedIncidence M source target vertex edge := by
  by_cases hside : side vertex = true
  · have hne : source edge ≠ vertex := by
      intro heq
      have hs := hsource edge
      rw [heq, hside] at hs
      simp at hs
    simp [signedIncidence, unsignedIncidence, hside, hne]
  · have hfalse : side vertex = false := by
      cases h : side vertex <;> simp_all
    have hne : target edge ≠ vertex := by
      intro heq
      have ht := htarget edge
      rw [heq, hfalse] at ht
      simp at ht
    simp [signedIncidence, unsignedIncidence, hside, hne]

omit [DecidableEq E] in
/-- The mod-`M` unsigned incidence equation is solvable whenever the
shore-signed target has zero total charge. -/
theorem exists_unsignedEdgeWeights_of_signedBalance
    (M : ℕ) (source target : E → V) (side : V → Bool)
    (hsource : ∀ edge, side (source edge) = false)
    (htarget : ∀ edge, side (target edge) = true)
    (root : V)
    (hconnected : ∀ vertex : V,
      Relation.EqvGen (EndpointStep source target) vertex root)
    (charge : V → ZMod M)
    (hbalance : ∑ vertex : V,
      (if side vertex = true then -charge vertex else charge vertex) = 0) :
    ∃ edgeWeight : E → ZMod M,
      unsignedIncidence M source target *ᵥ edgeWeight = charge := by
  let signedCharge : V → ZMod M :=
    fun vertex => if side vertex = true then -charge vertex else charge vertex
  obtain ⟨edgeWeight, hsigned⟩ :=
    exists_signedEdgeWeights_of_balance M source target root hconnected
      signedCharge hbalance
  refine ⟨edgeWeight, ?_⟩
  ext vertex
  have hrow :
      (signedIncidence M source target *ᵥ edgeWeight) vertex =
        if side vertex = true then
          -(unsignedIncidence M source target *ᵥ edgeWeight) vertex
        else (unsignedIncidence M source target *ᵥ edgeWeight) vertex := by
    simp only [Matrix.mulVec, dotProduct,
      signedIncidence_eq_shoreSign_unsigned M source target side
        hsource htarget vertex]
    by_cases hside : side vertex = true
    · simp [hside, Finset.sum_neg_distrib]
    · simp [hside]
  have hvalue := congrFun hsigned vertex
  rw [hrow] at hvalue
  by_cases hside : side vertex = true
  · simp only [signedCharge, ite_eq_left hside] at hvalue
    exact neg_injective hvalue
  · simp only [signedCharge, ite_eq_right hside] at hvalue
    exact hvalue

omit [DecidableEq V] in
/-- The signed balance condition is exactly equality of the two
shore sums. The statement uses finite filters, so isolated vertices
still contribute their requested residues. -/
theorem signedBalance_of_shoreSums
    (M : ℕ) (side : V → Bool) (charge : V → ZMod M)
    (hbalance :
      (∑ v ∈ Finset.univ.filter (fun v : V => side v = false), charge v) =
        ∑ v ∈ Finset.univ.filter (fun v : V => side v = true), charge v) :
    (∑ vertex : V,
      if side vertex = true then -charge vertex else charge vertex) = 0 := by
  calc
    (∑ vertex : V,
      if side vertex = true then -charge vertex else charge vertex) =
      (∑ vertex : V,
        if side vertex = true then -charge vertex else 0) +
      (∑ vertex : V,
        if side vertex = true then 0 else charge vertex) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro vertex _
          by_cases hside : side vertex = true <;> simp [hside]
    _ = -(∑ v ∈ Finset.univ.filter
          (fun v : V => side v = true), charge v) +
        (∑ v ∈ Finset.univ.filter
          (fun v : V => side v = false), charge v) := by
          simp only [Finset.sum_filter, ← Finset.sum_neg_distrib]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro vertex _
            cases h : side vertex <;> simp
          · apply Finset.sum_congr rfl
            intro vertex _
            cases h : side vertex <;> simp
    _ = 0 := by rw [hbalance]; simp

omit [DecidableEq E] in
/-- Same-modulus sufficiency for a connected finite
bipartite multigraph with edges oriented from `false` to `true`. -/
theorem exists_unsignedEdgeWeights_of_shoreBalance
    (M : ℕ) (source target : E → V) (side : V → Bool)
    (hsource : ∀ edge, side (source edge) = false)
    (htarget : ∀ edge, side (target edge) = true)
    (root : V)
    (hconnected : ∀ vertex : V,
      Relation.EqvGen (EndpointStep source target) vertex root)
    (charge : V → ZMod M)
    (hbalance :
      (∑ v ∈ Finset.univ.filter (fun v : V => side v = false), charge v) =
        ∑ v ∈ Finset.univ.filter (fun v : V => side v = true), charge v) :
    ∃ edgeWeight : E → ZMod M,
      unsignedIncidence M source target *ᵥ edgeWeight = charge :=
  exists_unsignedEdgeWeights_of_signedBalance M source target side
    hsource htarget root hconnected charge
    (signedBalance_of_shoreSums M side charge hbalance)


/-- Keep the canonical natural representative, assigning a full
period at a zero residue whose occurrence must remain present. -/
def boundedMultiplicity {M : ℕ} (value : ZMod M) (required : Bool) : ℕ :=
  if required = true ∧ value.val = 0 then M else value.val

/-- The bounded multiplicity reduces to the given residue modulo `M`. -/
@[simp] theorem boundedMultiplicity_cast {M : ℕ} [NeZero M] (value : ZMod M)
    (required : Bool) : (boundedMultiplicity value required : ZMod M) = value := by
  unfold boundedMultiplicity
  split
  · rename_i h
    rw [ZMod.natCast_self, (ZMod.val_eq_zero value).mp h.2]
  · exact ZMod.natCast_zmod_val value

/-- The bounded multiplicity is at most `M`. -/
theorem boundedMultiplicity_le {M : ℕ} [NeZero M] (value : ZMod M)
    (required : Bool) : boundedMultiplicity value required ≤ M := by
  unfold boundedMultiplicity
  split
  · exact le_rfl
  · exact (ZMod.val_lt value).le

end
end SymPlGH.IncidenceCongruence
namespace SymPlGH.IncidenceCongruence
open SymPlGH.Algorithm.Pfaffian
open Matrix
open scoped BigOperators Matrix

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype E]

variable [Fintype V]

end SymPlGH.IncidenceCongruence
