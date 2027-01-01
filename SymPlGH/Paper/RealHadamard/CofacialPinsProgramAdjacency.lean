module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramSystems

/-!
# The mod-two adjacency rows of a graph code

The Gram matrix of the endpoint-incidence rows of the edge occurrences, with its
diagonal cleared, has the number of edges joining two distinct vertices modulo
two as its entries. Its rows pair with a Boolean vertex function to the neighbour
sum of that function (loops contribute twice, hence nothing), and its diagonal is
the degree parity.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured

variable (source : PinnedGraphCode 64)

/-- The endpoint incidence of a vertex and an edge occurrence of the code. -/
def codeIncidence (v : Fin source.val.1.val.variableCount)
    (e : Fin source.val.1.val.constraints.length) : Bool :=
  decide ((codeGraph source.val.1).src e = v) ^^ decide ((codeGraph source.val.1).dst e = v)

theorem codeEdges_eq_ofFn :
    codeEdges source = List.ofFn fun e : Fin source.val.1.val.constraints.length =>
      (((codeGraph source.val.1).src e).val, ((codeGraph source.val.1).dst e).val) := by
  simp only [codeEdges, edgesOfCode, List.map_ofFn]
  rfl

theorem incidenceRows_eq_ofFn :
    numericGraphIncidenceRows source.val.1.val.variableCount (codeEdges source) =
      List.ofFn fun v => List.ofFn fun e => codeIncidence source v e := by
  rw [numericGraphIncidenceRows_eq_ofFn, codeEdges_eq_ofFn]
  congr 1
  funext v
  rw [List.map_ofFn]
  congr 1

theorem mapIdx_ofFn' {α β : Type} {n : ℕ} (f : ℕ → α → β) (g : Fin n → α) :
    (List.ofFn g).mapIdx f = List.ofFn fun i => f i (g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_mapIdx]

theorem gramRows_eq_ofFn :
    booleanGramRows (numericGraphIncidenceRows source.val.1.val.variableCount (codeEdges source)) =
      List.ofFn fun v => List.ofFn fun w =>
        boolDot (List.ofFn fun e => codeIncidence source v e)
          (List.ofFn fun e => codeIncidence source w e) := by
  rw [incidenceRows_eq_ofFn, booleanGramRows, List.map_ofFn]
  congr 1
  funext v
  simp only [Function.comp_apply, List.map_ofFn]
  rfl

theorem adjacencyRows_eq_ofFn :
    adjacencyRows source.val.1.val.variableCount (codeEdges source) =
      List.ofFn fun v => List.ofFn fun w => if v = w then false else
        boolDot (List.ofFn fun e => codeIncidence source v e)
          (List.ofFn fun e => codeIncidence source w e) := by
  rw [adjacencyRows, gramRows_eq_ofFn, booleanClearDiagonal, mapIdx_ofFn']
  congr 1
  funext v
  simp only [mapIdx_ofFn']
  congr 1
  funext w
  simp only [Fin.val_inj]

theorem boolToF2_codeIncidence (v : Fin source.val.1.val.variableCount)
    (e : Fin source.val.1.val.constraints.length) :
    boolToF2 (codeIncidence source v e) =
      (if (codeGraph source.val.1).src e = v then 1 else 0) +
        (if (codeGraph source.val.1).dst e = v then 1 else 0) := by
  unfold codeIncidence
  rw [boolToF2_xor]
  by_cases h1 : (codeGraph source.val.1).src e = v <;>
    by_cases h2 : (codeGraph source.val.1).dst e = v <;> simp [h1, h2]

/-- One edge occurrence from `s` to `d` seen from `v`: the incidences at the other
vertices pair to the label at the other end. -/
theorem edge_neighbour_sum {n : ℕ} (s d v : Fin n) (A : Fin n → ZMod 2) :
    ∑ w, (if v = w then 0 else ((if s = v then (1 : ZMod 2) else 0) + (if d = v then 1 else 0)) *
      ((if s = w then 1 else 0) + (if d = w then 1 else 0))) * A w =
      (if s = v then A d else 0) + (if d = v then A s else 0) := by
  set I : Fin n → ZMod 2 := fun x => (if s = x then 1 else 0) + (if d = x then 1 else 0) with hI
  have hsum : ∑ w, I w * A w = A s + A d := by
    simp only [hI, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hfull : ∑ w, I v * I w * A w = I v * (A s + A d) := by
    rw [← hsum, Finset.mul_sum]
    simp only [mul_assoc]
  have hsplit : ∑ w, (if v = w then 0 else I v * I w) * A w + I v * I v * A v =
      ∑ w, I v * I w * A w := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _
        (Finset.mem_univ v)]
    rw [ite_eq_left rfl, zero_mul, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ite_eq_right (fun h => (Finset.mem_erase.mp hw).1 h.symm)]
  have hLHS : ∑ w, (if v = w then 0 else I v * I w) * A w = I v *
      (A s + A d) + I v * I v * A v := by
    rw [← hfull, ← hsplit, add_assoc, zmod_two_add_self', add_zero]
  change ∑ w, (if v = w then 0 else I v * I w) * A w = _
  rw [hLHS]
  simp only [hI]
  by_cases hs : s = v <;> by_cases hd : d = v
  · subst hs; subst hd; simp [zmod_two_add_self']
  · subst hs; simp [hd]; ring_nf; rw [mul_two, zmod_two_add_self', zero_add]
  · subst hd; simp [hs]; ring_nf; rw [mul_two, zmod_two_add_self', add_zero]
  · simp [hs, hd]

/-- **The adjacency rows pair to neighbour sums.** -/
theorem boolDot_adjacencyRow (a : Fin source.val.1.val.variableCount → Bool)
    (v : Fin source.val.1.val.variableCount) :
    boolToF2 (boolDot ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v [])
        (List.ofFn a)) =
      scalarNeighbourSum (codeGraph source.val.1) (fun w => boolToF2 (a w)) v := by
  rw [adjacencyRows_eq_ofFn, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, boolDot_ofFn]
  simp only [Fin.eta, boolToF2_and]
  have hentry : ∀ w, boolToF2 (if v = w then false else
      boolDot (List.ofFn fun e => codeIncidence source v e)
        (List.ofFn fun e => codeIncidence source w e)) =
      ∑ e, if v = w then 0 else boolToF2 (codeIncidence source v e) *
        boolToF2 (codeIncidence source w e) := by
    intro w
    split_ifs
    · simp
    · rw [boolDot_ofFn]
      simp only [boolToF2_and]
  simp_rw [hentry, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold scalarNeighbourSum
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [boolToF2_codeIncidence]
  exact edge_neighbour_sum _ _ v (fun w => boolToF2 (a w))

/-- The degree parity is the diagonal of the Gram matrix. -/
theorem degreeParities_getD (v : Fin source.val.1.val.variableCount) :
    boolToF2 ((degreeParities source.val.1.val.variableCount (codeEdges source)).getD v false) =
      (degree (codeGraph source.val.1) v : ZMod 2) := by
  rw [degreeParities, gramRows_eq_ofFn, mapIdx_ofFn', List.getD_eq_getElem _ _ (by simp),
    List.getElem_ofFn]
  simp only [Fin.eta]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, boolDot_ofFn]
  simp only [Fin.eta, Bool.and_self]
  simp_rw [boolToF2_codeIncidence]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, degree]
  push_cast
  rfl

end SymPlGH.Paper.RealHadamard
