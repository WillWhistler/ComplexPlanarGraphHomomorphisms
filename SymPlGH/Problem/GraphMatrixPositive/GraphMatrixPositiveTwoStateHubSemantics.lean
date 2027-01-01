module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassObstruction
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Degree-weighted hub queries for a symmetric two-state matrix

Each source edge occurrence supplies one spoke at each endpoint, repeated
`t` times. A loop therefore supplies two parallel spokes. The hub has
vertex number zero, and old vertices retain their numbers after `Fin.succ`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Lift the source edges to nonhub vertices and add one spoke block for
each endpoint of every source edge occurrence. -/
def twoStateHubEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) (k t : ℕ) :
    List (Fin (n + 1) × Fin (n + 1)) :=
  edges.flatMap (fun edge =>
      List.replicate k (edge.1.succ, edge.2.succ) ++
      List.replicate t (0, edge.1.succ) ++
      List.replicate t (0, edge.2.succ))

/-- The public graph retains the declared old vertices and the hub,
including when the source has no edges. -/
def twoStateHubCode (source : Code) (k t : ℕ) : Code :=
  ofEdges (source.val.variableCount + 1)
    (twoStateHubEdges (edgesOfCode source) k t)

/-- Every edge occurrence contributes one original-edge block and two
spoke blocks; no endpoints are deduplicated. -/
theorem twoStateHubEdges_weight
    {R : Type*} [CommMonoid R] {n : ℕ}
    (M : Fin 2 → Fin 2 → R)
    (edges : List (Fin n × Fin n)) (k t : ℕ)
    (hub : Fin 2) (spin : Fin n → Fin 2) :
    edgeWeight M (twoStateHubEdges edges k t)
        (Fin.cons hub spin) =
      (edges.map fun edge =>
        M (spin edge.1) (spin edge.2) ^ k *
          M hub (spin edge.1) ^ t *
          M hub (spin edge.2) ^ t).prod := by
  induction edges with
  | nil => simp [twoStateHubEdges, edgeWeight]
  | cons edge rest ih =>
      calc
        edgeWeight M (twoStateHubEdges (edge :: rest) k t)
            (Fin.cons hub spin) =
          M (spin edge.1) (spin edge.2) ^ k *
            M hub (spin edge.1) ^ t *
            M hub (spin edge.2) ^ t *
            edgeWeight M (twoStateHubEdges rest k t)
              (Fin.cons hub spin) := by
                simp [twoStateHubEdges, edgeWeight,
                  List.prod_append, mul_assoc]
        _ = _ := by
          rw [ih]
          simp only [List.map_cons, List.prod_cons]

/-- Separate the original-edge product from the paired-spoke
product before evaluating a particular matrix. -/
theorem twoStateHubEdges_weight_split
    {R : Type*} [CommMonoid R] {n : ℕ}
    (M : Fin 2 → Fin 2 → R)
    (edges : List (Fin n × Fin n)) (k t : ℕ)
    (hub : Fin 2) (spin : Fin n → Fin 2) :
    edgeWeight M (twoStateHubEdges edges k t)
        (Fin.cons hub spin) =
      (edgeWeight M edges spin) ^ k *
        ((edges.map fun edge =>
          M hub (spin edge.1) * M hub (spin edge.2)).prod) ^ t := by
  rw [twoStateHubEdges_weight]
  induction edges with
  | nil => simp [edgeWeight]
  | cons edge rest ih =>
      simp only [List.map_cons, List.prod_cons, edgeWeight] at *
      rw [ih]
      simp [mul_pow, mul_assoc, mul_comm, mul_left_comm]

/-- A two-state matrix invariant under simultaneous spin complement
has equal rooted contributions from the two hub colours. -/
theorem twoStateHub_rooted_flip
    {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin 2 → Fin 2 → R)
    (hflip : ∀ i j, M (Fin.revPerm i) (Fin.revPerm j) = M i j)
    (edges : List (Fin (n + 1) × Fin (n + 1))) :
    rootedValue M edges 1 = rootedValue M edges 0 := by
  have h := rootedValue_colorEquiv M Fin.revPerm hflip edges 0
  simpa [Fin.revPerm, Fin.rev] using h

/-- The full query value has one contribution per hub colour. -/
theorem twoStateHub_value_eq_rooted_sum
    {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin 2 → Fin 2 → R)
    (edges : List (Fin (n + 1) × Fin (n + 1))) :
    value M (ofEdges (n + 1) edges) =
      rootedValue M edges 0 + rootedValue M edges 1 := by
  classical
  rw [value_ofEdges_eq_list]
  calc
    (∑ assignment : Fin (n + 1) → Fin 2,
      edgeWeight M edges assignment) =
        ∑ pair : Fin 2 × (Fin n → Fin 2),
          edgeWeight M edges (Fin.cons pair.1 pair.2) := by
            apply Fintype.sum_equiv
              (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).symm
            intro assignment
            simp [Fin.consEquiv, Fin.cons_self_tail]
    _ = rootedValue M edges 0 + rootedValue M edges 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      rfl

/-- The explicit complement pairing contributes the scalar two. -/
theorem twoStateHub_value_eq_two_rooted
    {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Fin 2 → Fin 2 → R)
    (hflip : ∀ i j, M (Fin.revPerm i) (Fin.revPerm j) = M i j)
    (edges : List (Fin (n + 1) × Fin (n + 1))) :
    value M (ofEdges (n + 1) edges) =
      (2 : R) * rootedValue M edges 0 := by
  rw [twoStateHub_value_eq_rooted_sum,
    twoStateHub_rooted_flip M hflip edges]
  ring

/-- The checked hub query reduces to the zero-hub assignment sum
when simultaneous spin complement preserves the matrix. -/
theorem twoStateHubCode_value_eq_two_zero
    {R : Type*} [CommSemiring R]
    (M : Fin 2 → Fin 2 → R)
    (hflip : ∀ i j, M (Fin.revPerm i) (Fin.revPerm j) = M i j)
    (source : Code) (k t : ℕ) :
    value M (twoStateHubCode source k t) =
      (2 : R) *
        ∑ spin : Fin source.val.variableCount → Fin 2,
          edgeWeight M
            (twoStateHubEdges (edgesOfCode source) k t)
            (Fin.cons 0 spin) := by
  exact twoStateHub_value_eq_two_rooted M hflip
    (twoStateHubEdges (edgesOfCode source) k t)

private theorem positiveTwoState_equalDiagonal_flip
    (a b : ℕ) (first second : Fin 2) :
    (positiveTwoStateMatrix a b a (Fin.revPerm first)
        (Fin.revPerm second) : ℚ) =
      (positiveTwoStateMatrix a b a first second : ℚ) := by
  fin_cases first <;> fin_cases second <;>
    simp [positiveTwoStateMatrix, Fin.revPerm, Fin.rev]

private theorem positiveTwoState_equalDiagonal_spoke
    (a b : ℕ) (ha : 0 < a) (spin : Fin 2) :
    (positiveTwoStateMatrix a b a 0 spin : ℚ) =
      (a : ℚ) * ((b : ℚ) / (a : ℚ)) ^ spin.val := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  fin_cases spin <;> simp [positiveTwoStateMatrix]
  field_simp [ha0]

/-- The spoke weight records the degree-weighted number of selected
endpoint slots, with two slots for a loop. -/
theorem positiveTwoState_equalDiagonal_spokeProduct
    {n : ℕ} (a b : ℕ) (ha : 0 < a)
    (edges : List (Fin n × Fin n))
    (spin : Fin n → Fin 2) :
    (edges.map fun edge =>
      (positiveTwoStateMatrix a b a 0 (spin edge.1) : ℚ) *
        (positiveTwoStateMatrix a b a 0 (spin edge.2) : ℚ)).prod =
      (a : ℚ) ^ (2 * edges.length) *
        ((b : ℚ) / (a : ℚ)) ^
          (twoStateSelectedDegree edges spin) := by
  rw [twoStateSelectedDegree_eq_endpointSum]
  induction edges with
  | nil => simp
  | cons edge rest ih =>
      simp only [List.map_cons, List.prod_cons,
        List.length_cons, List.sum_cons]
      rw [positiveTwoState_equalDiagonal_spoke a b ha (spin edge.1),
        positiveTwoState_equalDiagonal_spoke a b ha (spin edge.2), ih]
      rw [pow_add, pow_add]
      convert congrArg₂ (· * ·)
        (show (a : ℚ) * (a : ℚ) * (a : ℚ) ^ (2 * rest.length) =
          (a : ℚ) ^ (2 * (rest.length + 1)) by
          rw [show 2 * (rest.length + 1) = 2 * rest.length + 2 by omega,
            pow_add, pow_two]
          ring)
        (show ((b : ℚ) / (a : ℚ)) ^ (spin edge.1).val *
          ((b : ℚ) / (a : ℚ)) ^ (spin edge.2).val *
          ((b : ℚ) / (a : ℚ)) ^
            (rest.map fun edge =>
              (spin edge.1).val + (spin edge.2).val).sum =
          ((b : ℚ) / (a : ℚ)) ^
            ((spin edge.1).val + (spin edge.2).val +
              (rest.map fun edge =>
                (spin edge.1).val + (spin edge.2).val).sum) by
          rw [pow_add, pow_add]) using 1 <;> ring

/-- The zero-hub assignment weight is the `(D,H)` monomial of the
equal-diagonal chart. -/
theorem positiveTwoState_equalDiagonal_hubWeight
    {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (edges : List (Fin n × Fin n)) (k t : ℕ)
    (spin : Fin n → Fin 2) :
    edgeWeight
        (fun first second =>
          (positiveTwoStateMatrix a b a first second : ℚ))
        (twoStateHubEdges edges k t) (Fin.cons 0 spin) =
      (a : ℚ) ^ (k * edges.length + 2 * edges.length * t) *
        ((b : ℚ) / (a : ℚ)) ^
          (k * twoStateSelectedDegree edges spin +
            t * twoStateSelectedDegree edges spin) *
        (((a : ℚ) * (a : ℚ)) / ((b : ℚ) ^ 2)) ^
          (k * twoStateSelectedEdges edges spin) := by
  rw [twoStateHubEdges_weight_split,
    positiveTwoState_edgeWeight_factor a b a ha hb,
    positiveTwoState_equalDiagonal_spokeProduct a b ha]
  simp only [mul_pow, ← pow_mul]
  rw [show edges.length * k = k * edges.length by ac_rfl,
      show twoStateSelectedDegree edges spin * k =
        k * twoStateSelectedDegree edges spin by ac_rfl,
      show twoStateSelectedEdges edges spin * k =
        k * twoStateSelectedEdges edges spin by ac_rfl,
      show twoStateSelectedDegree edges spin * t =
        t * twoStateSelectedDegree edges spin by ac_rfl]
  simp only [pow_add]
  ring

/-- The checked hub query samples the fixed degree/selected-edge
fiber table. Its factor two is supplied by the explicit global
spin-complement pairing. -/
theorem positiveTwoState_equalDiagonal_hubCode_value
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (source : Code) (k t : ℕ) :
    value
        (fun first second =>
          (positiveTwoStateMatrix a b a first second : ℚ))
        (twoStateHubCode source k t) =
      (2 : ℚ) *
        (a : ℚ) ^
          (k * (edgesOfCode source).length +
            2 * (edgesOfCode source).length * t) *
        ∑ degree ∈ Finset.range (2 * (edgesOfCode source).length + 1),
          ∑ selected ∈ Finset.range ((edgesOfCode source).length + 1),
            (twoStateFiberCount (edgesOfCode source)
                degree selected : ℚ) *
              ((b : ℚ) / (a : ℚ)) ^
                (k * degree + t * degree) *
              (((a : ℚ) * (a : ℚ)) / ((b : ℚ) ^ 2)) ^
                (k * selected) := by
  rw [twoStateHubCode_value_eq_two_zero
    (fun first second =>
      (positiveTwoStateMatrix a b a first second : ℚ))
    (positiveTwoState_equalDiagonal_flip a b) source k t]
  simp_rw [positiveTwoState_equalDiagonal_hubWeight a b ha hb
    (edgesOfCode source) k t]
  let f : ℕ → ℕ → ℚ := fun degree selected =>
    (a : ℚ) ^
        (k * (edgesOfCode source).length +
          2 * (edgesOfCode source).length * t) *
      ((b : ℚ) / (a : ℚ)) ^ (k * degree + t * degree) *
      (((a : ℚ) * (a : ℚ)) / ((b : ℚ) ^ 2)) ^ (k * selected)
  change (2 : ℚ) *
    (∑ spin : Fin source.val.variableCount → Fin 2,
      f (twoStateSelectedDegree (edgesOfCode source) spin)
        (twoStateSelectedEdges (edgesOfCode source) spin)) = _
  rw [twoState_sum_eq_fiber_sum (edgesOfCode source) f]
  simp only [nsmul_eq_mul]
  simp only [Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  funext degree
  apply Finset.sum_congr rfl
  intro selected _
  ring

end SymPlGH.Problem.GraphMatrix
