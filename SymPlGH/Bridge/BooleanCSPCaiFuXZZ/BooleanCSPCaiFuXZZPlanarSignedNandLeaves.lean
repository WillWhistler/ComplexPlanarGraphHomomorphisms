module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicCoverValue
public import SymPlGH.Problem.FixedPendantPublic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Planar leaf samples for signed NAND marks

The public pendant-network printer can attach any number of
private leaves at each marked source vertex. For the NAND interaction,
the leaf sum is 2 on an unselected vertex and 1 on a selected vertex.
These are the positive samples of a polynomial whose value at -1
recovers the negative unary marks, up to one sign per mark.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.FixedGadgetNetwork
open scoped BigOperators

noncomputable section

def xzzNandMatrix : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ :=
  fun _ first second =>
    (SymPlGH.Problem.GraphMatrix.independentSetNAND first second : ℚ)

/-- The attachment sites: each marked vertex repeated `k` times. -/
def xzzMarkedLeafSites {n : ℕ} (marks : List (Fin n)) (k : ℕ) : List ℕ :=
  marks.flatMap fun vertex => List.replicate k vertex.val

/-- Every marked leaf site is a valid vertex. -/
theorem xzzMarkedLeafSites_valid {n : ℕ} (marks : List (Fin n)) (k : ℕ) :
    ∀ vertex ∈ xzzMarkedLeafSites marks k, vertex < n := by
  intro vertex hvertex
  obtain ⟨mark, hmark, hmem⟩ := List.mem_flatMap.mp hvertex
  have heq : vertex = mark.val := by
    exact (List.mem_replicate.mp hmem).2
  simpa only [heq] using mark.isLt

/-- The plane graph with `k` pendant leaves at each marked vertex. -/
def xzzMarkedLeafPublicQuery (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) (k : ℕ) : PlaneGraphInput :=
  attachPendantNetwork input (xzzMarkedLeafSites marks k)
    (xzzMarkedLeafSites_valid marks k)

private theorem xzz_nand_row_sum (bit : Fin 2) :
    (∑ colour : Fin 2,
      (SymPlGH.Problem.GraphMatrix.independentSetNAND bit colour : ℚ)) =
      if bit = 0 then 2 else 1 := by
  fin_cases bit <;>
    norm_num [Fin.sum_univ_two,
      SymPlGH.Problem.GraphMatrix.independentSetNAND]

private theorem xzz_marked_leaf_weight (input : PlaneGraphInput)
    (σ : Fin input.val.vertices → Fin 2) (mark : Fin input.val.vertices) :
    pendantRowWeight xzzNandMatrix
      input.val.toPlanarHomMixedCode σ mark.val =
        if σ mark = 0 then 2 else 1 := by
  change (if h : mark.val < input.val.vertices then
    ∑ colour : Fin 2,
      xzzNandMatrix 0 (σ ⟨mark.val, h⟩) colour else 1) = _
  simp only [dite_eq_left mark.isLt]
  simpa [xzzNandMatrix] using xzz_nand_row_sum (σ mark)

/-- The polynomial whose values give the leaf samples. -/
def xzzMarkedLeafPolynomial (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) : Polynomial ℚ :=
  ∑ σ : Fin input.val.vertices → Fin 2,
    Polynomial.C (factor input.val.toPlanarHomMixedCode
      xzzNandMatrix
      (fun label : Fin 0 => label.elim0) σ) *
      (marks.map fun mark =>
        if σ mark = 0 then Polynomial.X else 1).prod

private theorem xzzMarkedMonomial_eq_pow {n : ℕ}
    (marks : List (Fin n)) (σ : Fin n → Fin 2) :
    (marks.map fun mark =>
      if σ mark = 0 then (Polynomial.X : Polynomial ℚ) else 1).prod =
      Polynomial.X ^ (marks.filter fun mark => σ mark = 0).length := by
  induction marks with
  | nil => simp
  | cons mark rest ih =>
      by_cases h : σ mark = 0
      · simp [h, ih, pow_succ, mul_comm]
      · simp [h, ih]

/-- The marked leaf polynomial has degree at most the number of marks. -/
theorem xzzMarkedLeafPolynomial_degree_lt (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) :
    (xzzMarkedLeafPolynomial input marks).degree < marks.length + 1 := by
  have hdegree :
      (xzzMarkedLeafPolynomial input marks).natDegree ≤ marks.length := by
    unfold xzzMarkedLeafPolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro σ _
    rw [xzzMarkedMonomial_eq_pow]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (List.length_filter_le _ _)
  exact Polynomial.degree_le_natDegree |>.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdegree))

/-- The signed value of a plane graph with marks. -/
def xzzSignedMarkedValue (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) : ℚ :=
  ∑ σ : Fin input.val.vertices → Fin 2,
    factor input.val.toPlanarHomMixedCode
      xzzNandMatrix
      (fun label : Fin 0 => label.elim0) σ *
      (marks.map fun mark => if σ mark = 0 then (1 : ℚ) else -1).prod

private theorem xzz_marked_sign_product {n : ℕ}
    (marks : List (Fin n)) (σ : Fin n → Fin 2) :
    (-1 : ℚ) ^ marks.length *
      (marks.map fun mark => if σ mark = 0 then (-1 : ℚ) else 1).prod =
      (marks.map fun mark => if σ mark = 0 then (1 : ℚ) else -1).prod := by
  induction marks with
  | nil => norm_num
  | cons mark rest ih =>
      by_cases h : σ mark = 0
      · simp [h, pow_succ, ih, mul_comm]
      · simp [h, pow_succ, ih, mul_comm]

/-- The marked leaf polynomial at `-1`, multiplied by `(-1) ^ (number of marks)`, is the signed
    marked value. -/
theorem xzzMarkedLeafPolynomial_eval_negOne (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) :
    (-1 : ℚ) ^ marks.length *
      (xzzMarkedLeafPolynomial input marks).eval (-1) =
        xzzSignedMarkedValue input marks := by
  unfold xzzMarkedLeafPolynomial xzzSignedMarkedValue
  simp only [Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have heval :
      Polynomial.eval (-1)
          (List.map (fun mark => if σ mark = 0 then
            (Polynomial.X : Polynomial ℚ) else 1) marks).prod =
        (marks.map fun mark => if σ mark = 0 then (-1 : ℚ) else 1).prod := by
    rw [Polynomial.eval_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro mark _
    by_cases h : σ mark = 0 <;> simp [h]
  rw [heval]
  calc
    _ = factor input.val.toPlanarHomMixedCode xzzNandMatrix
          (fun label : Fin 0 => label.elim0) σ *
        ((-1 : ℚ) ^ marks.length *
          (marks.map fun mark => if σ mark = 0 then (-1 : ℚ) else 1).prod) := by
            ring
    _ = _ := by rw [xzz_marked_sign_product]

private theorem xzzMarkedLeafSites_weight (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) (k : ℕ)
    (σ : Fin input.val.vertices → Fin 2) :
    ((xzzMarkedLeafSites marks k).map
      (pendantRowWeight xzzNandMatrix
        input.val.toPlanarHomMixedCode σ)).prod =
      (marks.map fun mark =>
        if σ mark = 0 then (2 : ℚ) ^ k else 1).prod := by
  induction marks with
  | nil => simp [xzzMarkedLeafSites]
  | cons mark rest ih =>
      simp only [xzzMarkedLeafSites] at ih
      simp only [xzzMarkedLeafSites, List.flatMap_cons,
        List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons]
      rw [xzz_marked_leaf_weight]
      rw [ih]
      split_ifs <;> simp

/-- The cover presentation assigns to the `k`-th marked leaf public query the value of the marked
    leaf polynomial at `2 ^ k`. -/
theorem xzzMarkedLeafPublicQuery_eval (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) (k : ℕ) :
    SymPlGH.GHStatement.value caiFuXZZCoverGHPresentation
      (xzzMarkedLeafPublicQuery input marks k) =
        (xzzMarkedLeafPolynomial input marks).eval (2 ^ k) := by
  rw [xzzMarkedLeafPublicQuery, value_attachPendantNetwork]
  change (∑ σ : Fin input.val.vertices → Fin 2,
    factor input.val.toPlanarHomMixedCode xzzNandMatrix
      (fun label : Fin 0 => label.elim0) σ *
    ((xzzMarkedLeafSites marks k).map
      (pendantRowWeight xzzNandMatrix
        input.val.toPlanarHomMixedCode σ)).prod) = _
  unfold xzzMarkedLeafPolynomial
  simp only [Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [xzzMarkedLeafSites_weight]
  induction marks with
  | nil => simp
  | cons mark rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      by_cases h : σ mark = 0 <;> simp [h]

/-- The public query with `k` leaves gives a sample of the cover polynomial. -/
theorem xzzMarkedLeafPublicQuery_coverSample (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) (k : ℕ) :
    caiFuXZZGeneralPublicCoverValue
      (xzzMarkedLeafPublicQuery input marks k) =
        (xzzMarkedLeafPolynomial input marks).eval (2 ^ k) := by
  rw [caiFuXZZGeneralPublicCoverValue_eq_gh]
  exact xzzMarkedLeafPublicQuery_eval input marks k

/-- The interpolation node of a sample index. -/
def xzzMarkedLeafNode (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices))
    (index : Fin (marks.length + 1)) : ℚ :=
  (2 : ℚ) ^ index.val

/-- The interpolation nodes of the marked leaf queries are distinct. -/
theorem xzzMarkedLeafNode_injective (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) :
    Function.Injective (xzzMarkedLeafNode input marks) := by
  intro first second heq
  exact Fin.ext ((pow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) heq)

end
end SymPlGH.Bridge
