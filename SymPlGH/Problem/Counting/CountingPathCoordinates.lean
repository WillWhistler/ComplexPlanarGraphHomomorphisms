module

public import SymPlGH.Statement.GHDefs

/-!
# Coordinates of a graph value as an integer path sum

See Theorem 39.5. Fix a presentation with field coordinates. Multiplication by an element is the matrix of
its coordinates against the coordinate basis (`mulMatrix`), so the coordinates of a product of a list are the
product of the matrices applied to the coordinates of one (`coordinates_listProd`). Expanding the matrix product
gives a sum over index paths (`ofFn_prod_mulVec_apply`). With a common denominator `D` of all matrix entries of the
entries of the interaction and a denominator `D₀` of the coordinates of one, the coordinate `j` of the value at a
graph with `m` edge occurrences, times `D₀ D ^ m`, is an integer sum over vertex assignments and paths ending in
`j` (`scaled_coordinate_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement
open scoped BigOperators

section Field

variable (F : ExactFieldPresentation)

/-- The coordinate basis vector with coordinate one at `k`. -/
def unitVector (k : Fin F.dimension) : F.K :=
  F.coordinates.symm (Pi.single k 1)

/-- The matrix of multiplication by `x` in the coordinate basis. -/
def mulMatrix (x : F.K) : Matrix (Fin F.dimension) (Fin F.dimension) ℚ :=
  fun i k => F.coordinates (x * unitVector F k) i

theorem eq_sum_unitVector (y : F.K) : y = ∑ k, F.coordinates y k • unitVector F k := by
  apply F.coordinates.injective
  rw [map_sum]
  simp only [map_smul, unitVector, LinearEquiv.apply_symm_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem coordinates_mul (x y : F.K) :
    F.coordinates (x * y) = (mulMatrix F x).mulVec (F.coordinates y) := by
  ext i
  conv_lhs => rw [eq_sum_unitVector F y]
  rw [Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    mulMatrix]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem coordinates_listProd (xs : List F.K) :
    F.coordinates xs.prod = (xs.map (mulMatrix F)).prod.mulVec (F.coordinates 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.prod_cons, coordinates_mul, ih, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

end Field

section Paths

variable {R : Type} [CommSemiring R] {d : ℕ}

/-- **The path expansion of a product of matrices applied to a vector**: the entry `j` is the sum over index paths
`j = p₀, p₁, …, p_l` of the products of the entries along the path times the vector at the end. -/
theorem ofFn_prod_mulVec_apply (l : ℕ) (A : Fin l → Matrix (Fin d) (Fin d) R) (v : Fin d → R) (j : Fin d) :
    ((List.ofFn A).prod.mulVec v) j =
      ∑ p : Fin l → Fin d, (∏ t : Fin l, A t ((Fin.cons j p : Fin (l + 1) → Fin d) t.castSucc)
        ((Fin.cons j p : Fin (l + 1) → Fin d) t.succ)) * v ((Fin.cons j p : Fin (l + 1) → Fin d) (Fin.last l)) := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [← (Fin.consEquiv fun _ : Fin (l + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := ih (fun i => A i.succ) k
      simp only [Matrix.mulVec, dotProduct] at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
        ← Fin.succ_castSucc]
      rw [mul_assoc]
      rfl

end Paths

section Scaled

/-- The integer `(D / r.den) * r.num`, equal to `D * r` when the denominator of `r` divides `D`. -/
def scaledInt (D : ℕ) (r : ℚ) : ℤ :=
  ((D / r.den : ℕ) : ℤ) * r.num

theorem cast_scaledInt {D : ℕ} {r : ℚ} (h : r.den ∣ D) : ((scaledInt D r : ℤ) : ℚ) = D * r := by
  obtain ⟨c, rfl⟩ := h
  rw [scaledInt, Nat.mul_div_cancel_left c r.den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

variable {q : ℕ} (P : Presentation q)

/-- The multiplication matrix of the entry `(a, b)` of the interaction. -/
def entryMatrix (a b : Fin q) : Matrix (Fin P.field.dimension) (Fin P.field.dimension) ℚ :=
  mulMatrix P.field (P.interaction.table a b)

/-- A common denominator of the entries of all multiplication matrices of the interaction. -/
def tableScale : ℕ :=
  ∏ a : Fin q, ∏ b : Fin q, ∏ i : Fin P.field.dimension, ∏ k : Fin P.field.dimension, (entryMatrix P a b i k).den

/-- A common denominator of the coordinates of one. -/
def unitScale : ℕ :=
  ∏ i : Fin P.field.dimension, (P.field.coordinates 1 i).den

theorem tableScale_pos : 0 < tableScale P := by
  unfold tableScale
  exact Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => Finset.prod_pos fun i _ =>
    Finset.prod_pos fun k _ => (entryMatrix P a b i k).den_pos

theorem unitScale_pos : 0 < unitScale P :=
  Finset.prod_pos fun i _ => (P.field.coordinates 1 i).den_pos

/-- The integer transition table: `tableScale` times the multiplication matrix of an entry. -/
def intTable (a b : Fin q) (i k : Fin P.field.dimension) : ℤ :=
  scaledInt (tableScale P) (entryMatrix P a b i k)

/-- The integer start vector: `unitScale` times the coordinates of one. -/
def intUnit (i : Fin P.field.dimension) : ℤ :=
  scaledInt (unitScale P) (P.field.coordinates 1 i)

theorem cast_intTable (a b : Fin q) (i k : Fin P.field.dimension) :
    ((intTable P a b i k : ℤ) : ℚ) = tableScale P * entryMatrix P a b i k := by
  refine cast_scaledInt ?_
  unfold tableScale
  refine (Finset.dvd_prod_of_mem (fun k => (entryMatrix P a b i k).den) (Finset.mem_univ k)).trans ?_
  refine (Finset.dvd_prod_of_mem (fun i => ∏ k, (entryMatrix P a b i k).den) (Finset.mem_univ i)).trans ?_
  refine (Finset.dvd_prod_of_mem (fun b => ∏ i, ∏ k, (entryMatrix P a b i k).den) (Finset.mem_univ b)).trans ?_
  exact Finset.dvd_prod_of_mem (fun a => ∏ b, ∏ i, ∏ k, (entryMatrix P a b i k).den) (Finset.mem_univ a)

theorem cast_intUnit (i : Fin P.field.dimension) :
    ((intUnit P i : ℤ) : ℚ) = unitScale P * P.field.coordinates 1 i :=
  cast_scaledInt (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- The value of the interaction at a multigraph with `n` vertices and `m` edge occurrences given by their ends. -/
def graphValue (n m : ℕ) (src dst : Fin m → Fin n) : P.field.K :=
  ∑ σ : Fin n → Fin q, ∏ e : Fin m, P.interaction.table (σ (src e)) (σ (dst e))

/-- The integer weight of a vertex assignment and an index path `j = p₀, …, p_m` ending at the start vector. -/
def pathWeight (n m : ℕ) (src dst : Fin m → Fin n) (j : Fin P.field.dimension) (σ : Fin n → Fin q)
    (p : Fin m → Fin P.field.dimension) : ℤ :=
  (∏ t : Fin m, intTable P (σ (src t)) (σ (dst t)) ((Fin.cons j p : Fin (m + 1) → Fin P.field.dimension) t.castSucc)
      ((Fin.cons j p : Fin (m + 1) → Fin P.field.dimension) t.succ)) *
    intUnit P ((Fin.cons j p : Fin (m + 1) → Fin P.field.dimension) (Fin.last m))

/-- **The scaled coordinate of a graph value is an integer path sum.** -/
theorem scaled_coordinate_graphValue (n m : ℕ) (src dst : Fin m → Fin n) (j : Fin P.field.dimension) :
    (unitScale P : ℚ) * (tableScale P : ℚ) ^ m * P.field.coordinates (graphValue P n m src dst) j =
      ((∑ σ : Fin n → Fin q, ∑ p : Fin m → Fin P.field.dimension, pathWeight P n m src dst j σ p : ℤ) : ℚ) := by
  rw [graphValue, map_sum, Finset.sum_apply, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← List.prod_ofFn, coordinates_listProd, List.map_ofFn, ofFn_prod_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [pathWeight, Function.comp_apply, Int.cast_mul, Int.cast_prod, cast_intTable, cast_intUnit,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold entryMatrix
  ring

end Scaled

end SymPlGH.GHStatement.CountingEvaluation
