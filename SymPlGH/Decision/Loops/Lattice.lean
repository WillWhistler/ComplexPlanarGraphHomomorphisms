module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Integer lattices of relators (Section 44)

Section 44: some minor is nonzero, and its absolute value is at most `ℓ^h` by expanding the
determinant and bounding by the product of the absolute row sums. This file proves that bound
(`abs_det_le_prod_rowSum`) by expansion along the first row.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open Matrix

/-- The absolute row sum of a row of an integer matrix. -/
def rowSum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) : ℤ := ∑ j, |A i j|

/-- The absolute row sum is nonnegative. -/
theorem rowSum_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) : 0 ≤ rowSum A i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The absolute row sums of a minor are at most those of the matrix. -/
theorem rowSum_succAbove_le {n m : ℕ} (A : Matrix (Fin n) (Fin (m + 1)) ℤ) (j : Fin (m + 1)) (i : Fin n) :
    rowSum (A.submatrix id j.succAbove) i ≤ rowSum A i := by
  unfold rowSum
  rw [Fin.sum_univ_succAbove (fun j' => |A i j'|) j]
  simp only [submatrix_apply, id]
  linarith [abs_nonneg (A i j)]

/-- **The determinant is at most the product of the absolute row sums** (Section 44). -/
theorem abs_det_le_prod_rowSum : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), |A.det| ≤ ∏ i, rowSum A i
  | 0, A => by simp
  | n + 1, A => by
    rw [det_succ_row_zero, Fin.prod_univ_succ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have key : ∀ j : Fin (n + 1), |(-1 : ℤ) ^ (j : ℕ) * A 0 j * (A.submatrix Fin.succ j.succAbove).det| ≤
        |A 0 j| * ∏ i : Fin n, rowSum A i.succ := by
      intro j
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_det_le_prod_rowSum _).trans ?_
      exact Finset.prod_le_prod₀ (h0 := fun i _ => rowSum_nonneg _ _)
        (h1 := fun i _ => rowSum_succAbove_le (A.submatrix Fin.succ id) j i)
    refine (Finset.sum_le_sum fun j _ => key j).trans ?_
    rw [← Finset.sum_mul]
    rfl

/-- **Independent rows have a nonzero maximal minor.** -/
theorem exists_minor_ne_zero {n E : ℕ} (A : Matrix (Fin n) (Fin E) ℚ) (hA : LinearIndependent ℚ A.row) :
    ∃ S : Fin n → Fin E, Function.Injective S ∧ (A.submatrix id S).det ≠ 0 := by
  classical
  have hrank : A.rank = n := by simpa using hA.rank_matrix
  have htop : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_range_col, hrank, Module.finrank_fin_fun]
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range A.col)
  rw [htop] at hspan
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan])
  have hfin : Finite b := Module.Finite.finite_basis B
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hS : ∀ i : Fin n, ∃ j, A.col j = (e i : Fin n → ℚ) := fun i => hb (e i).2
  choose S hSj using hS
  refine ⟨S, fun i i' h => e.injective (Subtype.ext ?_), ?_⟩
  · rw [← hSj i, ← hSj i', h]
  · have hcols : (A.submatrix id S).col = fun i => (e i : Fin n → ℚ) := by
      funext i
      rw [← hSj i]; rfl
    have hli' : LinearIndependent ℚ (A.submatrix id S).col := by
      rw [hcols]
      exact hli.comp e e.injective
    rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det] at hli'
    exact hli'.ne_zero

/-- **The cofactors are bounded** by `ℓ^n` when every row has absolute sum at most `ℓ ≥ 1`. -/
theorem abs_adjugate_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {ℓ : ℤ} (hℓ : 1 ≤ ℓ)
    (hM : ∀ i, rowSum M i ≤ ℓ) (i j : Fin n) : |adjugate M i j| ≤ ℓ ^ n := by
  classical
  rw [adjugate_apply]
  refine (abs_det_le_prod_rowSum _).trans ?_
  calc ∏ k, rowSum (M.updateRow j (Pi.single i 1)) k ≤ ∏ _k : Fin n, ℓ := by
        refine Finset.prod_le_prod₀ (fun k _ => rowSum_nonneg _ _) fun k _ => ?_
        by_cases hk : k = j
        · subst hk
          unfold rowSum
          simp only [updateRow_self]
          rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
          simpa using hℓ
        · unfold rowSum
          simp only [updateRow_ne hk]
          exact hM k
    _ = ℓ ^ n := by simp

/-- **Cramer's rule over the integers**: if `c M = w` with `w` integral, then `det M · c = w adj M`. -/
theorem cramer_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℚ) (w : Fin n → ℤ)
    (h : ∀ j, ∑ i, c i * ((M i j : ℤ) : ℚ) = w j) (i : Fin n) :
    (M.det : ℚ) * c i = ∑ j, (w j : ℚ) * ((adjugate M j i : ℤ) : ℚ) := by
  classical
  have hMA : ∀ k, ∑ j, ((M k j : ℤ) : ℚ) * ((adjugate M j i : ℤ) : ℚ) = if k = i then (M.det : ℚ) else 0 := by
    intro k
    have := congrFun (congrFun (mul_adjugate M) k) i
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [show (∑ j, ((M k j : ℤ) : ℚ) * ((adjugate M j i : ℤ) : ℚ)) =
      ((∑ j, M k j * adjugate M j i : ℤ) : ℚ) by push_cast; rfl, this]
    split_ifs <;> simp
  calc (M.det : ℚ) * c i = ∑ k, c k * (if k = i then (M.det : ℚ) else 0) := by
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp [mul_comm]
    _ = ∑ k, c k * ∑ j, ((M k j : ℤ) : ℚ) * ((adjugate M j i : ℤ) : ℚ) := by simp only [hMA]
    _ = ∑ j, (∑ k, c k * ((M k j : ℤ) : ℚ)) * ((adjugate M j i : ℤ) : ℚ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j, (w j : ℚ) * ((adjugate M j i : ℤ) : ℚ) := by simp only [h]

/-- An integer vector as a rational vector. -/
def castV {E : ℕ} (v : Fin E → ℤ) : Fin E → ℚ := fun j => (v j : ℚ)

/-- **A row basis with a nonzero maximal minor**: some rows `r0` of a family of integer rows are
rationally independent, span all the rows rationally, and have a nonzero minor on some columns `S`. -/
theorem exists_rowBasis {m E : ℕ} (R : Fin m → Fin E → ℤ) :
    ∃ (n : ℕ) (r0 : Fin n → Fin m) (S : Fin n → Fin E), Function.Injective S ∧
      (Matrix.of fun i j => R (r0 i) (S j)).det ≠ 0 ∧
      ∀ i, castV (R i) ∈ Submodule.span ℚ (Set.range fun t => castV (R (r0 t))) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range fun i => castV (R i))
  have hfin : b.Finite := (Set.finite_range _).subset hb
  let _ : Fintype b := hfin.fintype
  let n := Fintype.card b
  let e : Fin n ≃ b := (Fintype.equivFin b).symm
  have hpre : ∀ t : Fin n, ∃ i, castV (R i) = (e t : Fin E → ℚ) := fun t => hb (e t).2
  choose r0 hr0 using hpre
  let A : Matrix (Fin n) (Fin E) ℚ := Matrix.of fun t j => (e t : Fin E → ℚ) j
  have hA : LinearIndependent ℚ A.row := hli.comp e e.injective
  obtain ⟨S, hS, hdet⟩ := exists_minor_ne_zero A hA
  refine ⟨n, r0, S, hS, ?_, fun i => ?_⟩
  · intro h0
    apply hdet
    have : A.submatrix id S = (Matrix.of fun i j => R (r0 i) (S j)).map (Int.castRingHom ℚ) := by
      ext i j
      simp only [A, submatrix_apply, id, Matrix.of_apply, map_apply, eq_intCast]
      rw [← hr0 i]; rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · have hrange : (Set.range fun t => castV (R (r0 t))) = b := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩; show castV (R (r0 t)) ∈ b; rw [hr0 t]; exact (e t).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by show castV (R (r0 _)) = x; rw [hr0]; simp⟩
    rw [hrange, hspan]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- A sum of nonnegative values over an injective image is at most the full sum. -/
theorem sum_comp_inj_le {n E : ℕ} (f : Fin E → ℤ) (hf : ∀ j, 0 ≤ f j) (S : Fin n → Fin E)
    (hS : Function.Injective S) : ∑ j, f (S j) ≤ ∑ j, f j := by
  classical
  have : ∑ j, f (S j) = ∑ x ∈ Finset.univ.map ⟨S, hS⟩, f x := by simp
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x

/-- **Cramer's rule for a row basis**: a vector in the rational span of the basis rows has `det M` times
itself an integer combination of them, with coefficients at most `ℓ^n ‖v‖₁`. -/
theorem cramer_rows {n E m : ℕ} (R : Fin m → Fin E → ℤ) (r0 : Fin n → Fin m) (S : Fin n → Fin E)
    (hS : Function.Injective S) {ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hR : ∀ i, ∑ j, |R i j| ≤ ℓ) (v : Fin E → ℤ)
    (hv : castV v ∈ Submodule.span ℚ (Set.range fun t => castV (R (r0 t)))) :
    ∃ q : Fin n → ℤ, (∀ j, (Matrix.of fun i j => R (r0 i) (S j)).det * v j = ∑ t, q t * R (r0 t) j) ∧
      ∀ t, |q t| ≤ ℓ ^ n * ∑ j, |v j| := by
  classical
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => R (r0 i) (S j) with hMdef
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
  have hcj : ∀ j, ∑ t, c t * (R (r0 t) j : ℚ) = (v j : ℚ) := by
    intro j
    have := congrFun hc j
    simpa [castV, Finset.sum_apply] using this
  have hcS : ∀ j, ∑ t, c t * ((M t j : ℤ) : ℚ) = ((v (S j) : ℤ) : ℚ) := fun j => hcj (S j)
  let q : Fin n → ℤ := fun t => ∑ j, v (S j) * adjugate M j t
  have hq : ∀ t, (M.det : ℚ) * c t = (q t : ℚ) := by
    intro t
    rw [cramer_int M c (fun j => v (S j)) hcS t]
    push_cast [q]; rfl
  refine ⟨q, fun j => ?_, fun t => ?_⟩
  · have h1 : ((M.det * v j : ℤ) : ℚ) = ((∑ t, q t * R (r0 t) j : ℤ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_sum]
      rw [← hcj j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hq t]; ring
    exact_mod_cast h1
  · have hrow : ∀ i, rowSum M i ≤ ℓ := fun i =>
      (sum_comp_inj_le (fun j => |R (r0 i) j|) (fun _ => abs_nonneg _) S hS).trans (hR (r0 i))
    calc |q t| ≤ ∑ j, |v (S j) * adjugate M j t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |v (S j)| * ℓ ^ n := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_adjugate_le M hℓ hrow j t) (abs_nonneg _)
      _ = ℓ ^ n * ∑ j, |v (S j)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ℓ ^ n * ∑ j, |v j| := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by omega) _)
          exact sum_comp_inj_le (fun j => |v j|) (fun _ => abs_nonneg _) S hS

/-- Rows with a nonzero maximal minor are independent. -/
theorem eq_zero_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) (a : Fin n → ℤ)
    (h : ∀ j, ∑ t, a t * M t j = 0) (t : Fin n) : a t = 0 := by
  have h' : ∀ j, ∑ t, (a t : ℚ) * ((M t j : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
    intro j; exact_mod_cast h j
  have := cramer_int M (fun t => (a t : ℚ)) (fun _ => 0) h' t
  simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd (by exact_mod_cast h1) hM
  · exact_mod_cast h1

/-- If every row of an integer matrix has absolute row sum at most `ℓ`, every square minor has
    absolute determinant at most `ℓⁿ`. -/
theorem abs_det_le_pow {n m E : ℕ} (R : Fin m → Fin E → ℤ) (r0 : Fin n → Fin m) (S : Fin n → Fin E)
    (hS : Function.Injective S) {ℓ : ℤ} (hR : ∀ i, ∑ j, |R i j| ≤ ℓ) :
    |(Matrix.of fun i j => R (r0 i) (S j)).det| ≤ ℓ ^ n := by
  refine (abs_det_le_prod_rowSum _).trans ?_
  calc ∏ i, rowSum (Matrix.of fun i j => R (r0 i) (S j)) i ≤ ∏ _i : Fin n, ℓ :=
        Finset.prod_le_prod₀ (fun i _ => rowSum_nonneg _ _) fun i _ =>
          (sum_comp_inj_le (fun j => |R (r0 i) j|) (fun _ => abs_nonneg _) S hS).trans (hR (r0 i))
    _ = ℓ ^ n := by simp

/-- The bound on the coefficients of an element of a lattice of relators. -/
def coefB (m E : ℕ) (ℓ V : ℤ) : ℤ := ℓ ^ E * (1 + V + m * ℓ ^ E * ℓ)

/-- **Small integer coefficients** (Section 44: integer coefficients expressing it as their
combination): an integer combination of rows of absolute sum at most `ℓ` is also a combination with
coefficients at most `coefB m E ℓ ‖v‖₁`. -/
theorem exists_small_coeffs {m E : ℕ} (R : Fin m → Fin E → ℤ) {ℓ : ℤ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ ℓ) (y : Fin m → ℤ) :
    ∃ x : Fin m → ℤ, (∀ j, ∑ i, x i * R i j = ∑ i, y i * R i j) ∧
      ∀ i, |x i| ≤ coefB m E ℓ (∑ j, |∑ i, y i * R i j|) := by
  classical
  obtain ⟨n, r0, S, hS, hdet, hspan⟩ := exists_rowBasis R
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => R (r0 i) (S j) with hMdef
  set D := M.det with hD
  have hnE : n ≤ E := by simpa using Fintype.card_le_of_injective S hS
  have hDle : |D| ≤ ℓ ^ E :=
    (abs_det_le_pow R r0 S hS hR).trans (pow_le_pow_right₀ hℓ hnE)
  have hD1 : 1 ≤ |D| := Int.one_le_abs hdet
  -- `D R_i` lies in the integer span of the basis rows
  have hq : ∀ i, ∃ qi : Fin n → ℤ, ∀ j, D * R i j = ∑ t, qi t * R (r0 t) j := fun i => by
    obtain ⟨qi, h1, -⟩ := cramer_rows R r0 S hS hℓ hR (R i) (hspan i)
    exact ⟨qi, h1⟩
  choose qi hqi using hq
  set v : Fin E → ℤ := fun j => ∑ i, y i * R i j with hv
  set ρ : Fin m → ℤ := fun i => y i % D
  set z : Fin m → ℤ := fun i => y i / D
  have hy : ∀ i, y i = D * z i + ρ i := fun i => by
    have := Int.emod_def (y i) D; simp only [ρ, z]; linarith
  -- the remainder `u = v - Σ ρ_i R_i` and its coefficients on the basis rows
  set u : Fin E → ℤ := fun j => v j - ∑ i, ρ i * R i j with hu
  set c' : Fin n → ℤ := fun t => ∑ i, z i * qi i t
  have hu' : ∀ j, u j = ∑ t, c' t * R (r0 t) j := by
    intro j
    simp only [hu, hv, c']
    have : ∀ i, y i * R i j - ρ i * R i j = z i * (D * R i j) := fun i => by rw [hy i]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => this i]
    simp only [hqi, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  have hus : castV u ∈ Submodule.span ℚ (Set.range fun t => castV (R (r0 t))) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun t => (c' t : ℚ), funext fun j => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castV, hu' j]
    push_cast; rfl
  obtain ⟨qu, hqu1, hqu2⟩ := cramer_rows R r0 S hS hℓ hR u hus
  -- independence: `D c'_t = qu_t`
  have hind : ∀ t, D * c' t = qu t := by
    intro t
    have := eq_zero_of_det_ne_zero M hdet (fun t => D * c' t - qu t) (fun j => by
      have h1 := hqu1 (S j)
      have h2 := hu' (S j)
      simp only [hMdef, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, h2, Finset.mul_sum]
      exact sub_eq_zero.2 (Finset.sum_congr rfl fun t _ => by ring)) t
    linarith
  have hc' : ∀ t, |c' t| ≤ ℓ ^ E * ∑ j, |u j| := by
    intro t
    have h1 : |c' t| ≤ |qu t| := by
      rw [← hind t, abs_mul]; nlinarith [abs_nonneg (c' t)]
    refine h1.trans ((hqu2 t).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ hnE)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  -- the norm of `u`
  have hρ : ∀ i, |ρ i| ≤ ℓ ^ E := fun i => by
    have h0 : 0 ≤ ρ i := Int.emod_nonneg _ hdet
    have h1 : ρ i < |D| := by
      have := Int.emod_lt (y i) hdet; rwa [Int.natCast_natAbs] at this
    rw [abs_of_nonneg h0]; linarith
  have hun : ∑ j, |u j| ≤ ∑ j, |v j| + m * ℓ ^ E * ℓ := by
    calc ∑ j, |u j| ≤ ∑ j, (|v j| + ∑ i, |ρ i| * |R i j|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ = ∑ j, |v j| + ∑ i, |ρ i| * ∑ j, |R i j| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ j, |v j| + ∑ _i : Fin m, ℓ ^ E * ℓ := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          exact mul_le_mul (hρ i) (hR i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (pow_nonneg (by omega) _)
      _ = ∑ j, |v j| + m * ℓ ^ E * ℓ := by simp [mul_assoc]
  -- the small coefficients
  refine ⟨fun i => ρ i + ∑ t, if r0 t = i then c' t else 0, fun j => ?_, fun i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm (f := fun i t => if r0 t = i then c' t * R i j else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hu' j]
    simp only [hu, hv]; ring
  · -- the basis rows are distinct, so at most one term of the sum is not zero
    have hinj : Function.Injective r0 := by
      intro t t' htt
      by_contra hne
      apply hdet
      refine Matrix.det_zero_of_row_eq hne ?_
      funext j
      simp only [hMdef, Matrix.of_apply, htt]
    have h1 : |∑ t, if r0 t = i then c' t else 0| ≤ ℓ ^ E * ∑ j, |u j| := by
      by_cases hi : ∃ t, r0 t = i
      · obtain ⟨t, rfl⟩ := hi
        rw [Finset.sum_eq_single t (fun t' _ ht' => ite_eq_right fun h => ht' (hinj h))
          (fun h => absurd (Finset.mem_univ t) h), ite_eq_left rfl]
        exact hc' t
      · push Not at hi
        simp only [hi, ite_false, Finset.sum_const_zero, abs_zero]
        exact mul_nonneg (pow_nonneg (by omega) _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have hE0 : (0 : ℤ) ≤ ℓ ^ E := pow_nonneg (by omega) _
    unfold coefB
    calc |ρ i + ∑ t, if r0 t = i then c' t else 0| ≤ |ρ i| + |∑ t, if r0 t = i then c' t else 0| :=
          abs_add_le _ _
      _ ≤ ℓ ^ E + ℓ ^ E * ∑ j, |u j| := add_le_add (hρ i) h1
      _ ≤ ℓ ^ E + ℓ ^ E * (∑ j, |v j| + m * ℓ ^ E * ℓ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hun hE0)
      _ = ℓ ^ E * (1 + ∑ j, |v j| + m * ℓ ^ E * ℓ) := by ring

end SymPlGH.Decision.Loops
