module

public import SymPlGH.Decision.Even.Open.SeedTotal
public import SymPlGH.Even.Direct.Seed.SeedTail

/-!
# The replica coordinates of the seed

Lemma 41.2 (for any diagram with table `f`, separating the sums over the `d` coordinates shows that the
replica table on assignments `(x_1,…,x_d)` is `∏_i f(x_i)`) and Section 42 (the half-degree modulo `h` with
representatives `1, …, h`, and `p(1) = h`, `p(j) = j - 1` otherwise; for a vertex
of degree `2m > 0`, `j ≡ m mod h` in the indicated range).

* `chainGrades_gradeOf`: the grades `p^{m-i}(g)` from the grade `g ≡ m` of a vertex of half-degree `m` are the grades
  `i mod N` of the corners, so they form a chain.
* `SeedMap.mapSum_coords`: when the colours are tuples of `n` coordinates (through an equivalence `σ`), and the
  matrix and the fields read the coordinates one at a time (by a matrix and fields depending on the coordinate), the
  colour sum of a seed map is the product over the coordinates of the colour sums.
* `SeedMap.mapSumIn`, `SeedMap.map_mapSumIn`: the colour sum over any commutative ring, carried by ring maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH
open scoped BigOperators

/-! ### The grades of a chain -/

/-- For `k < m`, applying the predecessor grade `k` times to the grade of `m` gives the grade of `m
    - k`. -/
theorem iterate_predGrade_gradeOf {N m : ℕ} (hN : 0 < N) :
    ∀ k, k < m → (predGrade N)^[k] (gradeOf N m) = gradeOf N (m - k)
  | 0, _ => rfl
  | k + 1, hk => by
      rw [Function.iterate_succ_apply', iterate_predGrade_gradeOf hN k (by omega),
        predGrade_gradeOf N (m - k) hN (by omega)]
      congr 1

/-- Every grade lies between `1` and `N`. -/
theorem gradeOf_range {N : ℕ} (hN : 0 < N) (r : ℕ) : 1 ≤ gradeOf N r ∧ gradeOf N r ≤ N := by
  have := Nat.mod_lt (r - 1) hN
  exact ⟨by simp [gradeOf], by simp only [gradeOf]; omega⟩

/-- **The grades of the chain of a vertex of half-degree `m`** (Theorem 42.1, test 1), from the grade `m mod N` of
its coupon: the grade of the corner `i` is `i mod N`. -/
theorem chainGrades_gradeOf {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) :
    ChainGrades N (fun i => (predGrade N)^[m - i] (gradeOf N m)) m := by
  have e : ∀ i, 1 ≤ i → i ≤ m → (predGrade N)^[m - i] (gradeOf N m) = gradeOf N i := fun i h1 h2 => by
    rw [iterate_predGrade_gradeOf hN (m - i) (by omega), show m - (m - i) = i by omega]
  refine ⟨?_, fun j hj hjm => ?_, fun j h1 h2 => ?_⟩
  · rw [e 1 le_rfl hm]
    simp [gradeOf]
  · rw [e j hj hjm.le, e (j + 1) (by omega) hjm, predGrade_gradeOf N (j + 1) hN (by omega), Nat.add_sub_cancel]
  · rw [e j h1 h2]
    exact gradeOf_range hN j

/-! ### The coordinates of the colours -/

/-- The list product of finite products is the finite product of the list products. -/
theorem list_prod_map_prod {α ι : Type} [Fintype ι] (f : ι → α → ℂ) : ∀ L : List α,
    (L.map fun a => ∏ i, f i a).prod = ∏ i, (L.map (f i)).prod
  | [] => by simp
  | a :: L => by simp only [List.map_cons, List.prod_cons, list_prod_map_prod f L, Finset.prod_mul_distrib]

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

/-- **The colour sum at colours of `n` coordinates** (Lemma 41.2, separating the sums over the `d`
coordinates): when the matrix and the fields read the coordinates of the colours one at a time, by a matrix `β i` and
fields `φ i` at the coordinate `i`, the colour sum of the seed map is the product over the coordinates of the colour
sums. -/
theorem mapSum_coords {q n Q : ℕ} (σ : (Fin n → Fin q) ≃ Fin Q) (β : Fin n → Matrix (Fin q) (Fin q) ℂ)
    (φ : Fin n → V → ℕ → ℂ) (x y : Fin n → Fin q) :
    SM.mapSum (Matrix.of fun a b => ∏ i, β i (σ.symm a i) (σ.symm b i))
        (fun v a => if h : a < Q then ∏ i, φ i v (σ.symm ⟨a, h⟩ i).val else 0) (σ x).val (σ y).val =
      ∏ i, SM.mapSum (β i) (φ i) (x i).val (y i).val := by
  -- the colourings of the vertices are tuples of colourings
  let e : (Fin n → V → Fin q) ≃ (V → Fin Q) := (Equiv.piComm fun (_ : Fin n) (_ : V) => Fin q).trans
    (Equiv.arrowCongr (Equiv.refl V) σ)
  have he : ∀ Y v, σ.symm (e Y v) = fun i => Y i v := fun Y v => by
    simp [e, Equiv.arrowCongr_apply, Equiv.piComm]
  have hc : ∀ (Y : Fin n → V → Fin q) (v : V) (z : Fin n → Fin q),
      ((e Y v).val = (σ z).val) ↔ ∀ i, (Y i v).val = (z i).val := by
    intro Y v z
    rw [← Fin.ext_iff, ← Equiv.symm_apply_eq, he Y v, funext_iff]
    exact forall_congr' fun i => Fin.ext_iff
  unfold mapSum
  rw [← Fintype.sum_equiv e (fun Y => _) _ fun Y => rfl, Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun Y => ?_
  have h₁ : (if (e Y SM.port₁).val = (σ x).val then (1 : ℂ) else 0) =
      ∏ i, if (Y i SM.port₁).val = (x i).val then (1 : ℂ) else 0 := by
    rw [Fintype.prod_boole]
    have := hc Y SM.port₁ x
    split_ifs <;> simp_all
  have h₂ : (if (e Y SM.port₂).val = (σ y).val then (1 : ℂ) else 0) =
      ∏ i, if (Y i SM.port₂).val = (y i).val then (1 : ℂ) else 0 := by
    rw [Fintype.prod_boole]
    have := hc Y SM.port₂ y
    split_ifs <;> simp_all
  have h₃ : (∏ v, (fun v a => if h : a < Q then ∏ i, φ i v (σ.symm ⟨a, h⟩ i).val else 0) v (e Y v).val) =
      ∏ i, ∏ v, φ i v (Y i v).val := by
    rw [Finset.prod_comm]
    refine Fintype.prod_congr _ _ fun v => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, he Y v]
  have h₄ : (SM.blacks.flatten.map fun d =>
      (Matrix.of fun a b => ∏ i, β i (σ.symm a i) (σ.symm b i)) (e Y (SM.lEnd d)) (e Y (SM.rEnd d))).prod =
      ∏ i, (SM.blacks.flatten.map fun d => β i (Y i (SM.lEnd d)) (Y i (SM.rEnd d))).prod := by
    rw [← list_prod_map_prod]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Matrix.of_apply, he]
  rw [h₁, h₂, h₃, h₄, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- **The colour sum of a seed map over a commutative ring**: the colour sum `mapSum` with the matrix and the fields
in any commutative ring. -/
def mapSumIn {R : Type*} [CommRing R] {q : ℕ} (B : Matrix (Fin q) (Fin q) R) (F : V → ℕ → R) (a b : ℕ) : R :=
  ∑ x : V → Fin q, (if (x SM.port₁).val = a then (1 : R) else 0) * (if (x SM.port₂).val = b then (1 : R) else 0) *
    (∏ v, F v (x v).val) * (SM.blacks.flatten.map fun d => B (x (SM.lEnd d)) (x (SM.rEnd d))).prod

/-- The two forms `mapSum` and `mapSumIn` of the map sum agree. -/
theorem mapSum_eq_mapSumIn {q : ℕ} (B : Matrix (Fin q) (Fin q) ℂ) (F : V → ℕ → ℂ) (a b : ℕ) :
    SM.mapSum B F a b = SM.mapSumIn B F a b := rfl

/-- **Ring maps carry colour sums.** -/
theorem map_mapSumIn {R S : Type*} [CommRing R] [CommRing S] {G : Type*} [FunLike G R S] [RingHomClass G R S] (f : G)
    {q : ℕ} (B : Matrix (Fin q) (Fin q) R) (F : V → ℕ → R) (a b : ℕ) :
    f (SM.mapSumIn B F a b) = SM.mapSumIn (B.map f) (fun v u => f (F v u)) a b := by
  unfold mapSumIn
  simp only [map_sum, map_mul, map_prod, map_list_prod, List.map_map, apply_ite f, map_one, map_zero,
    Matrix.map_apply, Function.comp_def]

end SeedMap

end SymPlGH.Decision.Even.Open
