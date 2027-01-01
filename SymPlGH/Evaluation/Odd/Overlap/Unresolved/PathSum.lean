module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Sums along a path of bounded matrices

See Lemma 10.8.

For functions `f_i : ℕ → ℕ → K` read as matrices between the spin bases of consecutive letters of a
word, the sum over the valid intermediate letters of `f_0(a, y_1) f_1(y_1, y_2) ⋯ f_m(y_m, b)`
(`pathSum`) is the entry `(a, b)` of the product of the matrices padded by zeros to one size `n`
(`pathSum_eq_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open scoped BigOperators

variable {S : SiteAlphabet} {K : Type} [CommRing K]

/-- The sum along a path: `fs = [f_0, …, f_m]`, intermediate letters of the types `ts`. -/
def pathSum : List (ℕ → ℕ → K) → List (Fin S.types) → ℕ → ℕ → K
  | [f], [], a, b => f a b
  | f :: fs, t :: ts, a, b => ∑ c ∈ Finset.range (S.spin t), f a c * pathSum fs ts c b
  | _, _, _, _ => 0

/-- A function read as a matrix of size `n`, zero outside the bounds `r × c`. -/
def padMatrix (n r c : ℕ) (f : ℕ → ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val < r ∧ j.val < c then f i j else 0

/-- The padded matrices of a path from a letter bound `r` through the types `ts` to the bound
`last`. -/
def padPath (n : ℕ) : ℕ → List (ℕ → ℕ → K) → List (Fin S.types) → ℕ → List (Matrix (Fin n) (Fin n) K)
  | r, [f], [], last => [padMatrix n r last f]
  | r, f :: fs, t :: ts, last => padMatrix n r (S.spin t) f :: padPath n (S.spin t) fs ts last
  | _, _, _, _ => []

/-- A sum along a path of bounded matrices is an entry of their product. -/
theorem pathSum_eq_prod (n : ℕ) : ∀ (fs : List (ℕ → ℕ → K)) (ts : List (Fin S.types)) (r last : ℕ),
    fs.length = ts.length + 1 → (∀ t ∈ ts, S.spin t ≤ n) →
    ∀ (a b : Fin n), a.val < r → b.val < last →
      pathSum (S := S) fs ts a b = (padPath n r fs ts last).prod a b
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | [f], [], r, last, _, _, a, b, ha, hb => by
    simp [pathSum, padPath, padMatrix, ha, hb]
  | [f], _ :: _, _, _, h, _, _, _, _, _ => by simp at h
  | f :: g :: fs, [], _, _, h, _, _, _, _, _ => by simp at h
  | f :: g :: fs, t :: ts, r, last, h, hn, a, b, ha, hb => by
    have ht := hn t (by simp)
    rw [pathSum, padPath, List.prod_cons, Matrix.mul_apply]
    have ih := pathSum_eq_prod n (g :: fs) ts (S.spin t) last (by simpa using h)
      (fun t' ht' => hn t' (List.mem_cons_of_mem _ ht'))
    have key : ∀ c : Fin n, padMatrix n r (S.spin t) f a c *
        (padPath n (S.spin t) (g :: fs) ts last).prod c b =
        if c.val < S.spin t then f a c * pathSum (S := S) (g :: fs) ts c b else 0 := by
      intro c
      by_cases hc : c.val < S.spin t
      · simp only [hc, ↓reduceIte]
        rw [ih c b hc hb]
        simp [padMatrix, ha, hc]
      · simp [padMatrix, hc]
    rw [Finset.sum_congr rfl fun c _ => key c,
      Fin.sum_univ_eq_sum_range (fun c => if c < S.spin t then f a c * pathSum (S := S) (g :: fs) ts c b
        else 0), ← Finset.sum_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- The product along a list of letters `z_0, …, z_m` of `f_i(z_i, z_{i+1})`. -/
def chainProd (fs : List (ℕ → ℕ → K)) (z : List ℕ) : K :=
  ∏ i ∈ Finset.range fs.length, (fs.getD i fun _ _ => 0) (z.getD i 0) (z.getD (i + 1) 0)

/-- The chain product of `f :: fs` at `a :: z` is `f a (z.getD 0 0)` times the chain product of
    `fs` at `z`. -/
theorem chainProd_cons (f : ℕ → ℕ → K) (fs : List (ℕ → ℕ → K)) (a : ℕ) (z : List ℕ) :
    chainProd (f :: fs) (a :: z) = f a (z.getD 0 0) * chainProd fs z := by
  unfold chainProd
  rw [List.length_cons, Finset.prod_range_succ']
  simp [mul_comm]

/-- A sum over assignments of `t :: ts` splits off the first letter. -/
theorem sum_validLists_cons {M : Type} [AddCommMonoid M] (t : Fin S.types) (ts : List (Fin S.types))
    (F : List ℕ → M) :
    ∑ y ∈ Factor.validLists (t :: ts), F y =
      ∑ c ∈ Finset.range (S.spin t), ∑ y ∈ Factor.validLists ts, F (c :: y) := by
  have hv : Factor.validLists (t :: ts) =
      (Finset.range (S.spin t) ×ˢ Factor.validLists ts).image fun p => p.1 :: p.2 := rfl
  rw [← Finset.sum_product', hv, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2)]

/-- **The path sum expanded.** -/
theorem pathSum_eq_sum : ∀ (fs : List (ℕ → ℕ → K)) (ts : List (Fin S.types)) (a b : ℕ),
    fs.length = ts.length + 1 →
      pathSum (S := S) fs ts a b = ∑ y ∈ Factor.validLists ts, chainProd fs (a :: y ++ [b])
  | [], _, _, _, h => by simp at h
  | [f], [], a, b, _ => by
    simp [pathSum, Factor.validLists, blockMarginal.validLists, chainProd]
  | [f], _ :: _, _, _, h => by simp at h
  | f :: g :: fs, [], _, _, h => by simp at h
  | f :: g :: fs, t :: ts, a, b, h => by
    rw [pathSum, sum_validLists_cons]
    apply Finset.sum_congr rfl
    intro c _
    rw [pathSum_eq_sum (g :: fs) ts c b (by simpa using h), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [List.cons_append, List.cons_append, chainProd_cons f (g :: fs) a]
    simp

end SymPlGH.Evaluation.Odd.Overlap
