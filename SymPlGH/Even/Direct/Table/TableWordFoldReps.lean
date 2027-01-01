module

public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Even.Direct.Table.TableWordFolds

/-!
# The folds of the list-1 table coupons represent their entry functions

See Section 14. The transport fold represents (`MapRep`) the explicit recursion of its
entries, given that every letter transport represents its entries. Hence the value of the fold at a
concatenation is the contraction of the values at the two parts (`transportEntry_append`), and at one letter
it is the value of the letter coupon (`transportEntry_single`).

* `lsum_cons`, `lsum_ite`, `lsum_ite'`: sums over the coordinates of a word.
* `mapRep_transportFold`, `mapRep_stripFold`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- Summing over the indices of a word headed by `a` sums over the first index first. -/
theorem lsum_cons (a : Fin n) (w : List (Fin n)) (H : List ℕ → K) :
    lsum dim (a :: w) H = ∑ i : Fin (dim a), lsum dim w (fun m => H (i.val :: m)) := by
  unfold lsum
  exact Fintype.sum_prod_type _

/-- Summing a function supported at an index list gives its value there. -/
theorem lsum_ite (w : List (Fin n)) (y : WordIdx dim w) (f : List ℕ → K) :
    lsum dim w (fun m => if idxList dim w y = m then f m else 0) = f (idxList dim w y) := by
  rw [← lsum_delta_left w y f]
  congr 1
  funext m
  split_ifs <;> simp

/-- Summing a function supported at an index list gives its value there. -/
theorem lsum_ite' (w : List (Fin n)) (y : WordIdx dim w) (f : List ℕ → K) :
    lsum dim w (fun m => if m = idxList dim w y then f m else 0) = f (idxList dim w y) := by
  rw [← lsum_ite w y f]
  congr 1
  funext m
  simp only [eq_comm]

variable {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- **The transport fold represents its entries** (Section 14): if every letter transport represents `leafE`, the
fold through `X` represents `transportEntry`. -/
theorem mapRep_transportFold (leafE : Letter → ℕ → List ℕ → List ℕ → K)
    (leaf : ∀ x M, MapRep dim mat (transportLeaf lo cl tr tp tin tout x M) (leafE x M)) :
    ∀ (X : Word) (M : ℕ), MapRep dim mat (transportFold lo cl tr tp tin tout X M)
      (transportEntry cl tr dim leafE X M)
  | [], M => mapRep_id (S := S) (dim := dim) (mat := mat) [cl M]
  | x :: X, M => by
      have h₁ := mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo x])
        (mapRep_transportFold leafE leaf X M)
      have h₂ := mapRep_tensor (leaf x (trW tr X M)) (mapRep_id (S := S) (dim := dim) (mat := mat) (X.map lo))
      have step := mapRep_comp h₁ h₂
      refine step.congr fun yo yi => ?_
      rcases yo with ⟨nn, a', yo⟩
      rcases yi with ⟨a, yi⟩
      have e₁ : idxList dim ([cl (tr x (trW tr X M)), lo x] ++ X.map lo) (nn, a', yo) =
          nn.val :: a'.val :: idxList dim (X.map lo) yo := rfl
      have e₂ : idxList dim ([lo x] ++ (X.map lo ++ [cl M])) (a, yi) =
          a.val :: idxList dim (X.map lo ++ [cl M]) yi := rfl
      have e₃ : [lo x] ++ cl (trW tr X M) :: X.map lo = lo x :: cl (trW tr X M) :: X.map lo := rfl
      simp only [List.length_cons, List.length_nil, transportEntry, e₁, e₂, e₃, lsum_cons]
      simp only [zero_add, Nat.reduceAdd, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      simp only [Fin.val_inj]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, lsum_ite]
      · intro b _ hb
        simp only [hb, ↓reduceIte]
        unfold lsum
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h

section StripRep

variable {S : CouponSignature n} (r : Fin n) (lo : Letter → Fin n) (rp : Letter → Fin S.coupons)
  (hin : ∀ x, S.input (rp x) = [r, lo x]) (hout : ∀ x, S.output (rp x) = [lo x, r])
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

end StripRep

end SymPlGH.Record.Direct
