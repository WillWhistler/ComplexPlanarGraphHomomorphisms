module

public import SymPlGH.Paper.Section46WeightedSwapWord

/-!
# Doubled Clifford generators and the subset action

The two signs in a pair of tensor factors cancel, so the doubled generators
commute. Left multiplication by one of them toggles its index in a subset.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted.Swap

open Matrix Finset Clifford
open scoped Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
  {γ : K → Matrix I I ℂ}

/-- The doubled generator. -/
def doubleGen (γ : K → Matrix I I ℂ) (i : K) : Matrix (I × I) (I × I) ℂ :=
  γ i ⊗ₖ γ i

/-- The same Clifford monomial on both factors. -/
def doubleWord (γ : K → Matrix I I ℂ) (s : Finset K) : Matrix (I × I) (I × I) ℂ :=
  word γ s ⊗ₖ word γ s

theorem doubleGen_commute (h : IsClifford γ) (i j : K) :
    Commute (doubleGen γ i) (doubleGen γ j) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  change (γ i ⊗ₖ γ i) * (γ j ⊗ₖ γ j) = (γ j ⊗ₖ γ j) * (γ i ⊗ₖ γ i)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, gen_anticomm h hij]
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, neg_mul_neg]

theorem doubleGen_sq (h : IsClifford γ) (i : K) :
    doubleGen γ i * doubleGen γ i = 1 := by
  rw [doubleGen, ← Matrix.mul_kronecker_mul, gen_sq h, Matrix.one_kronecker_one]

omit [DecidableEq K] in
private theorem tensor_prod (γ : K → Matrix I I ℂ) (l : List K) :
    (l.map γ).prod ⊗ₖ (l.map γ).prod = (l.map (doubleGen γ)).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_kronecker_one]
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_kronecker_mul, ih, doubleGen]

theorem doubleWord_insert (h : IsClifford γ) {i : K} {s : Finset K} (hi : i ∉ s) :
    doubleWord γ (insert i s) = doubleGen γ i * doubleWord γ s := by
  have hp := (Finset.toList_insert hi).map (doubleGen γ)
  have hc : ((insert i s).toList.map (doubleGen γ)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    exact (insert i s).nodup_toList.imp (fun {a b} _ => doubleGen_commute h a b)
  simp only [doubleWord, word, tensor_prod, hp.prod_eq' hc, List.map_cons, List.prod_cons]

/-- Toggle one element of a subset. -/
def toggle (i : K) (s : Finset K) : Finset K :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_involutive (i : K) : Function.Involutive (toggle i) := by
  intro s
  by_cases hi : i ∈ s
  · simp [toggle, hi, Finset.insert_erase hi]
  · simp [toggle, hi]

theorem doubleGen_mul_doubleWord (h : IsClifford γ) (i : K) (s : Finset K) :
    doubleGen γ i * doubleWord γ s = doubleWord γ (toggle i s) := by
  by_cases hi : i ∈ s
  · have hs := doubleWord_insert (γ := γ) h (Finset.notMem_erase i s)
    rw [Finset.insert_erase hi] at hs
    rw [toggle, ite_eq_left hi, hs, ← mul_assoc, doubleGen_sq h, one_mul]
  · rw [toggle, ite_eq_right hi, doubleWord_insert h hi]

end SymPlGH.Paper.MatchgateCycles.Weighted.Swap
