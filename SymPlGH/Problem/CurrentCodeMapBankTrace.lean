module

public import SymPlGH.Problem.Marked.MarkedRectangularPartialTrace
public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut
public import SymPlGH.Core.Matrix.MatrixHostCentralizer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Planar partial traces of supported maps

A supported map at zero currents whose input and output words both end with the same word `C`, read
in the same isometric chart, closes over `C` into a supported map on the remaining words: the last
input and the last output ports are adjacent across the cyclic cut, so closing them keeps every other
port in place (`currentCodeMapBank_traceLast`, from the installed planar closure
`exists_neutralTraceLastWord`; the isometry of the chart of `C` contracts the closed coordinates to
their identity).

When both words begin with `C`, the half turn (`currentCodeMapBank_dualTranspose`) moves `C` to the
end of both reversed words in the conjugate charts, the trailing closure removes it, and the half turn
back restores the original words and charts: the leading closure is the partial trace over the first
factor (`currentCodeMapBank_traceFirst`).

These are the closures of the strand `C` between adjacent ends of Lemma 15.16.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => P.field.complexEmbedding

theorem productChart_append {n m : ℕ} {X Y : Type}
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- The closed coordinates of an isometric chart contract to the identity. -/
theorem sum_chart_mul_star {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (C : Matrix (Fin n → Colour) K ℂ) (iso : Cᴴ * C = 1) (k k' : K) :
    ∑ z, C z k * star (C z k') = if k' = k then 1 else 0 := by
  have h := congrFun (congrFun iso k') k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun z _ => by rw [Matrix.conjTranspose_apply, mul_comm]

/-- The trailing closure of a sandwich in product charts: summing the diagonal of the trailing
coordinates contracts the isometric chart and leaves the partial trace in the retained charts. -/
theorem sum_trailing_sandwich {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (C : Matrix (Fin n → Colour) K ℂ) (iso : Cᴴ * C = 1) (M : Matrix (J × K) (I × K) ℂ)
    (y : Fin b → Colour) (x : Fin a → Colour) :
    ∑ z : Fin n → Colour,
        (orderedProductChart B C * M * (orderedProductChart A C)ᴴ) (Fin.append y z) (Fin.append x z) =
      (B * (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) * Aᴴ) y x := by
  have slice : ∀ z : Fin n → Colour,
      (orderedProductChart B C * M * (orderedProductChart A C)ᴴ) (Fin.append y z) (Fin.append x z) =
        ∑ q : I × K, ∑ p : J × K, (B y p.1 * M p q * star (A x q.1)) * (C z p.2 * star (C z q.2)) := by
    intro z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [productChart_append, productChart_append, star_mul']
    ring
  simp only [slice]
  rw [Finset.sum_comm]
  have inner : ∀ q : I × K, ∑ z : Fin n → Colour, ∑ p : J × K,
      (B y p.1 * M p q * star (A x q.1)) * (C z p.2 * star (C z q.2)) =
        ∑ j, B y j * M (j, q.2) q * star (A x q.1) := by
    intro q
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_chart_mul_star C iso]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp only [inner]
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]

/-- **The trailing planar trace of a supported map**: a supported map at zero currents from `u C` to
`v C`, read in product charts with the same isometric chart of `C` on both sides, closes over `C`
into a supported map from `u` to `v` with the same field multiplier. -/
theorem currentCodeMapBank_traceLast {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (J × K) (I × K) ℂ}
    (actual : M ∈ R.currentCodeMapBank (Fin.append u probe) (Fin.append v probe) 0 0
      (orderedProductChart A C) (orderedProductChart B C)) :
    (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) ∈ R.currentCodeMapBank u v 0 0 A B := by
  obtain ⟨G, s, live, table⟩ := actual
  obtain ⟨H, trace⟩ := G.exists_neutralTraceLastWord probe
  refine ⟨H, s, live, ?_⟩
  ext y x
  rw [Matrix.map_apply, trace, map_sum, Matrix.smul_apply, smul_eq_mul,
    ← sum_trailing_sandwich A B C iso M y x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e := congrFun (congrFun table (Fin.append y z)) (Fin.append x z)
  rwa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e

theorem rev_cast_comm {n m : ℕ} (h : n = m) (i : Fin n) :
    (Fin.cast h i).rev = Fin.cast h i.rev := by
  subst h
  rfl

private theorem append_rev_cast {S : Type} {n m : ℕ} (x : Fin n → S) (y : Fin m → S) :
    (Fin.append x y ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm m n) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

private theorem reverse_reverse {S : Type} {n : ℕ} (x : Fin n → S) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

theorem dualChart_dualChart {n : ℕ} {X : Type} (A : Matrix (Fin n → Colour) X ℂ) :
    reverseDualProbeChart (reverseDualProbeChart A) = A := by
  ext pins i
  change star (star (A ((pins ∘ Fin.rev) ∘ Fin.rev) i)) = A pins i
  rw [star_star, reverse_reverse]

/-- The half turn of a product chart is the product of the half turns in the opposite order. -/
theorem dualChart_product {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Colour) X ℂ)
    (B : Matrix (Fin m → Colour) Y ℂ) :
    (reverseDualProbeChart (orderedProductChart A B)).submatrix
        (fun pins => pins ∘ Fin.cast (Nat.add_comm m n).symm) (Equiv.prodComm Y X) =
      orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) := by
  ext pins ⟨j, i⟩
  obtain ⟨⟨y, x⟩, rfl⟩ := (Fin.appendEquiv m n).surjective pins
  change star (orderedProductChart A B ((Fin.append y x ∘ Fin.cast (Nat.add_comm m n).symm) ∘ Fin.rev) (i, j)) =
    orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) (Fin.append y x) (j, i)
  have order : (Fin.append y x ∘ Fin.cast (Nat.add_comm m n).symm) ∘ Fin.rev =
      Fin.append (x ∘ Fin.rev) (y ∘ Fin.rev) := by
    rw [← append_rev_cast y x]
    funext k
    simp only [Function.comp_apply, rev_cast_comm]
  rw [order, productChart_append, productChart_append, star_mul']
  change star (A (x ∘ Fin.rev) i) * star (B (y ∘ Fin.rev) j) =
    star (B (y ∘ Fin.rev) j) * star (A (x ∘ Fin.rev) i)
  exact mul_comm _ _

theorem negRev_zero {n : ℕ} :
    (fun i : Fin n => -(0 : Fin n → R.PortCurrent) i.rev) = 0 := by
  funext i
  exact neg_zero

/-- **The leading planar trace of a supported map**: a supported map at zero currents from `C u` to
`C v`, read in product charts with the same isometric chart of `C` on both sides, closes over `C`
into a supported map from `u` to `v`, its partial trace over the first factor. -/
theorem currentCodeMapBank_traceFirst {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (K × J) (K × I) ℂ}
    (actual : M ∈ R.currentCodeMapBank (Fin.append probe u) (Fin.append probe v) 0 0
      (orderedProductChart C A) (orderedProductChart C B)) :
    traceFirstFactor M ∈ R.currentCodeMapBank u v 0 0 A B := by
  have turned := R.currentCodeMapBank_dualTranspose actual
  simp only [negRev_zero R] at turned
  have moved := R.currentCodeMapBank_recastCuts (p' := 0) (q' := 0) turned (Nat.add_comm b n)
    (Nat.add_comm a n) (append_rev_cast probe v) (append_rev_cast probe u) rfl rfl (Equiv.prodComm J K)
    (Equiv.prodComm I K) (dualChart_product C B) (dualChart_product C A)
  have closed := R.currentCodeMapBank_traceLast (reverseDualProbeChart_isometry C iso) moved
  have back := R.currentCodeMapBank_dualTranspose closed
  simp only [negRev_zero R] at back
  rw [reverse_reverse, reverse_reverse, dualChart_dualChart, dualChart_dualChart] at back
  have same : (Matrix.of fun y x => ∑ k, ((Mᵀ).submatrix (Equiv.prodComm I K) (Equiv.prodComm J K)) (y, k) (x, k))ᵀ =
      traceFirstFactor M := by
    ext y x
    rfl
  rwa [same] at back

end SymPlGH.TwoSorted.ResiduePalette
