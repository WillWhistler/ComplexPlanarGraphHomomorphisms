module

public import SymPlGH.Problem.CurrentCodeMapBankTrace
public import SymPlGH.Problem.Marked.MarkedChargedTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Planar partial traces of supported maps at any currents

Lemma 15.16 (closing it joins adjacent ends), with the closed strand a
word of charged letters, as for the padded words `Z_T = M T H` of Lemma 15.16.

A supported map whose input and output words both end with the same word `C`, carrying the same currents at the
input and at the output, read in the same isometric chart of `C` on both sides, closes over `C` into a supported map
on the remaining words with the same field multiplier (`currentCodeMapBank_traceLastCharged`, from the planar closure
`MarkedRectangularOperator.exists_chargedTraceLastWord` of a trailing word carrying equal currents). When both words
begin with `C`, the half turn (`currentCodeMapBank_dualTranspose`) moves `C` to the end of both reversed words with
the negated reversed currents, the trailing closure removes it, and the half turn back restores the words, the
currents and the charts: the leading closure is the partial trace over the first factor
(`currentCodeMapBank_traceFirstCharged`). At zero currents these are `currentCodeMapBank_traceLast` and
`currentCodeMapBank_traceFirst`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "Colour" => Fin l ⊕ Fin r

private theorem chargedProductChart_append {n m : ℕ} {X Y : Type}
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

private theorem chargedSum_chart_mul_star {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (C : Matrix (Fin n → Colour) K ℂ) (iso : Cᴴ * C = 1) (k k' : K) :
    ∑ z, C z k * star (C z k') = if k' = k then 1 else 0 := by
  have h := congrFun (congrFun iso k') k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun z _ => by rw [Matrix.conjTranspose_apply, mul_comm]

private theorem chargedSum_trailing_sandwich {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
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
    rw [chargedProductChart_append, chargedProductChart_append, star_mul']
    ring
  simp only [slice]
  rw [Finset.sum_comm]
  have inner : ∀ q : I × K, ∑ z : Fin n → Colour, ∑ p : J × K,
      (B y p.1 * M p q * star (A x q.1)) * (C z p.2 * star (C z q.2)) =
        ∑ j, B y j * M (j, q.2) q * star (A x q.1) := by
    intro q
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, chargedSum_chart_mul_star C iso]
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

/-- **The trailing planar trace of a supported map at any currents**: a supported map from `u C` to `v C`, the word
`C` carrying the same currents `c` at the input and at the output, read in product charts with the same isometric chart
of `C` on both sides, closes over `C` into a supported map from `u` to `v` with the same field multiplier. -/
theorem currentCodeMapBank_traceLastCharged {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {c : Fin n → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (J × K) (I × K) ℂ}
    (actual : M ∈ R.currentCodeMapBank (Fin.append u probe) (Fin.append v probe) (Fin.append p c)
      (Fin.append q c) (orderedProductChart A C) (orderedProductChart B C)) :
    (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, live, table⟩ := actual
  obtain ⟨H, trace⟩ := G.exists_chargedTraceLastWord probe c
  refine ⟨H, s, live, ?_⟩
  ext y x
  rw [Matrix.map_apply, trace, map_sum, Matrix.smul_apply, smul_eq_mul,
    ← chargedSum_trailing_sandwich A B C iso M y x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e := congrFun (congrFun table (Fin.append y z)) (Fin.append x z)
  rwa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e

private theorem chargedRev_cast_comm {n m : ℕ} (h : n = m) (i : Fin n) :
    (Fin.cast h i).rev = Fin.cast h i.rev := by
  subst h
  rfl

private theorem chargedAppend_rev_cast {S : Type} {n m : ℕ} (x : Fin n → S) (y : Fin m → S) :
    (Fin.append x y ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm m n) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- The negated reversed currents of a concatenation, reordered. -/
private theorem negRev_append_cast {n m : ℕ} (x : Fin n → R.PortCurrent) (y : Fin m → R.PortCurrent) :
    (fun i => -(Fin.append x y) i.rev) ∘ Fin.cast (Nat.add_comm m n) =
      Fin.append (fun i => -y i.rev) (fun i => -x i.rev) := by
  have h := chargedAppend_rev_cast x y
  funext i
  have hi := congrFun h i
  simp only [Function.comp_apply] at hi ⊢
  rw [hi]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

private theorem chargedReverse_reverse {S : Type} {n : ℕ} (x : Fin n → S) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

private theorem chargedDualChart_dualChart {n : ℕ} {X : Type} (A : Matrix (Fin n → Colour) X ℂ) :
    reverseDualProbeChart (reverseDualProbeChart A) = A := by
  ext pins i
  change star (star (A ((pins ∘ Fin.rev) ∘ Fin.rev) i)) = A pins i
  rw [star_star, chargedReverse_reverse]

private theorem chargedDualChart_product {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Colour) X ℂ)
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
    rw [← chargedAppend_rev_cast y x]
    funext k
    simp only [Function.comp_apply, chargedRev_cast_comm]
  rw [order, chargedProductChart_append, chargedProductChart_append, star_mul']
  change star (A (x ∘ Fin.rev) i) * star (B (y ∘ Fin.rev) j) =
    star (B (y ∘ Fin.rev) j) * star (A (x ∘ Fin.rev) i)
  exact mul_comm _ _

/-- **The leading planar trace of a supported map at any currents**: a supported map from `C u` to `C v`, the word
`C` carrying the same currents `c` at the input and at the output, read in product charts with the same isometric chart
of `C` on both sides, closes over `C` into a supported map from `u` to `v`, its partial trace over the first factor. -/
theorem currentCodeMapBank_traceFirstCharged {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {c : Fin n → R.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {C : Matrix (Fin n → Colour) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (K × J) (K × I) ℂ}
    (actual : M ∈ R.currentCodeMapBank (Fin.append probe u) (Fin.append probe v) (Fin.append c p)
      (Fin.append c q) (orderedProductChart C A) (orderedProductChart C B)) :
    traceFirstFactor M ∈ R.currentCodeMapBank u v p q A B := by
  have turned := R.currentCodeMapBank_dualTranspose actual
  have moved := R.currentCodeMapBank_recastCuts turned (Nat.add_comm b n)
    (Nat.add_comm a n) (chargedAppend_rev_cast probe v) (chargedAppend_rev_cast probe u)
    (negRev_append_cast R c q) (negRev_append_cast R c p) (Equiv.prodComm J K)
    (Equiv.prodComm I K) (chargedDualChart_product C B) (chargedDualChart_product C A)
  have closed := R.currentCodeMapBank_traceLastCharged (reverseDualProbeChart_isometry C iso) moved
  have back := R.currentCodeMapBank_dualTranspose closed
  rw [chargedReverse_reverse, chargedReverse_reverse, chargedDualChart_dualChart, chargedDualChart_dualChart] at back
  simp only [neg_neg, Fin.rev_rev] at back
  have same : (Matrix.of fun y x => ∑ k, ((Mᵀ).submatrix (Equiv.prodComm I K) (Equiv.prodComm J K)) (y, k) (x, k))ᵀ =
      traceFirstFactor M := by
    ext y x
    rfl
  rwa [same] at back

end SymPlGH.TwoSorted.ResiduePalette
