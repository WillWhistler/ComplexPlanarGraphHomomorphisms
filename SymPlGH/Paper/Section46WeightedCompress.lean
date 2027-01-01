module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.WellFounded

/-!
# A common word of minimal rank and invertible restrictions

Minimize the sum of the ranks of the word products. Appending letters cannot
increase any rank, so every extension of a minimizing word has the same rank
in each component. In particular we can arrange a nonempty word with all
letter counts divisible by eight. If its product is `P`, then `P Aᵢ P P`
has rank `rank P` and factors through the restriction of `P Aᵢ P` to the
image of `P`. Thus this restriction has full rank, including on the zero space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix

variable {ι : Type} [Fintype ι]

/-- A basis of the image gives the inclusion `J`, its left inverse `D`,
and a lift of each basis vector through `P`. -/
private theorem image_coordinates [DecidableEq ι] (P : Matrix ι ι ℂ) :
    ∃ (n : ℕ) (J : Matrix ι (Fin n) ℂ) (D : Matrix (Fin n) ι ℂ),
      n = P.rank ∧ D * J = 1 ∧ J * D * P = P ∧
        ∃ Q : Matrix ι (Fin n) ℂ, P * Q = J := by
  let b := Pi.basisFun ℂ ι
  let L := Matrix.toLin b b P
  let U := LinearMap.range L
  let u := Module.finBasis ℂ U
  obtain ⟨d, hd⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨q, hq⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let J := LinearMap.toMatrix u b U.subtype
  let E := LinearMap.toMatrix b u L.rangeRestrict
  let D := LinearMap.toMatrix b u d
  let Q := LinearMap.toMatrix u b q
  have hP : J * E = P := by
    unfold J E
    rw [← LinearMap.toMatrix_comp]
    exact LinearMap.toMatrix_toLin b b P
  have hD : D * J = 1 := by
    unfold D J
    rw [← LinearMap.toMatrix_comp, hd, LinearMap.toMatrix_id]
  have hQ : E * Q = 1 := by
    unfold E Q
    rw [← LinearMap.toMatrix_comp, hq, LinearMap.toMatrix_id]
  refine ⟨_, J, D, (P.rank_eq_finrank_range_toLin b b).symm, hD, ?_, Q, ?_⟩
  · rw [← hP, ← Matrix.mul_assoc, Matrix.mul_assoc J D J, hD, Matrix.mul_one]
  · rw [← hP, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- The rank of the sandwich followed by `P` bounds the rank of its
restriction to the image of `P`. -/
private theorem restricted_sandwich_isUnit {n : ℕ} (P A : Matrix ι ι ℂ)
    (J : Matrix ι (Fin n) ℂ) (D : Matrix (Fin n) ι ℂ)
    (hP : J * D * P = P) (hr : n ≤ (P * A * P * P).rank) :
    IsUnit (D * (P * A * P) * J) := by
  let B := D * (P * A * P) * J
  have hf : J * B * (D * P) = P * A * P * P := by
    have hJ : J * B = P * A * P * J := by
      simp only [B, ← Matrix.mul_assoc, hP]
    rw [hJ, Matrix.mul_assoc _ J, ← Matrix.mul_assoc J D, hP]
  rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]
  refine le_antisymm (Matrix.rank_le_width B) (hr.trans ?_)
  rw [← hf]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem count_eight_copies {k : ℕ} (v : List (Fin k)) (i : Fin k) :
    (List.replicate 8 v).flatten.count i % 8 = 0 := by
  have h (n : ℕ) : (List.replicate n v).flatten.count i = n * v.count i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [h, Nat.mul_mod_right]

/-- For a finite family of matrix alphabets choose a single nonempty word
whose counts vanish modulo eight. In every component the sandwiches with
this word restrict to units on its image. -/
theorem exists_minimal_compression {h k : ℕ} (hk : 0 < k) (m : Fin h → Type)
    [∀ g, Fintype (m g)] [∀ g, DecidableEq (m g)]
    (A : ∀ g, Fin k → Matrix (m g) (m g) ℂ) :
    ∃ w₀ : List (Fin k), w₀ ≠ [] ∧ (∀ i, w₀.count i % 8 = 0) ∧
      ∀ g, let P := (w₀.map (A g)).prod
           ∃ (n : ℕ) (J : Matrix (m g) (Fin n) ℂ) (D : Matrix (Fin n) (m g) ℂ),
             D * J = 1 ∧ J * D * P = P ∧ (∃ Q : Matrix (m g) (Fin n) ℂ, P * Q = J) ∧
             ∀ i, IsUnit (D * (P * A g i * P) * J) := by
  let r (w : List (Fin k)) (g : Fin h) := (w.map (A g)).prod.rank
  let total (w : List (Fin k)) := ∑ g, r w g
  let u := Function.argmin total
  have same (v : List (Fin k)) (g : Fin h) : r (u ++ v) g = r u g := by
    have le : ∀ j ∈ Finset.univ, r (u ++ v) j ≤ r u j := by
      intro j _
      unfold r
      rw [List.map_append, List.prod_append]
      exact Matrix.rank_mul_le_left _ _
    have eq : total (u ++ v) = total u :=
      le_antisymm (Finset.sum_le_sum le) (Function.argmin_le total _)
    exact (Finset.sum_eq_sum_iff_of_le le).mp eq g (Finset.mem_univ _)
  let v := u ++ [⟨0, hk⟩]
  let w₀ := (List.replicate 8 v).flatten
  have hw : w₀ = u ++ ([⟨0, hk⟩] ++ (List.replicate 7 v).flatten) := by
    unfold w₀
    rw [List.replicate_succ, List.flatten_cons, show v = u ++ [⟨0, hk⟩] from rfl,
      List.append_assoc]
  refine ⟨w₀, by rw [hw]; simp, count_eight_copies v, ?_⟩
  intro g
  let P := (w₀.map (A g)).prod
  obtain ⟨n, J, D, hn, hD, hP, hQ⟩ := image_coordinates P
  refine ⟨n, J, D, hD, hP, hQ, fun i => restricted_sandwich_isUnit P (A g i) J D hP ?_⟩
  have he : r (w₀ ++ [i] ++ w₀ ++ w₀) g = r w₀ g := by
    rw [hw]
    simp only [List.append_assoc, same]
  simp only [r, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one] at he
  exact (hn.trans he.symm).le

end SymPlGH.Paper.MatchgateCycles.Weighted
