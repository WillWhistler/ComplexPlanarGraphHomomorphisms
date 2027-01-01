module

public import SymPlGH.Core.PositiveMomentExtrapolation
public import Mathlib.Basic.Real.Basic

/-!
# Row multiplicities from fixed-boundary power sums

Finite moment inversion supplies the number of occurrences of each
value in a row, including zero because the rows have the same length.
Squares preserve the level counts of nonnegative rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped BigOperators Classical

variable {I K : Type*} [Fintype I] [Field K] [CharZero K]

/-- Equal positive power sums of two rows of equal length determine
their multiplicities at each field value. -/
theorem rowValueCard_eq_of_positiveMoments (a b : I → K)
    (moments : ∀ k : ℕ, 0 < k → ∑ i, a i ^ k = ∑ i, b i ^ k) (z : K) :
    Nat.card {i // a i = z} = Nat.card {i // b i = z} := by
  let number := Fintype.equivFin I
  let ar := a ∘ number.symm
  let br := b ∘ number.symm
  let nodes := insert z (Finset.univ.image ar ∪ Finset.univ.image br)
  have coverA (i : Fin (Fintype.card I)) : ar i ∈ nodes :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem ar (Finset.mem_univ i)))
  have coverB (i : Fin (Fintype.card I)) : br i ∈ nodes :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem br (Finset.mem_univ i)))
  let c := aggregatedPowerCoefficient ar (fun _ => 1)
  let d := aggregatedPowerCoefficient br (fun _ => 1)
  have sample (k : ℕ) : ∑ x ∈ nodes, c x * x ^ k = ∑ x ∈ nodes, d x * x ^ k := by
    rw [← indexedPowerSum_eq_aggregated_on ar (fun _ => 1) nodes coverA k,
      ← indexedPowerSum_eq_aggregated_on br (fun _ => 1) nodes coverB k]
    simp only [one_mul]
    rw [← Fintype.sum_equiv number (fun i => a i ^ k) _ (fun i => by simp [ar]),
      ← Fintype.sum_equiv number (fun i => b i ^ k) _ (fun i => by simp [br])]
    cases k with
    | zero => simp only [pow_zero]
    | succ k => exact moments (k+1) (Nat.succ_pos k)
  have reading : (fun k : Fin nodes.card => ∑ x ∈ nodes, c x * x ^ k.val) =
      (fun k : Fin nodes.card => ∑ x ∈ nodes, d x * x ^ k.val) := funext (fun k => sample k.val)
  have hA := recover_coefficients_of_finitePowerMoments nodes c
  have hB := recover_coefficients_of_finitePowerMoments nodes d
  dsimp only at hA hB
  rw [reading] at hA
  have eq := congrFun (hA.symm.trans hB) (nodes.equivFin ⟨z, Finset.mem_insert_self _ _⟩)
  simp only [Equiv.symm_apply_apply] at eq
  have cards : ((Finset.univ.filter fun i => ar i = z).card : K) =
      ((Finset.univ.filter fun i => br i = z).card : K) := by
    simpa only [c, d, aggregatedPowerCoefficient, Finset.sum_const, nsmul_one] using eq
  have eA : {i // a i = z} ≃ {i // ar i = z} :=
    Equiv.subtypeEquiv number (fun i => by simp [ar])
  have eB : {i // b i = z} ≃ {i // br i = z} :=
    Equiv.subtypeEquiv number (fun i => by simp [br])
  rw [Nat.card_congr eA, Nat.card_congr eB, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact Nat.cast_injective cards

/-- A square moment determines a level count in the original
nonnegative table at any nonnegative level. -/
theorem rowValueCard_eq_of_evenMoments (a b : I → ℝ)
    (aNonneg : ∀ i, 0 ≤ a i) (bNonneg : ∀ i, 0 ≤ b i)
    (moments : ∀ k : ℕ, 0 < k → ∑ i, (a i^2)^k = ∑ i, (b i^2)^k)
    (z : ℝ) (zNonneg : 0 ≤ z) :
    Nat.card {i // a i = z} = Nat.card {i // b i = z} := by
  have same (x : ℝ) (hx : 0 ≤ x) : x = z ↔ x^2 = z^2 := by
    constructor
    · rintro rfl
      rfl
    · intro eq
      nlinarith
  let left : {i // a i = z} ≃ {i // (a i)^2 = z^2} :=
    Equiv.subtypeEquiv (Equiv.refl I) (fun i => same (a i) (aNonneg i))
  let right : {i // b i = z} ≃ {i // (b i)^2 = z^2} :=
    Equiv.subtypeEquiv (Equiv.refl I) (fun i => same (b i) (bNonneg i))
  exact (Nat.card_congr left).trans ((rowValueCard_eq_of_positiveMoments _ _ moments (z^2)).trans
    (Nat.card_congr right).symm)

/-- In a fixed finite carrier the equal zero counts give equal
numbers of occupied entries in the two rows. -/
theorem rowSupportCard_eq_of_evenMoments (a b : I → ℝ)
    (aNonneg : ∀ i, 0 ≤ a i) (bNonneg : ∀ i, 0 ≤ b i)
    (moments : ∀ k : ℕ, 0 < k → ∑ i, (a i^2)^k = ∑ i, (b i^2)^k) :
    Nat.card {i // a i ≠ 0} = Nat.card {i // b i ≠ 0} := by
  have h := rowValueCard_eq_of_evenMoments a b aNonneg bNonneg moments 0 le_rfl
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h ⊢
  have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => a i = 0)
  have hb := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => b i = 0)
  simp only [ne_eq] at h ha hb ⊢
  omega

end SymPlGH.TwoSorted
