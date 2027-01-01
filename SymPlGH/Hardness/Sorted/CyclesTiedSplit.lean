module

public import SymPlGH.Hardness.Sorted.CyclesTied
public import SymPlGH.Hardness.Sorted.CyclesRealize

/-!
# Tied edges as series compositions of zero-free tied edges

See Theorem 27.1. The series composition of two tied edges, summing the
middle colour, is `2^e` times the tied edge of the pointwise product of
their weights (`tiedEdge_series`). Every pair of eigenvalues factors as a
product of two pairs whose tied tables have no zero entry, with factors in
the same subfield (`exists_zeroFree_pair`), so every tied edge, projections
and the zero binary included, is `2^{-e}` times the series composition of
two tied edges with zero-free tied tables and weights in the same field
(`exists_tiedEdge_split`, `baseTied_split`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted
open scoped BigOperators

variable {e : ℕ} {G : Type}

/-- **Series composition of tied tables**: a product over the bits of the
two-by-two products. -/
theorem tiedBinaryWeight_series (group : Fin e → G) (a b : G × Bool → ℂ) (x y : Cube e) :
    ∑ z : Cube e, tiedBinaryWeight group a x z * tiedBinaryWeight group b z y =
      ∏ i, ∑ t : Bool, a (group i, decide (x i = t)) * b (group i, decide (t = y i)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [tiedBinaryWeight, ← Finset.prod_mul_distrib]

/-- **Series composition of tied edges** multiplies the weights. -/
theorem tiedEdge_series (group : Fin e → G) (u v : G → Bool → ℂ) (x y : Cube e) :
    ∑ z : Cube e, tiedEdge group u x z * tiedEdge group v z y =
      2 ^ e * tiedEdge group (fun g t => u g t * v g t) x y := by
  simp only [tiedEdge_eq_tiedBinaryWeight]
  rw [tiedBinaryWeight_series, tiedBinaryWeight]
  have bit : ∀ i : Fin e, (∑ t : Bool, tiedPrimal u (group i, decide (x i = t)) *
      tiedPrimal v (group i, decide (t = y i))) =
      2 * tiedPrimal (fun g t => u g t * v g t) (group i, decide (x i = y i)) := by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [tiedPrimal] <;> ring
  rw [Finset.prod_congr rfl fun i _ => bit i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The tied edge of zero weights is zero. -/
theorem tiedEdge_zero (group : Fin e → G) (he : 0 < e) (x y : Cube e) :
    tiedEdge group (fun _ _ => 0) x y = 0 := by
  simp [tiedEdge, tiedWeight, zero_pow he.ne']

/-- A natural number outside a finite set of complex numbers. -/
theorem exists_nat_not_mem (s : Finset ℂ) : ∃ n : ℕ, (n : ℂ) ∉ s := by
  obtain ⟨z, ⟨n, rfl⟩, hz⟩ :=
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finset s
  exact ⟨n, hz⟩

/-- **Zero-free factorization of an eigenvalue pair**: `(a, b)` is the
pointwise product of two pairs `(u₀, u₁)`, `(v₀, v₁)` in the same subfield
with `u₀ ≠ ±u₁` and `v₀ ≠ ±v₁`. -/
theorem exists_zeroFree_pair (S : Subfield ℂ) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ u₀ u₁ v₀ v₁ : ℂ, u₀ ∈ S ∧ u₁ ∈ S ∧ v₀ ∈ S ∧ v₁ ∈ S ∧ u₀ * v₀ = a ∧ u₁ * v₁ = b ∧
      u₀ + u₁ ≠ 0 ∧ u₀ - u₁ ≠ 0 ∧ v₀ + v₁ ≠ 0 ∧ v₀ - v₁ ≠ 0 := by
  have hnat : ∀ n : ℕ, (n : ℂ) ∈ S := fun n => natCast_mem S n
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · refine ⟨0, 1, 1, 0, S.zero_mem, S.one_mem, S.one_mem, S.zero_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ha0, hb0]
    · obtain ⟨n, hn⟩ := exists_nat_not_mem {b, -b}
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      refine ⟨0, 1, n, b, S.zero_mem, S.one_mem, hnat n, hb, by simp [ha0], one_mul b,
        by simp, by simp, fun h => hn.2 (eq_neg_of_add_eq_zero_left h),
        fun h => hn.1 (sub_eq_zero.mp h)⟩
  · by_cases hb0 : b = 0
    · obtain ⟨n, hn⟩ := exists_nat_not_mem {a, -a}
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      refine ⟨1, 0, a, n, S.one_mem, S.zero_mem, ha, hnat n, one_mul a, by simp [hb0],
        by simp, by simp, fun h => hn.2 ?_, fun h => hn.1 (sub_eq_zero.mp h).symm⟩
      linear_combination h
    · obtain ⟨n, hn⟩ := exists_nat_not_mem {0, 1, -1, b / a, -(b / a)}
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨hn0, hn1, hnm1, hnba, hnmba⟩ := hn
      refine ⟨1, n, a, b / n, S.one_mem, hnat n, ha, S.div_mem hb (hnat n), one_mul a, ?_,
        fun h => hnm1 (by linear_combination h), fun h => hn1 (by linear_combination -h),
        fun h => hnmba ?_, fun h => hnba ?_⟩
      · field_simp
      · have h1 : b = -a * n := (div_eq_iff hn0).mp (eq_neg_of_add_eq_zero_right h)
        rw [h1, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ ha0]
      · have h1 : b = a * n := (div_eq_iff hn0).mp (sub_eq_zero.mp h).symm
        rw [h1, mul_div_cancel_left₀ _ ha0]

/-- **Splitting the weights of a tied edge** into two families with
zero-free tied tables and values in the same subfield. -/
theorem exists_tiedWeights_split (S : Subfield ℂ) (w : G → Bool → ℂ) (hw : ∀ g t, w g t ∈ S) :
    ∃ u v : G → Bool → ℂ, (∀ g t, u g t ∈ S) ∧ (∀ g t, v g t ∈ S) ∧
      (∀ j, tiedPrimal u j ≠ 0) ∧ (∀ j, tiedPrimal v j ≠ 0) ∧ ∀ g t, u g t * v g t = w g t := by
  have pair := fun g => exists_zeroFree_pair S (hw g false) (hw g true)
  choose u₀ u₁ v₀ v₁ hu₀ hu₁ hv₀ hv₁ h₀ h₁ hup hum hvp hvm using pair
  refine ⟨fun g t => if t then u₁ g else u₀ g, fun g t => if t then v₁ g else v₀ g,
    fun g t => ?_, fun g t => ?_, fun j => ?_, fun j => ?_, fun g t => ?_⟩
  · cases t
    · exact hu₀ g
    · exact hu₁ g
  · cases t
    · exact hv₀ g
    · exact hv₁ g
  · obtain ⟨g, t⟩ := j
    cases t
    · simpa [tiedPrimal] using hum g
    · simpa [tiedPrimal] using hup g
  · obtain ⟨g, t⟩ := j
    cases t
    · simpa [tiedPrimal] using hvm g
    · simpa [tiedPrimal] using hvp g
  · cases t
    · exact h₀ g
    · exact h₁ g

/-- **Every tied edge is a series composition of two zero-free tied edges**
with weights in the same subfield, up to the factor `2^{-e}`. -/
theorem exists_tiedEdge_split (group : Fin e → G) (S : Subfield ℂ) (w : G → Bool → ℂ)
    (hw : ∀ g t, w g t ∈ S) :
    ∃ u v : G → Bool → ℂ, (∀ g t, u g t ∈ S) ∧ (∀ g t, v g t ∈ S) ∧
      (∀ j, tiedPrimal u j ≠ 0) ∧ (∀ j, tiedPrimal v j ≠ 0) ∧
      ∀ x y, tiedEdge group w x y =
        ((2 : ℂ) ^ e)⁻¹ * ∑ z : Cube e, tiedEdge group u x z * tiedEdge group v z y := by
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := exists_tiedWeights_split S w hw
  refine ⟨u, v, hu, hv, hpu, hpv, fun x y => ?_⟩
  rw [tiedEdge_series]
  have hw' : (fun g t => u g t * v g t) = w := funext fun g => funext fun t => huv g t
  rw [hw', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The tied clauses of a base tensor split** (for Theorem 28.1): the zero
binary (with at least one bit) and every tied edge with weights in `S` read, at every pair of
cube colours, as `2^{-e}` times the series composition of two tied edges
with zero-free tied tables and weights in `S`. -/
theorem baseTied_split (group : Fin e → G) (S : Subfield ℂ) (he : 0 < e) {f : Tensor e}
    (hf : f = (fun _ => 0) ∨ ∃ w : G → Bool → ℂ, (∀ g t, w g t ∈ S) ∧ f = ofBinary (tiedEdge group w)) :
    ∃ u v : G → Bool → ℂ, (∀ g t, u g t ∈ S) ∧ (∀ g t, v g t ∈ S) ∧
      (∀ j, tiedPrimal u j ≠ 0) ∧ (∀ j, tiedPrimal v j ≠ 0) ∧
      ∀ x y, f [x, y] =
        ((2 : ℂ) ^ e)⁻¹ * ∑ z : Cube e, tiedEdge group u x z * tiedEdge group v z y := by
  have key : ∃ w : G → Bool → ℂ, (∀ g t, w g t ∈ S) ∧ ∀ x y, f [x, y] = tiedEdge group w x y := by
    rcases hf with rfl | ⟨w, hw, rfl⟩
    · exact ⟨fun _ _ => 0, fun _ _ => S.zero_mem, fun x y => (tiedEdge_zero group he x y).symm⟩
    · exact ⟨w, hw, fun x y => rfl⟩
  obtain ⟨w, hw, hfw⟩ := key
  obtain ⟨u, v, hu, hv, hpu, hpv, hsplit⟩ := exists_tiedEdge_split group S w hw
  exact ⟨u, v, hu, hv, hpu, hpv, fun x y => (hfw x y).trans (hsplit x y)⟩

section Series

variable {d : ℕ} {F : Type} [Field F] {cube : Fin d ≃ Cube e} {emb : F →+* ℂ}
  {palette : Statement.Palette F d}

/-- **The series composition of two realized binaries** through an identity
on the right is realized: the two binaries are juxtaposed, rotated and their
middle legs contracted, all in one disc. -/
theorem realized_series (I : IdentityRight palette) {U V : Tensor e}
    (hU : Realized cube emb palette 2 U) (hV : Realized cube emb palette 2 V) :
    Realized cube emb palette 2
      (fun l => ∑ z : Cube e, U [l.getD 1 cube0, z] * V [z, l.getD 0 cube0]) := by
  have h4 := ((hU.juxt hV).rotateN 3).contract_first I (m := 2)
  refine h4.congr fun l hl => ?_
  match l, hl with
  | [a, b], _ => rfl

end Series

end SymPlGH.Hardness.Sorted.Cycles
