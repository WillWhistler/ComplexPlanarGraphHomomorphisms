module

public import SymPlGH.Core.SupportedProductHom

/-!
# Supported Schur specialization

A nonzero reference scale and a homomorphism on the entry ratios
determine an integer feature on the support of a table. Equal-length
products cancel the reference scale. Sampling from positive powers
of the source table preserves all zero entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom.ProductCompatibility

variable {I K : Type} [Field K]

/-- A multiplicative integer feature presented on the nonzero
entries of a fixed table. The entries outside its support may use
arbitrary representatives. -/
structure SupportedSchurFeature (A : I → K) where
  ratios : Subgroup Kˣ
  reference : Kˣ
  entry : I → ratios
  exponent : ratios →* Multiplicative ℤ
  entryFactor : ∀ i, A i ≠ 0 → A i = (reference : K) * (entry i).val.val

namespace SupportedSchurFeature

variable {A : I → K} (F : SupportedSchurFeature A)

/-- Evaluate the integer feature at a nonzero field element and
retain the source support. -/
def specialize (base : Kˣ) (i : I) : K := by
  classical
  exact if A i = 0 then 0 else (base : K) ^ (F.exponent (F.entry i)).toAdd

/-- The specialization vanishes exactly where `A` vanishes. -/
@[simp]
theorem specialize_zero_iff (base : Kˣ) (i : I) :
    F.specialize base i = 0 ↔ A i = 0 := by
  classical
  by_cases hi : A i = 0
  · simp [specialize, hi]
  · simp [specialize, hi, zpow_ne_zero _ base.ne_zero]

/-- At a nonzero entry, the specialization is the base to the entry's exponent. -/
theorem specialize_of_ne_zero (base : Kˣ) {i : I} (hi : A i ≠ 0) :
    F.specialize base i = (base : K) ^ (F.exponent (F.entry i)).toAdd := by
  simp [specialize, hi]

/-- Multiplying a supported entry by a finite-order ratio leaves its
feature and hence its specialization unchanged. -/
theorem specialize_eq_of_torsion_ratio (base : Kˣ) {i j : I}
    (hi : A i ≠ 0) (hj : A j ≠ 0)
    (torsion : IsOfFinOrder (F.entry i / F.entry j)) :
    F.specialize base i = F.specialize base j := by
  have h := F.exponent.isOfFinOrder torsion
  rw [isOfFinOrder_iff_eq_one, map_div, div_eq_one] at h
  rw [F.specialize_of_ne_zero base hi, F.specialize_of_ne_zero base hj, h]

private theorem source_list_product (word : List I)
    (nonzero : ∀ i ∈ word, A i ≠ 0) :
    (word.map A).prod =
      (F.reference : K) ^ word.length * (word.map F.entry).prod.val.val := by
  induction word with
  | nil => simp
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons,
      F.entryFactor i (nonzero i (List.mem_cons_self ..)),
      ih (fun j hj => nonzero j (List.mem_cons_of_mem _ hj)),
      Subgroup.coe_mul, Units.val_mul, pow_succ]
    ac_rfl

/-- Products of equal-length supported words in any fixed positive
power of the source determine the specialized products. Raising a
ratio to that power preserves its integer feature up to a cancellable
positive integer multiplier. -/
theorem hasProductMaps_of_pos_power (base : Kˣ) (copies : ℕ) (positive : 0 < copies) :
    HasProductMaps (fun i => A i ^ copies) (F.specialize base) := by
  let read : Multiplicative ℤ →* Kˣ := {
    toFun n := base ^ n.toAdd
    map_one' := zpow_zero base
    map_mul' a b := zpow_add base a.toAdd b.toAdd
  }
  apply hasProductMaps_of_compatible
  intro xs ys length hx hy collision
  have supported (word : List I) (nonzero : ∀ i ∈ word, A i ^ copies ≠ 0) :
      ∀ i ∈ word, A i ≠ 0 := by
    intro i hi az
    exact nonzero i hi (by rw [az, zero_pow positive.ne'])
  have source (word : List I) (nonzero : ∀ i ∈ word, A i ^ copies ≠ 0) :
      (word.map (fun i => A i ^ copies)).prod =
        ((F.reference : K) ^ copies) ^ word.length *
          ((word.map F.entry).prod ^ copies).val.val := by
    have powered : (word.map (fun i => A i ^ copies)).prod = (word.map A).prod ^ copies := by
      simpa only [List.map_map, Function.comp_def, powMonoidHom_apply] using
        (map_list_prod (powMonoidHom copies : K →* K) (word.map A)).symm
    rw [powered, F.source_list_product word (supported word nonzero), mul_pow]
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ← pow_mul]
    rw [Nat.mul_comm word.length copies]
  rw [source xs hx, source ys hy, length] at collision
  have lifted : (xs.map F.entry).prod ^ copies = (ys.map F.entry).prod ^ copies := by
    apply Subtype.ext
    apply Units.val_injective
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ F.reference.ne_zero)) collision
  have sameFeature : F.exponent (xs.map F.entry).prod = F.exponent (ys.map F.entry).prod := by
    apply pow_left_injective positive.ne'
    simpa only [map_pow] using congrArg F.exponent lifted
  have target (word : List I) (nonzero : ∀ i ∈ word, A i ^ copies ≠ 0) :
      (word.map (F.specialize base)).prod = (read (F.exponent (word.map F.entry).prod)).val := by
    rw [map_list_prod, map_list_prod, unitListProd_val]
    apply congrArg List.prod
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i hi
    rw [F.specialize_of_ne_zero base (supported word nonzero i hi)]
    exact (Units.val_zpow_eq_zpow_val _ _).symm
  rw [target xs hx, target ys hy, sameFeature]

/-- The original label itself can be sampled by arbitrary positive
powers in a language with no restriction on vertex degree. -/
theorem has_product_maps (base : Kˣ) : HasProductMaps A (F.specialize base) := by
  simpa only [pow_one] using F.hasProductMaps_of_pos_power base 1 Nat.one_pos

end SupportedSchurFeature

end SymPlGH.TwoSorted
