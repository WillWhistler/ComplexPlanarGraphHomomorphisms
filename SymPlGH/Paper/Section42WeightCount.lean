module

public import SymPlGH.Paper.SharpCounts.NWeights
public import SymPlGH.Decision.Branch.CycDenote

/-!
# The number of nonzero weights (Sections 42 and 45)

The number `n_wt` of nonzero weights of the two sides of the weighted Hadamard matrix of candidate data counts a
function once at each degree at which it is a weight: `nWeights` is the number of pairs of a degree modulo the grade
modulus and a nonzero function on the `n` labels (`shoreWeights`), summed over the two sides. Section 45 bounds it:
a weight is a function on `n` points whose values are zero or `ℓ`th roots of unity, `ℓ = 2^t`, counted once at each of
the at most `ℓ` degrees at which it is a weight, so that `n_wt ≤ 2 ℓ (ℓ + 1)^n`.

* `card_shoreWeights_le`: the nonzero weights of a side whose degrees lie below `g` are at most `g (ℓ + 1)^n`;
* `nWeights_le_printed`: **`n_wt ≤ 2 ℓ (ℓ + 1)^n`** (Section 45) for the cyclic datum of every candidate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Branch

/-- **The values of a weight**: zero and the powers `ζ^k`, `k < 2^t`, of `ζ = ζ_{2^t}`. -/
def weightValueSet (t : ℕ) : Finset ℂ := insert 0 ((Finset.range (2 ^ t)).image fun k => zetaTwo t ^ k)

theorem card_weightValueSet_le (t : ℕ) : (weightValueSet t).card ≤ 2 ^ t + 1 := by
  unfold weightValueSet
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.range (2 ^ t)) (f := fun k => zetaTwo t ^ k)
  rw [Finset.card_range] at this
  omega

/-- Every value of the weight of a pattern is zero or a power `ζ^k` with `k < 2^t`. -/
theorem patFun_mem_weightValueSet (t n : ℕ) (f : Pat) (x : Fin n) : patFun t n f x ∈ weightValueSet t := by
  unfold patFun patVal weightValueSet
  rcases f.getD x.val none with _ | e
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e % 2 ^ t, Finset.mem_range.2 ?_, ?_⟩)
    · exact Nat.mod_lt _ (Nat.two_pow_pos t)
    · exact pow_mod_of_pow_eq_one (zetaTwo_primitive t).pow_eq_one e

/-- **The nonzero weights of a side** whose listed degrees lie below `g` are at most `g (2^t + 1)^n`: a pair of a
degree below `g` and a function on `n` points with values in `{0} ∪ μ_{2^t}`. -/
theorem card_shoreWeights_le (t n g : ℕ) (L : List (ℕ × Pat)) (hL : ∀ e ∈ L, e.1 < g) :
    (shoreWeights t n L).card ≤ g * (2 ^ t + 1) ^ n := by
  classical
  have hsub : shoreWeights t n L ⊆ Finset.range g ×ˢ Fintype.piFinset fun _ : Fin n => weightValueSet t := by
    intro p hp
    unfold shoreWeights at hp
    rw [List.mem_toFinset, List.mem_filter, List.mem_map] at hp
    obtain ⟨⟨e, he, rfl⟩, -⟩ := hp
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hL e he),
      Fintype.mem_piFinset.2 fun x => patFun_mem_weightValueSet t n e.2 x⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_weightValueSet_le t) n)

/-- The degrees of the saturated pairs of a side of a cyclic datum lie below the grade modulus. -/
theorem satShore_tag_lt (g t n per : ℕ) (hg : 0 < g) (ms : List (Option Pat)) :
    ∀ e ∈ satShore g t n per ms, e.1 < g := fun _ he =>
  saturate_tag_lt hg (fun v hv => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    exact Nat.mod_lt _ hg) he

/-- **The bound of Section 45 on the number of nonzero weights**: `n_wt ≤ 2 ℓ (ℓ + 1)^n`, `ℓ = 2^t`, for the cyclic
datum of every candidate; a function that is a weight at several degrees is counted once at each. -/
theorem nWeights_le_printed (coupon per t n : ℕ) (cExp : List (List ℕ)) (moments : List (List (Option Pat))) :
    nWeights (cycData coupon per t n cExp moments) ≤ 2 * 2 ^ t * (2 ^ t + 1) ^ n := by
  have hg := gradeMod_pos coupon per t
  have hle : gradeMod coupon per t ≤ 2 ^ t := Nat.gcd_le_right _ (Nat.two_pow_pos t)
  have h0 := card_shoreWeights_le t n _ (shorePairs (cycData coupon per t n cExp moments) false)
    (satShore_tag_lt _ t n per hg _)
  have h1 := card_shoreWeights_le t n _ (shorePairs (cycData coupon per t n cExp moments) true)
    (satShore_tag_lt _ t n per hg _)
  have hm : gradeMod coupon per t * (2 ^ t + 1) ^ n ≤ 2 ^ t * (2 ^ t + 1) ^ n := Nat.mul_le_mul_right _ hle
  unfold nWeights
  change (shoreWeights t n (shorePairs (cycData coupon per t n cExp moments) false)).card +
    (shoreWeights t n (shorePairs (cycData coupon per t n cExp moments) true)).card ≤ _
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add (h0.trans hm) (h1.trans hm)

end SymPlGH.Decision.Even.Cert
