module

public import SymPlGH.Algorithm.Pfaffian.Basic

/-!
# Block expansion of the exact Pfaffian

The proofs through `firstRow_add` are adapted from
`OAI/Combinatorics/StripMass/BlockPfaffian.lean` in the OpenAI math
repository (Apache 2.0). They are copied here with only Mathlib and
`Basic.lean` imports. The generic definitions that file used from its
honeycomb import chain are in `Basic.lean`.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open Finset

/-- The first index `2i` of the `i`-th block of two consecutive indices. -/
def blockFirst {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val, by omega⟩
/-- The second index `2i+1` of the `i`-th block of two consecutive indices. -/
def blockSecond {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val+1, by omega⟩

/-- The map sending a pair index to the first position of its block is injective. -/
theorem blockFirst_injective {m : ℕ} : Function.Injective (@blockFirst m) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [blockFirst] at this
  omega

/-- The map sending a pair index to the second position of its block is injective. -/
theorem blockSecond_injective {m : ℕ} : Function.Injective (@blockSecond m) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [blockSecond] at this
  omega

/-- The first position of one block is never the second position of any block. -/
@[simp] theorem blockFirst_ne_second {m : ℕ} (i j : Fin m) : blockFirst i ≠ blockSecond j := by
  intro h
  have := congrArg Fin.val h
  dsimp [blockFirst,blockSecond] at this
  omega

/-- The second index of one block differs from the first index of any block. -/
@[simp] theorem blockSecond_ne_first {m : ℕ} (i j : Fin m) : blockSecond i ≠ blockFirst j :=
  (blockFirst_ne_second j i).symm

/-- The first index of block zero is `0`. -/
@[simp] theorem blockFirst_zero (m : ℕ) : blockFirst (0 : Fin (m+1)) = 0 := rfl
/-- The second index of block zero is `1`. -/
@[simp] theorem blockSecond_zero (m : ℕ) : blockSecond (0 : Fin (m+1)) = 1 := rfl

/-- The Pfaffian summand of a permutation: its sign times the product of the entries `M (σ (2i)) (σ
    (2i+1))`. -/
def blockSummand {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*m)) (Fin (2*m)) K) (σ : Equiv.Perm (Fin (2*m))) : K :=
  (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ (blockFirst i)) (σ (blockSecond i))

/-- The permutation exchanging block `0` with block `k`, entry by entry. -/
def blockSwap {m : ℕ} (k : Fin (m+1)) : Equiv.Perm (Fin (2*(m+1))) :=
  Equiv.swap (blockFirst 0) (blockFirst k) * Equiv.swap (blockSecond 0) (blockSecond k)

/-- The block swap moves the first index of a pair along the transposition of `0` and `k`. -/
theorem blockSwap_first {m : ℕ} (k i : Fin (m+1)) :
    blockSwap k (blockFirst i) = blockFirst (Equiv.swap 0 k i) := by
  simp only [blockSwap, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne (blockFirst_ne_second i 0) (blockFirst_ne_second i k)]
  exact (blockFirst_injective.map_swap 0 k i).symm

/-- The block swap moves the second index of a pair along the transposition of `0` and `k`. -/
theorem blockSwap_second {m : ℕ} (k i : Fin (m+1)) :
    blockSwap k (blockSecond i) = blockSecond (Equiv.swap 0 k i) := by
  change Equiv.swap (blockFirst 0) (blockFirst k)
    (Equiv.swap (blockSecond 0) (blockSecond k) (blockSecond i)) = _
  rw [← blockSecond_injective.map_swap 0 k i]
  exact Equiv.swap_apply_of_ne_of_ne (blockSecond_ne_first _ 0) (blockSecond_ne_first _ k)

/-- Swapping two index pairs is an even permutation. -/
@[simp] theorem blockSwap_sign {m : ℕ} (k : Fin (m+1)) : Equiv.Perm.sign (blockSwap k) = 1 := by
  by_cases hk : k = 0
  · simp [blockSwap,hk]
  · rw [blockSwap, map_mul,
      Equiv.Perm.sign_swap (blockFirst_injective.ne (Ne.symm hk)),
      Equiv.Perm.sign_swap (blockSecond_injective.ne (Ne.symm hk))]
    simp

/-- The Pfaffian block summand is invariant under composing with a block swap. -/
theorem blockSummand_swap {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (σ : Equiv.Perm (Fin (2*(m+1)))) (k : Fin (m+1)) :
    blockSummand M (σ*blockSwap k) = blockSummand M σ := by
  simp only [blockSummand, map_mul, blockSwap_sign, mul_one, Equiv.Perm.coe_mul,
    Function.comp_apply, blockSwap_first, blockSwap_second]
  congr 1
  exact Equiv.prod_comp (Equiv.swap 0 k) (fun i => M (σ (blockFirst i)) (σ (blockSecond i)))

/-- The transposition of the two indices of block `0`. -/
def blockFlip (m : ℕ) : Equiv.Perm (Fin (2*(m+1))) := Equiv.swap 0 1

/-- The block flip sends the first index of pair `0` to its second index. -/
@[simp] theorem blockFlip_first_zero (m : ℕ) : blockFlip m (blockFirst 0) = blockSecond 0 := by
  simp [blockFlip]

/-- The block flip sends the second index of pair `0` to its first index. -/
@[simp] theorem blockFlip_second_zero (m : ℕ) : blockFlip m (blockSecond 0) = blockFirst 0 := by
  simp [blockFlip]

/-- The block flip fixes the first indices of the other pairs. -/
@[simp] theorem blockFlip_first_succ {m : ℕ} (i : Fin m) :
    blockFlip m (blockFirst i.succ) = blockFirst i.succ := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
    have hv := congrArg Fin.val h <;> simp only [blockFirst, Fin.val_mk, Fin.val_succ, Fin.val_zero, Fin.val_one] at hv <;> omega

/-- The block flip fixes the second indices of the other pairs. -/
@[simp] theorem blockFlip_second_succ {m : ℕ} (i : Fin m) :
    blockFlip m (blockSecond i.succ) = blockSecond i.succ := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
    have hv := congrArg Fin.val h <;> simp only [blockSecond, Fin.val_mk, Fin.val_succ, Fin.val_zero, Fin.val_one] at hv <;> omega

/-- Flipping the first pair is an odd permutation. -/
@[simp] theorem blockFlip_sign (m : ℕ) : Equiv.Perm.sign (blockFlip m) = -1 := by
  exact Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; simp at this)

/-- For a skew matrix the Pfaffian block summand is invariant under composing with the block flip. -/
theorem blockSummand_flip {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) (σ : Equiv.Perm (Fin (2*(m+1)))) :
    blockSummand M (σ*blockFlip m) = blockSummand M σ := by
  simp only [blockSummand, map_mul, blockFlip_sign, Units.val_mul, Int.cast_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [blockFlip_first_zero, blockFlip_second_zero,
    blockFlip_first_succ, blockFlip_second_succ, hM (σ (blockFirst 0)) (σ (blockSecond 0))]
  ring


/-- For an index `p`, a permutation moving block `0` to the block of `p`, flipped when `p` is the
    second index of its block, so that it sends `0` to `p`. -/
def blockSection {m : ℕ} (p : Fin (2*(m+1))) : Equiv.Perm (Fin (2*(m+1))) :=
  let k : Fin (m+1) := ⟨p.val/2, by omega⟩
  if p.val%2 = 0 then blockSwap k else blockSwap k * blockFlip m

/-- The block section at `p` sends `0` to `p`. -/
@[simp] theorem blockSection_zero {m : ℕ} (p : Fin (2*(m+1))) : blockSection p 0 = p := by
  unfold blockSection
  split_ifs with hp
  · rw [← blockFirst_zero m, blockSwap_first, Equiv.swap_apply_left]
    apply Fin.ext
    dsimp [blockFirst]
    omega
  · change blockSwap _ (blockFlip m 0) = p
    rw [← blockFirst_zero m, blockFlip_first_zero, blockSwap_second, Equiv.swap_apply_left]
    apply Fin.ext
    dsimp [blockSecond]
    omega

/-- For a skew matrix the Pfaffian block summand is invariant under composing with a block section. -/
theorem blockSummand_section {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) (σ : Equiv.Perm (Fin (2*(m+1))))
    (p : Fin (2*(m+1))) : blockSummand M (σ*blockSection p) = blockSummand M σ := by
  unfold blockSection
  split_ifs
  · exact blockSummand_swap M σ _
  · rw [← mul_assoc, blockSummand_flip M hM, blockSummand_swap]







/-- Permutations of `Fin (n+1)` fixing `0`. -/
abbrev FixedZero (n : ℕ) := {σ : Equiv.Perm (Fin (n+1)) // σ 0 = 0}

instance (n : ℕ) : Fintype (FixedZero n) := by classical exact Subtype.fintype _

/-- Permutations of `Fin (n+1)` fixing `0` are the permutations of `Fin n`. -/
def fixedZeroEquiv (n : ℕ) : FixedZero n ≃ Equiv.Perm (Fin n) where
  toFun σ := (Equiv.Perm.decomposeFin σ.val).2
  invFun σ := ⟨Equiv.Perm.decomposeFin.symm (0,σ), by simp⟩
  left_inv σ := by
    apply Subtype.ext
    have hp : (Equiv.Perm.decomposeFin σ.val).1 = 0 := by
      have h := congrArg (fun e : Equiv.Perm (Fin (n+1)) => e 0)
        (Equiv.Perm.decomposeFin.symm_apply_apply σ.val)
      change Equiv.Perm.decomposeFin.symm ((Equiv.Perm.decomposeFin σ.val).1,
        (Equiv.Perm.decomposeFin σ.val).2) 0 = σ.val 0 at h
      rw [Equiv.Perm.decomposeFin_symm_apply_zero, σ.property] at h
      exact h
    change Equiv.Perm.decomposeFin.symm (0,(Equiv.Perm.decomposeFin σ.val).2) = σ.val
    conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ.val]
    congr 1
    exact Prod.ext hp.symm rfl
  right_inv σ := by simp



/-- A permutation of `Fin (2(m+1))` is determined by the preimage of `0` and a permutation fixing
    `0`, through the block sections. -/
def blockPermutationEquiv (m : ℕ) : Equiv.Perm (Fin (2*(m+1))) ≃
    Fin (2*(m+1)) × FixedZero (2*m+1) where
  toFun σ := (σ⁻¹ 0, ⟨σ * blockSection (σ⁻¹ 0), by
    change σ (blockSection (m := m) (σ⁻¹ 0) 0) = 0
    rw [blockSection_zero (m := m)]
    exact σ.apply_symm_apply 0⟩)
  invFun p := p.2.val * (blockSection p.1)⁻¹
  left_inv σ := by simp
  right_inv p := by
    rcases p with ⟨p,ρ⟩
    have hi : ρ.val⁻¹ 0 = 0 := by
      apply ρ.val.injective
      change ρ.val (ρ.val.symm 0) = ρ.val 0
      rw [ρ.val.apply_symm_apply]
      exact ρ.property.symm
    have hp : (ρ.val * (blockSection p)⁻¹)⁻¹ 0 = p := by
      simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hi]
      exact blockSection_zero (m := m) p
    apply Prod.ext hp
    apply Subtype.ext
    change (ρ.val * (blockSection p)⁻¹) *
      blockSection ((ρ.val * (blockSection p)⁻¹)⁻¹ 0) = ρ.val
    rw [hp, mul_assoc, inv_mul_cancel, mul_one]

/-- For a skew matrix the Pfaffian block summand is invariant under composing with the inverse of a
    block section. -/
theorem blockSummand_section_inv {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) (σ : Equiv.Perm (Fin (2*(m+1))))
    (p : Fin (2*(m+1))) : blockSummand M (σ*(blockSection p)⁻¹) = blockSummand M σ := by
  have h := blockSummand_section M hM (σ*(blockSection p)⁻¹) p
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm

/-- For a skew-symmetric matrix, the sum of all block summands is `2 * (m + 1)` times the sum of
    the block summands of the permutations fixing index zero. -/
theorem blockSummand_sum_fixedZero {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    ∑ σ, blockSummand M σ = (2*(m+1) : K) *
      ∑ τ : Equiv.Perm (Fin (2*m+1)),
        blockSummand M (Equiv.Perm.decomposeFin.symm (0,τ)) := by
  classical
  rw [← Equiv.sum_comp (blockPermutationEquiv m).symm]
  simp only [Fintype.sum_prod_type, blockPermutationEquiv, Equiv.coe_fn_symm_mk,
    blockSummand_section_inv M hM]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  · norm_cast
  · exact (Equiv.sum_comp (fixedZeroEquiv (2*m+1)).symm
      (fun σ => blockSummand M σ.val)).symm

/-- The first index of pair `i + 1` is two more than the first index of pair `i`. -/
@[simp] theorem blockFirst_succ {m : ℕ} (i : Fin m) :
    blockFirst i.succ = (blockFirst i).succ.succ := by
  apply Fin.ext
  simp [blockFirst]
  omega

/-- The second index of pair `i + 1` is two more than the second index of pair `i`. -/
@[simp] theorem blockSecond_succ {m : ℕ} (i : Fin m) :
    blockSecond i.succ = (blockSecond i).succ.succ := by
  apply Fin.ext
  simp [blockSecond]
  omega



/-- A block summand of a permutation fixing `0` and `1` is `M 0 1` times the block summand of the
    minor on the remaining indices. -/
theorem blockSummand_fixTwo {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (σ : Equiv.Perm (Fin (2*m))) :
    blockSummand M (Equiv.Perm.decomposeFin.symm
      (0,Equiv.Perm.decomposeFin.symm (0,σ))) =
      M 0 1 * blockSummand (fun i j => M i.succ.succ j.succ.succ) σ := by
  change Fin (2*m+2) → Fin (2*m+2) → K at M
  unfold blockSummand
  rw [Fin.prod_univ_succ]
  simp only [blockFirst_zero, blockSecond_zero, blockFirst_succ, blockSecond_succ]
  change ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm
      (0, Equiv.Perm.decomposeFin.symm (0, σ))) : ℤ) : K) *
    (M (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, σ)) 0)
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, σ)) 1) *
      ∏ index : Fin m,
        M (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, σ))
          (blockFirst index).succ.succ)
          (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, σ))
            (blockSecond index).succ.succ)) = _
  simp only [Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul,
    Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one, Equiv.swap_self, Equiv.refl_apply,
    Fin.succ_zero_eq_one,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  ring

/-- If the first row vanishes outside column `1`, then a block summand of a permutation sending `0`
    elsewhere vanishes. -/
theorem blockSummand_isolated_zero {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hzero : ∀ j, j ≠ 1 → M 0 j = 0)
    (p : Fin (2*m+1)) (hp : p ≠ 0) (σ : Equiv.Perm (Fin (2*m))) :
    blockSummand M (Equiv.Perm.decomposeFin.symm
      (0,Equiv.Perm.decomposeFin.symm (p,σ))) = 0 := by
  change Fin (2*m+2) → Fin (2*m+2) → K at M
  unfold blockSummand
  rw [Fin.prod_univ_succ]
  simp only [blockFirst_zero, blockSecond_zero]
  change ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm
      (0, Equiv.Perm.decomposeFin.symm (p, σ))) : ℤ) : K) *
    (M (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (p, σ)) 0)
      (Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (p, σ)) 1) * _) = 0
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one, Equiv.swap_self, Equiv.refl_apply]
  rw [hzero p.succ (by
    change p.succ ≠ (0 : Fin (2*m+1)).succ
    exact (Fin.succ_injective (2*m+1)).ne hp),
    zero_mul, mul_zero]

/-- If the first row vanishes outside column `1`, the sum of block summands is `2 * (m + 1) * M 0
    1` times the sum for the minor. -/
theorem blockSummand_sum_isolated {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) (hzero : ∀ j, j ≠ 1 → M 0 j = 0) :
    ∑ σ, blockSummand M σ = (2*(m+1) : K) * M 0 1 *
      ∑ σ, blockSummand (fun i j => M i.succ.succ j.succ.succ) σ := by
  classical
  rw [blockSummand_sum_fixedZero M hM]
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 2*m)).symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single 0]
  · have sum_eq : (∑ σ : Equiv.Perm (Fin (2*m)),
        blockSummand M (Equiv.Perm.decomposeFin.symm
          (0, Equiv.Perm.decomposeFin.symm (0, σ)))) =
        M 0 1 * ∑ σ, blockSummand (fun i j => M i.succ.succ j.succ.succ) σ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      exact blockSummand_fixTwo M σ
    exact (congrArg (fun value : K => (2*(m+1) : K) * value) sum_eq).trans
      (mul_assoc _ _ _).symm
  · intro p _ hp
    exact Finset.sum_eq_zero (fun σ _ => blockSummand_isolated_zero M hzero p hp σ)
  · simp








/-- The Pfaffian of a `2m × 2m` matrix is `(2^m m!)⁻¹` times the sum over all permutations of the
    block summands. -/
theorem pfaffian_eq_block {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2*m)) (Fin (2*m)) K) :
    pfaffian M = (2^m * (Nat.factorial m : K))⁻¹ * ∑ σ, blockSummand M σ := by
  have hm : 2*m/2 = m := by omega
  unfold pfaffian blockSummand
  congr 1
  · rw [hm]
  · apply Finset.sum_congr rfl
    intro σ _
    congr 1
    let e : Fin (2*m/2) ≃ Fin m := finCongr hm
    apply Fintype.prod_equiv e
    intro i
    congr 2



/-- If the first row of a skew-symmetric matrix vanishes outside column one, the Pfaffian is `M 0
    1` times the Pfaffian of the matrix with the first pair removed. -/
theorem pfaffian_isolated {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j) (hzero : ∀ j, j ≠ 1 → M 0 j = 0) :
    pfaffian M = M 0 1 * pfaffian (fun i j : Fin (2*m) => M i.succ.succ j.succ.succ) := by
  rw [pfaffian_eq_block M, blockSummand_sum_isolated M hM hzero,
    pfaffian_eq_block (m := m) (fun i j : Fin (2*m) => M i.succ.succ j.succ.succ)]
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have htwo : (2 : K) ≠ 0 := by norm_num
  have hm : (m+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hf : (Nat.factorial m : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp



/-- For the permutation built from `(0, τ)`, the block summand is the sign of `τ` times `M 0 (τ 0 +
    1)` times the product over blocks of the entries of `M` at the shifted images of the block
    pair. -/
theorem blockSummand_fixZero {K : Type*} [CommRing K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (τ : Equiv.Perm (Fin (2*m+1))) :
    blockSummand M (Equiv.Perm.decomposeFin.symm (0,τ)) =
      (Equiv.Perm.sign τ : ℤ) * M 0 (τ 0).succ *
      ∏ i : Fin m, M (τ (blockFirst i).succ).succ (τ (blockSecond i).succ).succ := by
  change Fin (2*m+2) → Fin (2*m+2) → K at M
  unfold blockSummand
  rw [Fin.prod_univ_succ]
  simp only [blockFirst_zero, blockSecond_zero, blockFirst_succ, blockSecond_succ]
  change ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) : ℤ) : K) *
    (M (Equiv.Perm.decomposeFin.symm (0, τ) 0)
      (Equiv.Perm.decomposeFin.symm (0, τ) 1) *
      ∏ index : Fin m,
        M (Equiv.Perm.decomposeFin.symm (0, τ) (blockFirst index).succ.succ)
          (Equiv.Perm.decomposeFin.symm (0, τ) (blockSecond index).succ.succ)) = _
  simp only [Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul,
    Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_one, Equiv.swap_self, Equiv.refl_apply,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  ring



/-- The Pfaffian is additive in the first row and column. -/
theorem pfaffian_firstRow_add {K : Type*} [Field K] {m : ℕ}
    (M A B : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hA : ∀ i j, A j i = -A i j)
    (hB : ∀ i j, B j i = -B i j)
    (hrow : ∀ j, M 0 j = A 0 j + B 0 j)
    (hrestA : ∀ i j : Fin (2*m+1), M i.succ j.succ = A i.succ j.succ)
    (hrestB : ∀ i j : Fin (2*m+1), M i.succ j.succ = B i.succ j.succ) :
    pfaffian M = pfaffian A + pfaffian B := by
  rw [pfaffian_eq_block, pfaffian_eq_block, pfaffian_eq_block,
    blockSummand_sum_fixedZero M hM, blockSummand_sum_fixedZero A hA,
    blockSummand_sum_fixedZero B hB]
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro τ _
  simp only [blockSummand_fixZero, hrow]
  have hprodA : (∏ i : Fin m, M (τ (blockFirst i).succ).succ (τ (blockSecond i).succ).succ) =
      ∏ i : Fin m, A (τ (blockFirst i).succ).succ (τ (blockSecond i).succ).succ :=
    Finset.prod_congr rfl (fun _ _ => hrestA _ _)
  have hprodB : (∏ i : Fin m, M (τ (blockFirst i).succ).succ (τ (blockSecond i).succ).succ) =
      ∏ i : Fin m, B (τ (blockFirst i).succ).succ (τ (blockSecond i).succ).succ :=
    Finset.prod_congr rfl (fun _ _ => hrestB _ _)
  rw [← hprodA, ← hprodB]
  ring

end

end SymPlGH.Algorithm.Pfaffian
