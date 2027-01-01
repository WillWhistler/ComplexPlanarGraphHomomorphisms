module

public import SymPlGH.Evaluation.Odd.Chains.BimBlockTensor

/-!
# The normalized trace of a block of the reference is its size times the matrix trace

See Section 43 and Lemma 15.17.

For the special Frobenius normalization `F` of the reference and a block chart `G`, the Casimir
element `∑_i b_i b_i` of the orthonormal basis `b` is independent of the basis: expanding the second
factor in the matrix units `u_(α j k)`, whose dual elements for `τ(x y)` are `u_(α k j) / τ(e_α)`, gives
`∑_i b_i b_i = ∑_α (d_α / τ(e_α)) p_α` (`sum_b_mul_b`), `d_α` the size of the block. Since it is `1`,
`τ(e_α) = d_α` (`trace_e_eq_card`): the normalized trace is `d_α Tr` on the block `M_(d_α)`, and the
comparison constants of the blocks satisfy `|κ_α|² = d_α` (`unitKappa_normSq_card`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefChart

variable (F : RefFrobenius K) (G : RefChart K)

/-- The trace of a matrix unit. -/
theorem trace_u (α : G.Pt) (j k : G.I α) :
    F.τ (G.u α j k) = if j = k then F.τ (G.e α) else 0 := by
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl]
    calc F.τ (G.u α j j) = F.τ (G.u α j (G.o α) * G.u α (G.o α) j) := by rw [G.u_mul_u]
      _ = F.τ (G.u α (G.o α) j * G.u α j (G.o α)) := F.trace_comm _ _
      _ = F.τ (G.e α) := by rw [G.u_mul_u]
  · rw [ite_eq_right h]
    calc F.τ (G.u α j k) = F.τ (G.u α j j * G.u α j k) := by rw [G.u_mul_u]
      _ = F.τ (G.u α j k * G.u α j j) := F.trace_comm _ _
      _ = 0 := by rw [G.u_mul_same, ite_eq_right (Ne.symm h), map_zero]

/-- **The dual of the matrix units for `τ(x y)`**: `τ(u_(α j k) a) = τ(e_α) χ(a)_(α k j)`. -/
theorem trace_u_mul (α : G.Pt) (j k : G.I α) (a : K) :
    F.τ (G.u α j k * a) = F.τ (G.e α) * G.χ a α k j := by
  conv_lhs => rw [G.expand a]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · rw [G.u_mul_same, ite_eq_left rfl, trace_u, ite_eq_left rfl, mul_comm]
      · intro m _ hm
        rw [G.u_mul_same, ite_eq_left rfl, trace_u, ite_eq_right (Ne.symm hm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [G.u_mul_same, ite_eq_right (Ne.symm hl), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro δ _ hδ
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
    rw [G.u_mul_ne (Ne.symm hδ), map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The Casimir element of the normalization**: `∑_i b_i b_i = ∑_α (d_α / τ(e_α)) p_α`. -/
theorem sum_b_mul_b :
    ∑ i, F.b i * F.b i = ∑ α, ((Fintype.card (G.I α) : ℂ) / F.τ (G.e α)) • G.p α := by
  have hcoef : ∀ (i : Fin F.k) (α : G.Pt) (j k : G.I α),
      G.χ (F.b i) α j k = F.τ (G.u α k j * F.b i) / F.τ (G.e α) := by
    intro i α j k
    rw [trace_u_mul, eq_div_iff (G.trace_e_ne_zero F α), mul_comm]
  have hdual : ∀ (α : G.Pt) (j k : G.I α), ∑ i, F.τ (G.u α k j * F.b i) • F.b i = G.u α k j := by
    intro α j k
    conv_rhs => rw [← F.expand (G.u α k j)]
    exact Finset.sum_congr rfl fun i _ => by rw [F.trace_comm]
  calc ∑ i, F.b i * F.b i
      = ∑ i, F.b i * ∑ α, ∑ j, ∑ k, G.χ (F.b i) α j k • G.u α j k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← G.expand (F.b i)]
    _ = ∑ α, ∑ j, ∑ k, (1 / F.τ (G.e α)) •
          ((∑ i, F.τ (G.u α k j * F.b i) • F.b i) * G.u α j k) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
          smul_smul, hcoef]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_one_div, mul_comm]
    _ = ∑ α, ((Fintype.card (G.I α) : ℂ) / F.τ (G.e α)) • G.p α := by
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [hdual, G.u_mul_u]
        rw [G.p_eq_sum]
        have e : ∀ j : G.I α, ∑ k, (1 / F.τ (G.e α)) • G.u α k k =
            (1 / F.τ (G.e α)) • ∑ k, G.u α k k := fun j => (Finset.smul_sum ..).symm
        rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div]

/-- **The normalized trace of a minimal projection is the size of its block**: `τ(e_α) = d_α`. -/
theorem trace_e_eq_card (α : G.Pt) : F.τ (G.e α) = Fintype.card (G.I α) := by
  have ht := G.trace_e_ne_zero F α
  have h1 := F.sum_sq
  rw [G.sum_b_mul_b F] at h1
  have h2 := congrArg (fun x => G.e α * x) h1
  simp only [Finset.mul_sum, mul_smul_comm, mul_one] at h2
  rw [Finset.sum_eq_single α, G.e_mul_p] at h2
  · have h3 : ((Fintype.card (G.I α) : ℂ) / F.τ (G.e α) - 1) • G.e α = 0 := by
      rw [sub_smul, one_smul, h2, sub_self]
    have h4 : (Fintype.card (G.I α) : ℂ) / F.τ (G.e α) - 1 = 0 := by
      by_contra hne
      exact G.e_ne_zero α ((smul_eq_zero.mp h3).resolve_left hne)
    rw [sub_eq_zero, div_eq_one_iff_eq ht] at h4
    exact h4.symm
  · intro δ _ hδ
    rw [← G.e_mul_p α, mul_assoc, G.p_mul_ne (Ne.symm hδ), mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The comparison constant of a block has squared modulus the size of the block.** -/
theorem unitKappa_normSq_card (α : G.Pt) :
    star (BimCat.unitKappa F G α) * BimCat.unitKappa F G α = Fintype.card (G.I α) := by
  have h := BimCat.unitKappa_normSq (F := F) G α
  have ht := G.trace_e_ne_zero F α
  rw [← G.trace_e_eq_card F α]
  calc star (BimCat.unitKappa F G α) * BimCat.unitKappa F G α
      = star (BimCat.unitKappa F G α) * BimCat.unitKappa F G α * (1 / F.τ (G.e α)) * F.τ (G.e α) := by
        rw [mul_assoc _ (1 / F.τ (G.e α)), one_div_mul_cancel ht, mul_one]
    _ = F.τ (G.e α) := by rw [h, one_mul]

end RefChart

end SymPlGH.Evaluation.Odd.Chains
