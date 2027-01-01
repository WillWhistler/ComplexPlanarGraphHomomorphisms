module

public import SymPlGH.Decision.Compile.Bal.OddRows
public import SymPlGH.Evaluation.Odd.Structure.OuterOpening
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeFamilyDef
public import SymPlGH.Evaluation.Frames.FrameDimensions

/-!
# The dimension of the reference of the odd branch

Section 44 (the reference `K^+` of dimension at most `q^{2q}`) with Lemma 13.27 (the joint opening of the two
outer codes). The reference of a slot resolution is the range of the
regular projection on the tuples of its slots, with orthonormal coordinates `ι`: its dimension `k` is at most the
number of tuples (`SlotResolution.k_le_card`), the product over the codes of the number of their classes to the
power of their slots (`card_tup_eq`), and a normalization of the reference has at most `k` basis elements, its basis
being linearly independent in an algebra of left multiplications on `k` coordinates
(`SlotResolution.refFrobenius_k_le`). The joint old opening has as many slots of a code as the code has classes
(`OuterOpening.full`), hence:

* `OuterOpening.k_le_pow`: `O.k ≤ (q^q)^{|σ|}` when every code has at most `q` classes;
* `OuterOpening.k_le_oddTableK`: `O.k ≤ q^{2q} = oddTableK q` for two codes;
* `OuterOpening.refFrobenius_k_le_oddTableK`: every normalization of the reference of the joint old opening of two
  codes with at most `q` classes has at most `oddTableK q` basis elements. This is the bound
  `hk : F.k ≤ oddTableK q` of `oddSupplyAt_of_lift`, `liftOddShape_exists` and `oddShape_exists` at a realization
  over the reference of the joint old opening; `outerOpening_refFrobenius_k_le` states it for the outer code family
  of two class self-passages.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.Evaluation.Odd.Chains

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The number of tuples of a family of slots**: the product over the codes of the number of their classes to the
power of their slots. -/
theorem card_tup_eq {N : ℕ} (sort : Fin N → σ) :
    Fintype.card (F.Tup sort) = ∏ b, Fintype.card (F.X b) ^ F.slotCount sort b := by
  rw [Fintype.card_pi, ← Finset.prod_fiberwise Finset.univ sort fun i => Fintype.card (F.X (sort i))]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_congr rfl fun i hi => congrArg (fun s => Fintype.card (F.X s)) (Finset.mem_filter.1 hi).2,
    Finset.prod_const]
  rfl

/-- **The dimension of a slot resolution is at most the number of tuples**: its coordinates are orthonormal. -/
theorem SlotResolution.k_le_card {N : ℕ} {sort : Fin N → σ} {k : ℕ} (R : F.SlotResolution sort k) :
    k ≤ Fintype.card (F.Tup sort) := by
  have h := Matrix.rank_mul_le_right R.ιᴴ R.ι
  rw [R.iso, Matrix.rank_one, Fintype.card_fin] at h
  exact h.trans (Matrix.rank_le_card_height R.ι)

/-- **A normalization of the reference of a slot resolution has at most `k` basis elements.** -/
theorem SlotResolution.refFrobenius_k_le {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (F₀ : RefFrobenius R.refAlg) : F₀.k ≤ k := by
  have : FiniteDimensional ℂ R.refAlg :=
    FiniteDimensional.finiteDimensional_submodule R.refAlg.toSubalgebra.toSubmodule
  have h := regularAlg_finrank_le (F.compMulOf sort R.ι) R.specialDaggerFrobenius
  rw [Fintype.card_fin] at h
  exact (RefFrobenius.k_le_finrank F₀).trans h

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.OuterOpening

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Chains

/-- `x^x ≤ q^q` for `x ≤ q`. -/
theorem self_pow_le {x q : ℕ} (h : x ≤ q) : x ^ x ≤ q ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h x).trans (Nat.pow_le_pow_right hq h)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **The tuples of the joint old opening**: every code has as many slots as classes. -/
theorem card_tup : Fintype.card (F.Tup O.sort) = ∏ b, Fintype.card (F.X b) ^ Fintype.card (F.X b) := by
  rw [CodeFamily.card_tup_eq]
  exact Finset.prod_congr rfl fun b _ => by rw [O.full b]

/-- **The dimension of the reference of the joint old opening** when every code has at most `q` classes. -/
theorem k_le_pow {q : ℕ} (hX : ∀ b, Fintype.card (F.X b) ≤ q) : O.k ≤ (q ^ q) ^ Fintype.card σ := by
  refine O.res.k_le_card.trans ?_
  rw [O.card_tup]
  calc ∏ b, Fintype.card (F.X b) ^ Fintype.card (F.X b) ≤ ∏ _b : σ, q ^ q :=
        Finset.prod_le_prod fun b _ => self_pow_le (hX b)
    _ = (q ^ q) ^ Fintype.card σ := by rw [Finset.prod_const, Finset.card_univ]

/-- **The reference of the joint old opening of two codes has dimension at most `q^{2q}`** (Section 44) when both
codes have at most `q` classes. -/
theorem k_le_oddTableK {F : CodeFamily Bool} (O : OuterOpening F) {q : ℕ}
    (hX : ∀ b, Fintype.card (F.X b) ≤ q) : O.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK q := by
  have h := O.k_le_pow hX
  rw [Fintype.card_bool, ← pow_mul, Nat.mul_comm] at h
  exact h

/-- **A normalization of the reference of the joint old opening of two codes has at most `q^{2q}` basis elements**
(Theorem 44.4; the bound `hk` of `oddSupplyAt_of_lift`) when both codes have at most `q` classes. -/
theorem refFrobenius_k_le_oddTableK {F : CodeFamily Bool} (O : OuterOpening F) (F₀ : RefFrobenius O.refAlg)
    {q : ℕ} (hX : ∀ b, Fintype.card (F.X b) ≤ q) : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK q :=
  (O.res.refFrobenius_k_le F₀).trans (O.k_le_oddTableK hX)

end SymPlGH.Evaluation.Odd.OuterOpening
