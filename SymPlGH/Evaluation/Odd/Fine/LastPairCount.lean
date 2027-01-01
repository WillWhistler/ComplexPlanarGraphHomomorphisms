module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange

/-!
# The count of regular completions at the last two slots (Section 13; Lemma 15.17 of the base change)

Section 13 (the regular part `K = OA` consists of bijective lists, and the squared norm of `1_K` counts
the regular lists), Lemma 15.17 (in the proof of the base change, the realization `F_B(f)` at the last pair of
slots), Lemma 15.16 (contraction at the input and at the output).

Placing the units of the codes at the slots before the last two (`lastPairUnits`: the all-ones vector of the code of
each of those slots) and compressing the regular projection `P` of all slots counts the regular completions of the
lists of the last two slots: `Hᴴ P H = c · P₂`, with `P₂` the regular projection of the last two slots and `c` the
product, over the slots before them, of the free labels `|X_s| − m` (`lastPairUnits_regular`, iterating the count of
free labels `CodeFamily.regular_headMat_count` through `headMat_regular_sandwich`). On two slots of different sorts
`P₂ = 1`, and `c ≠ 0` when every code has at least as many points as slots of its sort (`lastPairCount_ne_zero`).

So the regular projection, which is not itself a member, drops out of a contraction by regular seeds:

* `seed_contract_of_count`: for a projection `P`, a matrix `H` with `Hᴴ P H = c · 1`, a matrix `M` commuting with
  `P ⊗ 1` and carrying `H ⊗ 1` to `(H ⊗ 1) f`, the compression of `M` by the seeds `P H w` is `c` times the
  compression of `f` by the states `w`;
* `PairOpened.seed_contract`: at a regular member `M = F_B(f)` opened by the slots before the last two
  (`PairOpened.mul_lastPairUnits`), `((P H w₂) ⊗ 1)ᴴ M ((P H w₁) ⊗ 1) = c · (w₂ ⊗ 1)ᴴ f (w₁ ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

section Contract

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

private theorem kron_one_split {α β γ Y : Type} [Fintype β] [Fintype Y] [DecidableEq Y] (A : Matrix α β ℂ)
    (B : Matrix β γ ℂ) :
    (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Contract

section Count

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **An opened matrix on the elements constant in the first slot** is its matrix of the other slots:
`M (H ⊗ 1) = (H ⊗ 1) f`, with `H` placing the unit of the code of the first slot there. -/
theorem FirstOpened.mul_headMat {n : ℕ} {sort : Fin (n + 1) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f) :
    M * (F.headMat sort ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (F.headMat sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * f := by
  unfold FirstOpened at hM
  ext ⟨τ, y⟩ ⟨ρ', y'⟩
  rw [← Fin.cons_self_tail τ]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.headMat, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.tail_cons]
  rw [F.sum_tup_succ sort]
  simp only [hM, Fin.tail_cons, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (F) in
/-- **The units of the codes at the slots before the last two**: `v ↦ 1 ⊗ ⋯ ⊗ 1 ⊗ v`, the all-ones vector of the code
of each of those slots. -/
def lastPairUnits : {n : ℕ} → (sort : Fin (n + 2) → σ) → Matrix (F.Tup sort) (F.Tup (lastTwo sort)) ℂ
  | 0, sort => (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)
  | n + 1, sort => F.headMat sort * lastPairUnits (n := n) (slotTail sort)

variable (F) in
/-- **The number of regular completions** of the lists of the last two slots: the product, over the slots before
them, of the free labels `|X_s| − m`. -/
def lastPairCount : {n : ℕ} → (sort : Fin (n + 2) → σ) → ℂ
  | 0, _ => 1
  | n + 1, sort => ((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) *
      lastPairCount (n := n) (slotTail sort)

/-- **The count of free labels as a sandwich**: `Hᴴ P H = (|X| − m) P'`, with `P` the regular projection of all slots,
`P'` that of the slots after the first and `H` placing the unit of the code of the first slot there. -/
theorem headMat_regular_sandwich {n : ℕ} (sort : Fin (n + 1 + 2) → σ) :
    (F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort =
      ((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) •
        F.regularProjectionOn (slotTail sort) := by
  have hQH : F.regularProjectionOn sort * F.headMat sort * F.regularProjectionOn (slotTail sort) =
      F.regularProjectionOn sort * F.headMat sort := by
    rw [Matrix.mul_assoc, ← F.headKron_mul_headMat sort (F.regularProjectionOn (slotTail sort)),
      ← Matrix.mul_assoc, F.regularProjection_mul_headKron sort]
  have hPP := F.regularProjectionOn_mul_self sort
  have hPadj := F.regularProjectionOn_conjTranspose sort
  have hQadj := F.regularProjectionOn_conjTranspose (slotTail sort)
  have e₁ : (F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort =
      (F.regularProjectionOn sort * F.headMat sort)ᴴ * (F.regularProjectionOn sort * F.headMat sort) := by
    rw [Matrix.conjTranspose_mul, hPadj]
    calc (F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort
        = (F.headMat sort)ᴴ * (F.regularProjectionOn sort * F.regularProjectionOn sort) * F.headMat sort := by
          rw [hPP]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e₂ : (F.regularProjectionOn sort * F.headMat sort * F.regularProjectionOn (slotTail sort))ᴴ *
        (F.regularProjectionOn sort * F.headMat sort * F.regularProjectionOn (slotTail sort)) =
      F.regularProjectionOn (slotTail sort) * (F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort *
        F.regularProjectionOn (slotTail sort) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPadj, hQadj]
    calc F.regularProjectionOn (slotTail sort) * ((F.headMat sort)ᴴ * F.regularProjectionOn sort) *
          (F.regularProjectionOn sort * F.headMat sort * F.regularProjectionOn (slotTail sort))
        = F.regularProjectionOn (slotTail sort) * (F.headMat sort)ᴴ *
            (F.regularProjectionOn sort * F.regularProjectionOn sort) * F.headMat sort *
            F.regularProjectionOn (slotTail sort) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP]
  rw [e₁, ← hQH, e₂]
  exact F.regular_headMat_count sort

/-- **The count of regular completions at the last two slots**: `Hᴴ P H = c · P₂`, with `H` placing the units of the
codes at the slots before the last two, `P` the regular projection of all slots and `P₂` that of the last two. -/
theorem lastPairUnits_regular : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    (lastPairUnits F sort)ᴴ * F.regularProjectionOn sort * lastPairUnits F sort =
      lastPairCount F sort • F.regularProjectionOn (lastTwo sort)
  | 0, sort => by
    change (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)ᴴ * F.regularProjectionOn sort *
        (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) = (1 : ℂ) • F.regularProjectionOn sort
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, one_smul]
  | n + 1, sort => by
    change (F.headMat sort * lastPairUnits F (slotTail sort))ᴴ * F.regularProjectionOn sort *
        (F.headMat sort * lastPairUnits F (slotTail sort)) =
      (((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) *
        lastPairCount F (slotTail sort)) • F.regularProjectionOn (lastTwo (slotTail sort))
    rw [Matrix.conjTranspose_mul]
    calc (lastPairUnits F (slotTail sort))ᴴ * (F.headMat sort)ᴴ * F.regularProjectionOn sort *
          (F.headMat sort * lastPairUnits F (slotTail sort))
        = (lastPairUnits F (slotTail sort))ᴴ *
            ((F.headMat sort)ᴴ * F.regularProjectionOn sort * F.headMat sort) *
            lastPairUnits F (slotTail sort) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [headMat_regular_sandwich, Matrix.mul_smul, Matrix.smul_mul, lastPairUnits_regular (slotTail sort),
          smul_smul]

/-- **The count of regular completions is not zero** when every code has at least as many points as slots of its
sort. -/
theorem lastPairCount_ne_zero : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    (∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) → lastPairCount F sort ≠ 0
  | 0, _, _ => one_ne_zero
  | n + 1, sort, hcard => by
    change ((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) *
      lastPairCount F (slotTail sort) ≠ 0
    refine mul_ne_zero ?_ (lastPairCount_ne_zero (slotTail sort)
      fun s => (slotCount_tail_le (F := F) sort s).trans (hcard s))
    have hlt : CodeFamily.headCount sort < Fintype.card (F.X (sort 0)) := by
      have e := slotCount_head (F := F) sort (sort 0)
      simp only [ite_true] at e
      have h0 := hcard (sort 0)
      change F.slotCount (slotTail sort) (sort 0) < _
      omega
    rw [sub_ne_zero]
    exact_mod_cast hlt.ne'

/-- **A member opened by the slots before the last two on the elements constant there** is its matrix of the last two
slots: `M (H ⊗ 1) = (H ⊗ 1) f`. -/
theorem PairOpened.mul_lastPairUnits : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}, PairOpened sort M f →
    M * (lastPairUnits F sort ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (lastPairUnits F sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * f
  | 0, sort, M, f, hM => by
    change M = f at hM
    change M * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        (show Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ from f)
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    exact hM
  | n + 1, sort, M, f, ⟨g, hM, hg⟩ => by
    change M * ((F.headMat sort * lastPairUnits F (slotTail sort)) ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      ((F.headMat sort * lastPairUnits F (slotTail sort)) ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        (show Matrix (F.Tup (lastTwo (slotTail sort)) × Yb) (F.Tup (lastTwo (slotTail sort)) × Ya) ℂ from f)
    rw [kron_one_split, kron_one_split, ← Matrix.mul_assoc, hM.mul_headMat, Matrix.mul_assoc,
      PairOpened.mul_lastPairUnits hg, Matrix.mul_assoc]

end Count

end SymPlGH.Evaluation.Odd.Fine
