module

public import SymPlGH.Hardness.Ordinary.Channel.Level

/-!
# The iteration of the stabilised pair

Lemma 33.5. At a level
whose channel fails (`B₂ ≠ J`), put `R₀ = Δ(B₂)` and `R_{i+1} = Δ²(R_i)`.

* `Stage`: an available real symmetric entrywise nonnegative positive definite
  binary with constant diagonal `d` smaller than its constant row sum `r`.
* `stage_zero` (T67(a)): `Δ(B₂)` is a stage, with diagonal `∑ B₂ < q²` and row
  sum `q tr B₂ = q²`.
* `stage_step` (T67(b)): `Δ²` maps stages to stages, multiplying `d` and `r`
  by `q³`.
* `support_mono` (`F_{i+1} = K(D(F_i))` contains `F_i`): the
  support of `Δ²(R)` contains that of `R`.

The support of a stage is an equivalence and the kernel of its diamond
annihilates the twin-class sums, by the theorem of Liu and Meng
(`Stage.support`, `Stage.diamond_kernel`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- A stage of the iteration (T67(a)–(b)). -/
structure Stage (R : Matrix ι ι ℝ) : Prop where
  nonempty : Nonempty ι
  av : Lv.Av R
  symm : R.IsSymm
  nonneg : ∀ a b, 0 ≤ R a b
  posDef : RealPosDef R
  diag : ∃ d r : ℝ, (∀ a, R a a = d) ∧ (∀ a, ∑ b, R a b = r) ∧ 0 < d ∧ d < r

namespace Stage

variable {Lv} {R : Matrix ι ι ℝ}

/-- Every iterate stage is positive semidefinite. -/
theorem psd (h : Stage Lv R) : R.PosSemidef := posSemidef_of_realPosDef h.symm h.posDef

end Stage

/-- **T67(a)**: `Δ(B₂)` is a stage when the channel fails. -/
theorem stage_zero (fail : ¬ ∀ a b, bTwo Lv.H a b = 1) :
    Stage Lv (realOppositeDiamond Lv.H (bTwoRe Lv.H)) := by
  have hH := Lv.hadamard
  have bpsd := Lv.bTwoRe_posSemidef
  have bnn : ∀ a b, 0 ≤ bTwoRe Lv.H a b := fun a b => (Lv.bTwoRe_pos a b).le
  obtain ⟨a₀, b₀, hab⟩ : ∃ a b, bTwoRe Lv.H a b ≠ 1 := by
    by_contra h
    push Not at h
    exact fail fun a b => by rw [← Lv.bTwoRe_coe, h a b, Complex.ofReal_one]
  refine ⟨⟨a₀⟩, Lv.diamond_mem Lv.bTwo_mem Lv.bTwoRe_symm, ?_, realOppositeDiamond_nonnegative _ _ bpsd,
    realOppositeDiamond_posDef_of_pos hH Lv.bTwoRe_pos, ?_⟩
  · ext a b
    exact realOppositeDiamond_symm _ bnn b a
  · refine ⟨∑ a, ∑ b, bTwoRe Lv.H a b, (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ),
      fun a => realOppositeDiamond_diagonal _ _ hH a, fun a => ?_, ?_, ?_⟩
    · rw [realOppositeDiamond_rowSum _ _ hH a]
      simp [Matrix.trace, Lv.bTwoRe_self]
    · exact lt_of_lt_of_le (Lv.bTwoRe_pos a₀ a₀)
        (Finset.single_le_sum (f := fun a => ∑ b, bTwoRe Lv.H a b)
          (fun a _ => Finset.sum_nonneg fun b _ => bnn a b) (Finset.mem_univ a₀) |>.trans' (
          Finset.single_le_sum (f := fun b => bTwoRe Lv.H a₀ b) (fun b _ => bnn a₀ b)
            (Finset.mem_univ a₀)))
    · have lt : bTwoRe Lv.H a₀ b₀ < 1 := lt_of_le_of_ne (Lv.bTwoRe_le_one a₀ b₀) hab
      have : ∑ a, ∑ b, bTwoRe Lv.H a b < ∑ _a : ι, ∑ _b : ι, (1 : ℝ) := by
        apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => Lv.bTwoRe_le_one a b)
        exact ⟨a₀, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => Lv.bTwoRe_le_one a₀ b)
          ⟨b₀, Finset.mem_univ _, lt⟩⟩
      simpa using this

/-- **T67(b)**: `Δ²` maps stages to stages. -/
theorem stage_step {R : Matrix ι ι ℝ} (h : Stage Lv R) :
    Stage Lv (realOppositeDiamond Lv.H (realOppositeDiamond Lv.H R)) := by
  have hH := Lv.hadamard
  set S := realOppositeDiamond Lv.H R
  have Spos : ∀ a b, 0 < S a b := realOppositeDiamond_pos_of_posDef hH h.symm h.posDef
  have Snn : ∀ a b, 0 ≤ S a b := fun a b => (Spos a b).le
  have Spsd : S.PosSemidef := realOppositeDiamond_posSemidef _ _ h.psd h.nonneg
  obtain ⟨d, r, hd, hr, d0, dr⟩ := h.diag
  set q : ℝ := (Fintype.card ι : ℝ)
  have q0 : 0 < q := by
    have := h.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have trR : R.trace = q * d := by simp [Matrix.trace, hd, q]
  have sumR : ∑ a, ∑ b, R a b = q * r := by simp [hr, q]
  have Sd : ∀ a, S a a = q * r := fun a => (realOppositeDiamond_diagonal _ _ hH a).trans sumR
  have Sr : ∀ a, ∑ b, S a b = q * (q * d) := fun a => by
    rw [realOppositeDiamond_rowSum _ _ hH a, trR]
  refine ⟨h.nonempty, Lv.diamond_mem (Lv.diamond_mem h.av h.symm)
    (by ext a b; exact realOppositeDiamond_symm _ h.nonneg b a), ?_, realOppositeDiamond_nonnegative _ _ Spsd,
    realOppositeDiamond_posDef_of_pos hH Spos, ?_⟩
  · ext a b; exact realOppositeDiamond_symm _ Snn b a
  · refine ⟨q * (q * (q * d)), q * (q * (q * r)), fun a => ?_, fun a => ?_, by positivity, ?_⟩
    · rw [realOppositeDiamond_diagonal _ _ hH a]; simp [Sr, q]
    · rw [realOppositeDiamond_rowSum _ _ hH a]; simp [Matrix.trace, Sd, q]
    · have := mul_lt_mul_of_pos_left dr (mul_pos q0 (mul_pos q0 q0))
      nlinarith

/-- **The support of a stage** is an equivalence relation (Theorem 33.4, Section 33). -/
theorem Stage.support {R : Matrix ι ι ℝ} (h : Stage Lv R) :
    ∃ F : Setoid ι, ∀ a b, R a b ≠ 0 ↔ F.r a b := by
  obtain ⟨d, r, hd, -, d0, -⟩ := h.diag
  refine ⟨⟨fun a b => R a b ≠ 0, ⟨fun a => by rw [hd]; exact d0.ne', fun {a b} hab => by
    rwa [h.symm.apply a b], fun {a b c} hab hbc =>
      Lv.supportTrans h.av h.nonneg h.psd hd d0 a b c hab hbc⟩⟩, fun a b => Iff.rfl⟩

/-- The diamond of a stage is an available nonnegative positive semidefinite
binary with constant positive diagonal. -/
theorem Stage.diamond_props {R : Matrix ι ι ℝ} (h : Stage Lv R) :
    Lv.Av (realOppositeDiamond Lv.H R) ∧ (∀ a b, 0 ≤ realOppositeDiamond Lv.H R a b) ∧
      (realOppositeDiamond Lv.H R).PosSemidef ∧
      ∃ c, 0 < c ∧ ∀ a, realOppositeDiamond Lv.H R a a = c := by
  have hH := Lv.hadamard
  obtain ⟨d, r, -, hr, d0, dr⟩ := h.diag
  have q0 : (0 : ℝ) < Fintype.card ι := by
    have := h.nonempty; exact Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Lv.diamond_mem h.av h.symm, fun a b =>
    (realOppositeDiamond_pos_of_posDef hH h.symm h.posDef a b).le,
    realOppositeDiamond_posSemidef _ _ h.psd h.nonneg, Fintype.card ι * r,
    mul_pos q0 (d0.trans dr), fun a => ?_⟩
  rw [realOppositeDiamond_diagonal _ _ hH a]; simp [hr]

/-- **The kernel of the diamond of a stage** annihilates its twin-class sums. -/
theorem Stage.diamond_kernel {R : Matrix ι ι ℝ} (h : Stage Lv R) (z : ι → ℂ)
    (hz : (realOppositeDiamond Lv.H R).map Complex.ofRealHom *ᵥ z = 0) (a : ι) :
    ∑ b, (if realOppositeDiamond Lv.H R a = realOppositeDiamond Lv.H R b then z b else 0) = 0 := by
  obtain ⟨av, nn, psd, c, c0, hc⟩ := h.diamond_props
  exact Lv.kernel av nn psd hc c0 z hz a

/-- **T67(b)**: the support of `Δ²(R)` contains that of `R`. -/
theorem support_mono {R : Matrix ι ι ℝ} (h : Stage Lv R) {a b : ι} (hab : R a b ≠ 0) :
    realOppositeDiamond Lv.H (realOppositeDiamond Lv.H R) a b ≠ 0 := by
  have hH := Lv.hadamard
  obtain ⟨F, hF⟩ := h.support
  set S := realOppositeDiamond Lv.H R
  obtain ⟨-, -, Spsd, -⟩ := h.diamond_props
  have rows : ∀ x y, S x = S y ↔ (hadamardColumnDual Lv.H hH F).r x y := fun x y =>
    oppositeDiamond_sameRow_iff_dualSupport Lv.H hH R h.psd h.nonneg F hF x y
  have dd := le_hadamardColumnDual_dual Lv.H hH Lv.symm F ((hF a b).mp hab)
  intro h0
  have ker := (realOppositeDiamond_eq_zero_iff_mulVec Lv.H S Spsd a b).mp h0
  set z : ι → ℂ := fun x => star (Lv.H x a) * Lv.H x b with hz
  have const : ∀ y, S a = S y → z y = z a := by
    intro y hy
    have := dd a y ((rows a y).mp hy)
    simp only [diamondColumnPhase] at this
    simp only [hz]
    rw [mul_comm, ← this, mul_comm]
  have sum := Stage.diamond_kernel Lv h z ker a
  set N : ℕ := ∑ y, (if S a = S y then 1 else 0) with hN
  have e : ∑ y, (if S a = S y then z y else 0) = (N : ℂ) * z a := by
    rw [Finset.sum_congr rfl fun y _ => (show (if S a = S y then z y else 0) =
      (if S a = S y then (1 : ℂ) else 0) * z a by split_ifs with hy; rw [const y hy, one_mul]; simp)]
    rw [← Finset.sum_mul, hN]
    push_cast
    rfl
  rw [e] at sum
  have za : z a ≠ 0 := by
    simp only [hz]
    exact mul_ne_zero (star_ne_zero.mpr (fun h => by
        have := Unitary.mul_star_self_of_mem (hH.apply_mem a a); rw [h, zero_mul] at this
        exact zero_ne_one this))
      (fun h => by
        have := Unitary.mul_star_self_of_mem (hH.apply_mem a b); rw [h, zero_mul] at this
        exact zero_ne_one this)
  have c2 : (N : ℂ) ≠ 0 := by
    have pos : 0 < N := by
      rw [hN]
      exact lt_of_lt_of_le (by simp) (Finset.single_le_sum (f := fun y => if S a = S y then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    exact Nat.cast_ne_zero.mpr pos.ne'
  exact mul_ne_zero c2 za sum

end SymPlGH.Hardness.Ordinary.Channel
