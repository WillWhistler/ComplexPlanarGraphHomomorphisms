module

public import SymPlGH.Hardness.Ordinary.Channel.Stable

/-!
# The saturated pair at a stable stage

Lemma 33.5, last sentence:
at a stable stage `R` with support `F`, put `D = D(F)`. Then `F` and `D` are
uniform with available indicators, `|F| · |D| = q`, and `D(D) = F`
(`StableDual`, `stableDual_of_stable`).

Proof. `F` is the support of `R`, available by the support adjunction; `D`
is the twin relation of `Δ(R)` (rows of the diamond agree exactly on `D(F)`),
available by the twin adjunction since an entry of a positive semidefinite
matrix equals its constant diagonal only at equal rows. Both are uniform by the
unary test. The support of `R` times the twins of `Δ(R)` is at most `q`
(orthogonal row quotients); the support of `Δ(Δ(R)) = ` that of `R` times the
twins of `Δ(R)` is at least `q` (class sums); so `|F| |D| = q`, and `D` is
saturated, `D(D) = F`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- The saturated pair at a stable stage. -/
structure StableDual (R : Matrix ι ι ℝ) where
  F : Setoid ι
  f : ℕ
  e : ℕ
  supp : ∀ a b, R a b ≠ 0 ↔ F.r a b
  wF : ClassAverageWidth F f
  wD : ClassAverageWidth (hadamardColumnDual Lv.H Lv.hadamard F) e
  avF : Lv.Av (indicator F)
  avD : Lv.Av (indicator (hadamardColumnDual Lv.H Lv.hadamard F))
  size : f * e = Fintype.card ι
  dualDual : hadamardColumnDual Lv.H Lv.hadamard (hadamardColumnDual Lv.H Lv.hadamard F) = F
  two_le : 2 ≤ f

/-- A stage whose support is unchanged by the squared diamond admits a saturated pair.
    Lemma 33.5 -/
theorem stableDual_of_stable {R : Matrix ι ι ℝ} (h : Stage Lv R)
    (stable : ∀ a b, (R a b ≠ 0 ↔ realOppositeDiamond Lv.H (realOppositeDiamond Lv.H R) a b ≠ 0)) :
    Nonempty (StableDual Lv R) := by
  have hH := Lv.hadamard
  have := h.nonempty
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨F, hF⟩ := h.support
  set S := realOppositeDiamond Lv.H R with hSdef
  set D := hadamardColumnDual Lv.H hH F
  obtain ⟨d, r, hd, hr, d0, dr⟩ := h.diag
  have Snn : ∀ a b, 0 ≤ S a b := fun a b =>
    (realOppositeDiamond_pos_of_posDef hH h.symm h.posDef a b).le
  have Spsd : S.PosSemidef := realOppositeDiamond_posSemidef _ _ h.psd h.nonneg
  have q0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have Sd : ∀ a, S a a = Fintype.card ι * r := fun a => by
    simp only [hSdef]; rw [realOppositeDiamond_diagonal _ _ hH a]; simp [hr]
  have rows : ∀ x y, S x = S y ↔ D.r x y := fun x y =>
    oppositeDiamond_sameRow_iff_dualSupport Lv.H hH R h.psd h.nonneg F hF x y
  -- the support indicator is that of `F`, the twin indicator that of `D`
  have indF : supportInd R = indicator F := by
    ext a b
    simp only [supportInd, indicator, Matrix.of_apply]
    by_cases hab : R a b = 0
    · rw [ite_eq_left hab, ite_eq_right (fun h' => (hF a b).mpr h' hab)]
    · rw [ite_eq_right hab, ite_eq_left ((hF a b).mp hab)]
  have indD : twinInd S (Fintype.card ι * r) = indicator D := by
    ext a b
    simp only [twinInd, indicator, Matrix.of_apply]
    have iff : S a b = Fintype.card ι * r ↔ D.r a b := by
      constructor
      · intro e; exact (rows a b).mp (rows_eq_of_entry_eq_diag Spsd Sd e)
      · intro e; rw [(rows a b).mpr e]; exact Sd b
    by_cases hab : D.r a b
    · rw [ite_eq_left (iff.mpr hab), ite_eq_left hab]
    · rw [ite_eq_right (mt iff.mp hab), ite_eq_right hab]
  have avF : Lv.Av (indicator F) := indF ▸ Lv.support_mem h.av h.nonneg
  have avD : Lv.Av (indicator D) :=
    indD ▸ Lv.twin_mem (Lv.diamond_mem h.av h.symm) Snn Spsd Sd (mul_pos q0 (d0.trans dr))
  obtain ⟨f, f0, wF⟩ := width_of_indicator Lv avF
  obtain ⟨e, e0, wD⟩ := width_of_indicator Lv avD
  -- `f e ≤ q`
  have le1 : f * e ≤ Fintype.card ι := by
    have := supportWidth_mul_diamondTwinWidth_le Lv.H hH R h.nonneg a₀ a₀
    rwa [natCard_eq_class (X := F) (fun b => hF a₀ b), wF,
      natCard_eq_class (X := D) (fun b => rows a₀ b), wD] at this
  -- `q ≤ f e`
  have le2 : Fintype.card ι ≤ f * e := by
    set T := Finset.univ.filter fun b => S a₀ = S b
    have live : T.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have := ambientCard_le_of_correlation Lv.H hH S T live a₀ (fun j zero => by
      have ker := (realOppositeDiamond_eq_zero_iff_mulVec Lv.H S Spsd a₀ j).mp zero
      have := Stage.diamond_kernel Lv h _ ker a₀
      rw [Finset.sum_filter]
      convert this using 3)
    have cT : T.card = e := by
      rw [← wD a₀]
      congr 1
      ext b
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, mem_matrixAverageClass]
      exact rows a₀ b
    rwa [natCard_eq_class (X := F) (fun b => ((stable a₀ b).symm).trans (hF a₀ b)), wF, cT] at this
  have size : f * e = Fintype.card ι := le_antisymm le1 le2
  have dd := (dual_eq_of_available_uniform_widths Lv.H hH D F e f e0 wD wF
    (le_hadamardColumnDual_dual Lv.H hH Lv.symm F) (by rw [mul_comm]; exact size)).1
  -- `R` is not diagonal, so `|F| ≥ 2`
  have two : 2 ≤ f := by
    by_contra hlt
    have f1 : f = 1 := by omega
    have only : ∀ b, R a₀ b ≠ 0 → b = a₀ := by
      intro b hb
      have mem : b ∈ matrixAverageClass F a₀ := (mem_matrixAverageClass F).mpr ((hF a₀ b).mp hb)
      have self : a₀ ∈ matrixAverageClass F a₀ := (mem_matrixAverageClass F).mpr (F.refl a₀)
      have card1 := wF a₀
      rw [f1] at card1
      exact Finset.card_le_one.mp card1.le b mem a₀ self
    have rowsum : ∑ b, R a₀ b = R a₀ a₀ := by
      rw [Finset.sum_eq_single a₀]
      · intro b _ hb; by_contra hne; exact hb (only b hne)
      · simp
    rw [hr a₀, hd a₀] at rowsum
    exact (ne_of_lt dr) rowsum.symm
  exact ⟨⟨F, f, e, hF, wF, wD, avF, avD, size, dd, two⟩⟩

end SymPlGH.Hardness.Ordinary.Channel
