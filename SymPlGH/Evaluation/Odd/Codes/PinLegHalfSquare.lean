module

public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Even.Direct.HostCube

/-!
# The half square of the right leg with the pin moved past `Wᵛ` (Lemma 15.17)

Lemma 15.17 and Section 15 (the passage of a new code through the pins is the inverse of the
passages of the outer codes through it), Section 15 (the copied point crosses the code literally).

A right action `r` on `Wᵛ`, read at the pins, is a pin-diagonal matrix `M` with slices `ρ_s(a)` (`pinSlice`). The
right leg with the pin of the opened word moved past `Wᵛ` and cut to the copied pin `t₀` past `Wᵛ` is
`R'_(t, a) = Σ_s B_(t₀ s)ᴴ B_(t₀ s) ρ_s(a) B_(t s)ᴴ` (`movedPinLeg`), with `B_(t s)` the blocks of the passage of
the pins through `Wᵛ`. A code `J` with passage `S` through `Wᵛ`, `T` through the pins and `C` through the letters of
the coordinates satisfies the half square of this leg, `S_(y h) R'_w = Σ q(w₁, y)(y₂, w) R'_(w₁) S_(y₂ h)` with
`q` the passage of `J` through the pin and then the letters (`movedPinLeg_halfSquare`), when

* the passage of the pins through `Wᵛ` is natural for `J` (the braid relation of `J`, the pins and `Wᵛ`);
* `J` crosses the copied pin literally (`T(t₀, k)(h, u) = [k = h][u = t₀]`, the mixed point flip): then `J`'s
  half-passage commutes with the cut at `t₀` (`halfPass_pinCut`);
* the pinned reading of `r` is natural for `J` passing the pin, `Wᵛ` and the letters (`pinRead_halfPass`).

The inverse passage of the pins is natural by unitarity (`halfPass_pinInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

section Sums

variable {M : Type} [AddCommMonoid M] {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype ε]

/-- The outer sum of five moved innermost. -/
theorem sum_move_last (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)))

/-- The inner sum of four moved outermost. -/
theorem sum_move_first (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  (Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    Finset.sum_comm

/-- The inner sum of three moved outermost. -/
theorem sum_move_first₃ (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

end Sums

variable {L P H A : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

/-- **The half-passage of a code through `Wᵛ` passes the cut at a pin it crosses literally**
(Lemma 15.17): from the naturality of the passage `B` of the pins through `Wᵛ` for the code and the literal row of its
passage `T` through the pins at `t₀`, `S_(y h) B_(t₀ s) = Σ_(p, k) T(p, k)(h, s) B_(t₀ p) S_(y k)`. -/
theorem halfPass_pinCut (B : Matrix (L × P) (P × L) ℂ) (Sx : Matrix (L × H) (H × L) ℂ)
    (T : Matrix (P × H) (H × P) ℂ) (t₀ : P)
    (hB : ∀ a b, passageBlock (successiveCarrierPassage Sx T) a b * B =
      B * passageBlock (successiveCarrierPassage T Sx) a b)
    (hL : ∀ k h u, T (t₀, k) (h, u) = if k = h ∧ u = t₀ then 1 else 0) (y h : H) (s : P) :
    passageBlock Sx y h * passageBlock B t₀ s =
      ∑ p, ∑ k, T (p, k) (h, s) • (passageBlock B t₀ p * passageBlock Sx y k) := by
  ext z x
  have e := congrFun (congrFun (hB y h) (z, t₀)) (s, x)
  simp only [Matrix.mul_apply, passageBlock, Fintype.sum_prod_type, successiveCarrierPassage_apply, hL,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_mul, zero_mul] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul]
  rw [e]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- **The slice at a pin** of a reading `M` of a map `Wᵛ X → Wᵛ` at the pins, at a coordinate `a` of `X`. -/
def pinSlice (M : Matrix (P × L) (P × (L × A)) ℂ) (s : P) (a : A) : Matrix L L ℂ :=
  fun z y => M (s, z) (s, (y, a))

/-- A product with a pin-diagonal matrix on the right reads its input pin. -/
theorem pinDiagRight_apply {K : Type} [Fintype K] (X : Matrix (P × L) (P × L) ℂ) (M : Matrix (P × L) (P × K) ℂ)
    (hdiag : ∀ p s z u, p ≠ s → M (p, z) (s, u) = 0) (p : P) (z : L) (s : P) (u : K) :
    (X * M) (p, z) (s, u) = ∑ z₁, X (p, z) (s, z₁) * M (s, z₁) (s, u) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_eq_single s (fun p₁ _ hp => Finset.sum_eq_zero fun z₁ _ => by rw [hdiag _ _ _ _ hp, mul_zero])
    (fun h => absurd (Finset.mem_univ s) h)

/-- A product with a pin-diagonal matrix on the left reads its output pin. -/
theorem pinDiagLeft_apply {K : Type} [Fintype K] (M : Matrix (P × L) (P × K) ℂ) (X : Matrix (P × K) (P × K) ℂ)
    (hdiag : ∀ p s z u, p ≠ s → M (p, z) (s, u) = 0) (p : P) (z : L) (s : P) (u : K) :
    (M * X) (p, z) (s, u) = ∑ v, M (p, z) (p, v) * X (p, v) (s, u) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_eq_single p (fun p₁ _ hp => Finset.sum_eq_zero fun z₁ _ => by
    rw [hdiag _ _ _ _ (Ne.symm hp), zero_mul]) (fun h => absurd (Finset.mem_univ p) h)

/-- **The slices of a pin-diagonal reading natural for a code** (Lemma 15.17): the code passing the pin and `Wᵛ` on
the output, or the pin, `Wᵛ` and the letters on the input. -/
theorem pinRead_halfPass (Sx : Matrix (L × H) (H × L) ℂ) (T : Matrix (P × H) (H × P) ℂ)
    (Cx : Matrix (A × H) (H × A) ℂ) (M : Matrix (P × L) (P × (L × A)) ℂ)
    (hdiag : ∀ p s z u, p ≠ s → M (p, z) (s, u) = 0)
    (hr : ∀ a b, passageBlock (successiveCarrierPassage T Sx) a b * M =
      M * passageBlock (successiveCarrierPassage T (successiveCarrierPassage Sx Cx)) a b)
    (y h : H) (p s : P) (a : A) :
    ∑ k, T (p, k) (h, s) • (passageBlock Sx y k * pinSlice M s a) =
      ∑ k, ∑ a₁, ∑ k', (T (p, k) (h, s) * Cx (a₁, y) (k', a)) • (pinSlice M p a₁ * passageBlock Sx k' k) := by
  ext z x
  have e := congrFun (congrFun (hr y h) (p, z)) (s, (x, a))
  rw [pinDiagRight_apply _ M hdiag, pinDiagLeft_apply M _ hdiag] at e
  simp only [passageBlock, Fintype.sum_prod_type, successiveCarrierPassage_apply] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul, pinSlice]
  convert e using 1
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · simp only [Finset.mul_sum]
    refine (sum_move_first _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))

/-- **The inverse passage of the pins through `Wᵛ` is natural for the code** (unitarity), in blocks. -/
theorem halfPass_pinInv (B : Matrix (L × P) (P × L) ℂ) (Sx : Matrix (L × H) (H × L) ℂ)
    (T : Matrix (P × H) (H × P) ℂ) (hu : B * Bᴴ = 1) (hu' : Bᴴ * B = 1)
    (hB : ∀ a b, passageBlock (successiveCarrierPassage Sx T) a b * B =
      B * passageBlock (successiveCarrierPassage T Sx) a b) (a b : H) (p t : P) :
    ∑ s, ∑ k, T (p, k) (b, s) • (passageBlock Sx a k * (passageBlock B t s)ᴴ) =
      ∑ t₁, ∑ k, T (t₁, a) (k, t) • ((passageBlock B t₁ p)ᴴ * passageBlock Sx k b) := by
  have hd : passageBlock (successiveCarrierPassage T Sx) a b * Bᴴ =
      Bᴴ * passageBlock (successiveCarrierPassage Sx T) a b := by
    calc passageBlock (successiveCarrierPassage T Sx) a b * Bᴴ =
          Bᴴ * B * passageBlock (successiveCarrierPassage T Sx) a b * Bᴴ := by rw [hu', Matrix.one_mul]
      _ = Bᴴ * (passageBlock (successiveCarrierPassage Sx T) a b * B) * Bᴴ := by
          rw [hB a b]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * passageBlock (successiveCarrierPassage Sx T) a b := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]
  ext z y
  have e := congrFun (congrFun hd (p, z)) (y, t)
  simp only [Matrix.mul_apply, passageBlock, Fintype.sum_prod_type, successiveCarrierPassage_apply,
    Matrix.conjTranspose_apply] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul,
    Matrix.conjTranspose_apply]
  convert e using 1
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · simp only [Finset.mul_sum]
    exact (sum_move_first₃ _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)

/-- **The right leg with the pin moved past `Wᵛ`, cut to the pin `t₀`**:
`R'_(t, a) = Σ_s B_(t₀ s)ᴴ B_(t₀ s) ρ_s(a) B_(t s)ᴴ`. -/
def movedPinLeg (B : Matrix (L × P) (P × L) ℂ) (t₀ : P) (ρ : P → A → Matrix L L ℂ) (w : P × A) :
    Matrix L L ℂ :=
  ∑ s, (passageBlock B t₀ s)ᴴ * passageBlock B t₀ s * ρ s w.2 * (passageBlock B w.1 s)ᴴ

/-- For a passage with checkerboard block projections the cut is a block: `R'_(t, a) = Σ_s B_(t₀ s) ρ_s(a)
B_(t s)ᴴ`. -/
theorem movedPinLeg_eq (B : Matrix (L × P) (P × L) ℂ) (hmag : CheckerboardBlockProjections B) (t₀ : P)
    (ρ : P → A → Matrix L L ℂ) (w : P × A) :
    movedPinLeg B t₀ ρ w = ∑ s, passageBlock B t₀ s * (ρ s w.2 * (passageBlock B w.1 s)ᴴ) := by
  have hp : ∀ s, (passageBlock B t₀ s)ᴴ * passageBlock B t₀ s = passageBlock B t₀ s := fun s => by
    rw [(hmag.hermitian t₀ s).eq, hmag.rowProduct t₀ s s]
    exact ite_eq_left_iff.mpr fun h => absurd rfl h
  simp only [movedPinLeg, hp, Matrix.mul_assoc]

/-- **The half square of the right leg with the pin moved past `Wᵛ`** (Lemma 15.17):
`S_(y h) R'_w = Σ_(y₂, w₁) q(w₁, y)(y₂, w) R'_(w₁) S_(y₂ h)`, `q` the passage of the code through the pin and then the
letters. -/
theorem movedPinLeg_halfSquare (B : Matrix (L × P) (P × L) ℂ) (Sx : Matrix (L × H) (H × L) ℂ)
    (T : Matrix (P × H) (H × P) ℂ) (Cx : Matrix (A × H) (H × A) ℂ) (M : Matrix (P × L) (P × (L × A)) ℂ) (t₀ : P)
    (hmag : CheckerboardBlockProjections B) (hu : B * Bᴴ = 1) (hu' : Bᴴ * B = 1)
    (hB : ∀ a b, passageBlock (successiveCarrierPassage Sx T) a b * B =
      B * passageBlock (successiveCarrierPassage T Sx) a b)
    (hL : ∀ k h u, T (t₀, k) (h, u) = if k = h ∧ u = t₀ then 1 else 0)
    (hdiag : ∀ p s z u, p ≠ s → M (p, z) (s, u) = 0)
    (hr : ∀ a b, passageBlock (successiveCarrierPassage T Sx) a b * M =
      M * passageBlock (successiveCarrierPassage T (successiveCarrierPassage Sx Cx)) a b)
    (y h : H) (w : P × A) :
    passageBlock Sx y h * movedPinLeg B t₀ (pinSlice M) w =
      ∑ y₂, ∑ w₁, successiveCarrierPassage T Cx (w₁, y) (y₂, w) •
        (movedPinLeg B t₀ (pinSlice M) w₁ * passageBlock Sx y₂ h) := by
  obtain ⟨t, a⟩ := w
  calc passageBlock Sx y h * movedPinLeg B t₀ (pinSlice M) (t, a)
      = ∑ s, ∑ p, passageBlock B t₀ p * ((∑ k, T (p, k) (h, s) •
          (passageBlock Sx y k * pinSlice M s a)) * (passageBlock B t s)ᴴ) := by
        rw [movedPinLeg_eq B hmag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Matrix.mul_assoc, halfPass_pinCut B Sx T t₀ hB hL y h s]
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ∑ s, ∑ p, passageBlock B t₀ p * ((∑ k, ∑ a₁, ∑ k', (T (p, k) (h, s) * Cx (a₁, y) (k', a)) •
          (pinSlice M p a₁ * passageBlock Sx k' k)) * (passageBlock B t s)ᴴ) := by
        simp only [pinRead_halfPass Sx T Cx M hdiag hr]
    _ = ∑ p, ∑ a₁, ∑ k', Cx (a₁, y) (k', a) • (passageBlock B t₀ p * (pinSlice M p a₁ *
          ∑ s, ∑ k, T (p, k) (h, s) • (passageBlock Sx k' k * (passageBlock B t s)ᴴ))) := by
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
          Finset.smul_sum, smul_smul]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => (SymPlGH.Record.Direct.sum_swap_pairs _).trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [mul_comm]))
    _ = ∑ p, ∑ a₁, ∑ k', Cx (a₁, y) (k', a) • (passageBlock B t₀ p * (pinSlice M p a₁ *
          ∑ t₁, ∑ k₂, T (t₁, k') (k₂, t) • ((passageBlock B t₁ p)ᴴ * passageBlock Sx k₂ h))) := by
        simp only [halfPass_pinInv B Sx T hu hu' hB]
    _ = ∑ y₂, ∑ w₁, successiveCarrierPassage T Cx (w₁, y) (y₂, (t, a)) •
          (movedPinLeg B t₀ (pinSlice M) w₁ * passageBlock Sx y₂ h) := by
        simp only [movedPinLeg_eq B hmag, Fintype.sum_prod_type, successiveCarrierPassage_apply, Finset.sum_mul,
          Finset.mul_sum, Matrix.mul_smul, Matrix.mul_assoc, Finset.smul_sum, Finset.sum_smul,
          smul_smul]
        exact (sum_move_last _).trans ((SymPlGH.Record.Direct.sum_swap_pairs _).trans (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [mul_comm]))))
