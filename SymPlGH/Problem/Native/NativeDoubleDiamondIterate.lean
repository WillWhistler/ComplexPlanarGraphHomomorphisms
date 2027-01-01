module

public import SymPlGH.Problem.DoubleDiamondPinching
public import SymPlGH.Problem.Native.NativeNeutralPaletteSwap
public import SymPlGH.Problem.Native.NativeNeutralDiamondCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Native iterates of the double diamond

Each step adds two opposite-shore diamonds around one copy of the
previous return. Its legal words stay at their original private
vertices, and the occurrence and vertex counts grow linearly.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace NativeNeutralReturn

/-- Both diamonds are built in the original typed palette. -/
def doubleOppositeDiamond (g : NativeNeutralReturn P R true)
    (period : ℕ) (positive : 0 < period) (leftOrder : R.leftOrder ∣ period) (rightOrder : R.rightOrder ∣ period) :
    NativeNeutralReturn P R true :=
  ((g.oppositeDiamond period positive leftOrder rightOrder).transpose.oppositeDiamond
    period positive rightOrder leftOrder).transpose

/-- The literal nth iterate retains every edge of the original
chord exactly once. -/
def doubleDiamondIterate (g : NativeNeutralReturn P R true)
    (period : ℕ) (positive : 0 < period) (leftOrder : R.leftOrder ∣ period) (rightOrder : R.rightOrder ∣ period) :
    ℕ → NativeNeutralReturn P R true
  | 0 => g
  | n+1 => (g.doubleDiamondIterate period positive leftOrder rightOrder n).doubleOppositeDiamond
      period positive leftOrder rightOrder

end NativeNeutralReturn

/-- The unnormalized table after successive applications of the
double diamond to the original return. -/
def realDoubleDiamondIterate (H : Matrix (Fin q) (Fin q) ℂ) (S : Matrix (Fin q) (Fin q) ℝ) :
    ℕ → Matrix (Fin q) (Fin q) ℝ
  | 0 => S
  | n+1 => realOppositeDiamond Hᵀ (realOppositeDiamond H (realDoubleDiamondIterate H S n))

/-- Starting from an entrywise nonnegative positive semidefinite matrix, every real double diamond
    iterate is positive semidefinite and entrywise nonnegative. -/
theorem realDoubleDiamondIterate_positive (H : Matrix (Fin q) (Fin q) ℂ) (S : Matrix (Fin q) (Fin q) ℝ)
    (positive : S.PosSemidef) (nonnegative : ∀ i j, 0 ≤ S i j) (n : ℕ) :
    (realDoubleDiamondIterate H S n).PosSemidef ∧ (∀ i j, 0 ≤ realDoubleDiamondIterate H S n i j) := by
  induction n with
  | zero => exact ⟨positive,nonnegative⟩
  | succ n ih =>
    let M := realDoubleDiamondIterate H S n
    have outerPos := realOppositeDiamond_posSemidef H M ih.1 ih.2
    exact ⟨realOppositeDiamond_posSemidef Hᵀ _ outerPos (realOppositeDiamond_nonnegative H M ih.1),
      realOppositeDiamond_nonnegative Hᵀ _ outerPos⟩

/-- One fixed cubic factor per doubled annulus accounts for the
normalization of every native iterate. -/
theorem realDoubleDiamondIterate_vector (H : Matrix (Fin q) (Fin q) ℂ) (q_pos : 0 < q)
    (S : Matrix (Fin q) (Fin q) ℝ) (positive : S.PosSemidef) (nonnegative : ∀ i j, 0 ≤ S i j) (n : ℕ) :
    (fun p : Fin q × Fin q => realDoubleDiamondIterate H S n p.1 p.2) =
      ((q : ℝ)^3)^n • ((doubleDiamondPinching H)^n *ᵥ fun p => S p.1 p.2) := by
  induction n with
  | zero => simp [realDoubleDiamondIterate]
  | succ n ih =>
    let M := realDoubleDiamondIterate H S n
    let c : ℝ := (q : ℝ)^3
    have live : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr q_pos.ne')
    obtain ⟨psd,entries⟩ := realDoubleDiamondIterate_positive H S positive nonnegative n
    have step := doubleDiamondPinching_mulVec H M psd entries
    rw [Fintype.card_fin] at step
    have exactStep : (fun p : Fin q × Fin q => realDoubleDiamondIterate H S (n+1) p.1 p.2) =
        c • (doubleDiamondPinching H *ᵥ fun p => realDoubleDiamondIterate H S n p.1 p.2) := by
      change _ = c • (doubleDiamondPinching H *ᵥ fun p => M p.1 p.2)
      first | rw [step,smul_smul,mul_inv_cancel₀ live,one_smul] | (rw [step]; dsimp only; rw [smul_smul, mul_inv_cancel₀ live, one_smul])
      rfl
    rw [exactStep,ih,Matrix.mulVec_smul,Matrix.mulVec_mulVec,smul_smul]
    change (c * c ^ n) • ((doubleDiamondPinching H * (doubleDiamondPinching H)^n) *ᵥ _) =
      c ^ (n+1) • ((doubleDiamondPinching H)^(n+1) *ᵥ _)
    rw [pow_succ' c n,pow_succ' (doubleDiamondPinching H) n]

end SymPlGH.TwoSorted
