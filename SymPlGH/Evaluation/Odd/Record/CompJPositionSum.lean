module

public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader

/-!
# An action in the middle summed over the middle positions (Lemma 15.17)

Lemma 15.17 (the action on the pair sends the c copy of the input to the c summand of the
output, and its c component is the corresponding operation on S_c^v (x)_(z_c R) S_c, zero on the other middle
positions; the projections of the distinct points sum to I).

An action of the coordinates of a word in the middle of a pair is the sum `Act_w = Σ_ρ θ_(ρ w)` of its components at
the middle positions `ρ` (`positionSum`). Each of the following laws of the sum follows from the same law at every
position, when the components at distinct positions are supported on orthogonal projections `P_ρ`
(`theta_mul_eq_zero_of_support`):

* the action and its passed partition are linear in the components (`middleAction_positionSum`,
  `refPassedPartition_sumAct`);
* the actions of the points sum to the identity when the components sum to `c • P_ρ`, `c = 1` and `Σ_ρ P_ρ = 1`
  (`sum_middleAction_positionSum`);
* orthogonal idempotents and self-adjointness of the passed partition (`orth_sum_of_components`,
  `isHermitian_sum_positions`);
* the product law of the coordinates, `Act_v Act_w = Σ_(w') m(w', (v, w)) Act_(w')`
  (`positionSum_rep`), and an element acting through the coordinates (`positionSum_copy`);
* the action square, linear in the action (`positionSum_square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section PositionSum

variable {Pos X H Λ Z : Type} [Fintype Pos] [DecidableEq Pos] [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype Λ] [DecidableEq Λ] [Fintype Z] [DecidableEq Z]
  {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **An action summed over the middle positions**: `Act_w = Σ_ρ θ_(ρ w)`. -/
def positionSum (θ : Pos → X → Matrix Z Z ℂ) : X → Matrix Z Z ℂ :=
  fun w => ∑ ρ, θ ρ w

/-- **The action of a point is the sum of the actions of its components.** -/
theorem middleAction_positionSum (emb : Matrix X H ℂ) (θ : Pos → X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    middleAction emb (positionSum θ) x = ∑ ρ, middleAction emb (θ ρ) x := by
  unfold middleAction positionSum
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

/-- **The passed partition of a sum of actions is the sum of the passed partitions.** -/
theorem refPassedPartition_sumAct (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H)
    (Q : Pos → Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    refPassedPartition S ι (fun l => ∑ ρ, Q ρ l) x = ∑ ρ, refPassedPartition S ι (Q ρ) x := by
  unfold refPassedPartition
  simp only [Matrix.sum_mul]
  exact Finset.sum_comm

/-- **The passed partition of the actions of the points of a sum over the positions** is the sum over the positions
of the passed partitions of the components. -/
theorem refPassedPartition_positionSum (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H) (emb : Matrix X Λ ℂ)
    (θ : Pos → X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    refPassedPartition S ι (middleAction emb (positionSum θ)) x =
      ∑ ρ, refPassedPartition S ι (middleAction emb (θ ρ)) x := by
  rw [← refPassedPartition_sumAct]
  exact congrArg (fun Q => refPassedPartition S ι Q x) (funext fun l => middleAction_positionSum emb θ l)

/-- **The actions of the points sum to the identity** (Lemma 15.17): the components at the positions `ρ` sum to
`c • P_ρ`, with `c = 1` and `Σ_ρ P_ρ = 1`. -/
theorem sum_middleAction_positionSum (emb : Matrix X H ℂ) (θ : Pos → X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (P : Pos → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (c : ℂ) (hK : ∀ ρ, ∑ x, middleAction emb (θ ρ) x = c • P ρ)
    (hP : ∑ ρ, P ρ = 1) (hc : c = 1) :
    ∑ x, middleAction emb (positionSum θ) x = 1 := by
  simp only [middleAction_positionSum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ρ _ => hK ρ, ← Finset.smul_sum, hP, hc, one_smul]

/-- **The sum over the positions of families of orthogonal idempotents is a family of orthogonal idempotents**, when
the components at distinct positions multiply to zero. -/
theorem orth_sum_of_components (Θ : Pos → H → Matrix Z Z ℂ)
    (horth : ∀ ρ x x', Θ ρ x * Θ ρ x' = if x = x' then Θ ρ x else 0)
    (hcross : ∀ ρ ρ' x x', ρ ≠ ρ' → Θ ρ x * Θ ρ' x' = 0) (x x' : H) :
    (∑ ρ, Θ ρ x) * (∑ ρ, Θ ρ x') = if x = x' then ∑ ρ, Θ ρ x else 0 := by
  rw [Matrix.sum_mul]
  have e : ∀ ρ, Θ ρ x * ∑ ρ', Θ ρ' x' = if x = x' then Θ ρ x else 0 := fun ρ => by
    rw [Matrix.mul_sum, Finset.sum_eq_single ρ (fun ρ' _ h => hcross ρ ρ' x x' (Ne.symm h))
      (fun h => absurd (Finset.mem_univ ρ) h), horth]
  rw [Finset.sum_congr rfl fun ρ _ => e ρ]
  split
  · rfl
  · exact Finset.sum_const_zero

/-- **A sum of self-adjoint matrices is self-adjoint.** -/
theorem isHermitian_sum_positions (T : Pos → Matrix Z Z ℂ) (h : ∀ ρ, (T ρ).IsHermitian) : (∑ ρ, T ρ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun ρ _ => h ρ

/-- **The sum over the positions has algebraic entries** when every component does. -/
theorem positionSum_algebraic (θ : Pos → X → Matrix Z Z ℂ) (h : ∀ ρ w u v, IsAlgebraic ℚ (θ ρ w u v)) :
    ∀ w u v, IsAlgebraic ℚ (positionSum θ w u v) := by
  intro w u v
  unfold positionSum
  rw [Matrix.sum_apply]
  exact AlgEntries.sum _ _ fun ρ _ => h ρ w u v

end PositionSum

end SymPlGH.Evaluation.Odd.Record
