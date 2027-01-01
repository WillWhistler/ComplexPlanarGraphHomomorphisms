module

public import SymPlGH.Paper.Section31InsertableExtras
public import SymPlGH.Paper.IsingTestAdjoinable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Ising test for insertable matrices (Section 31)

At a problem that is not #P-hard, a matrix insertable together with a palette carrying the edge
(`InsertableTogether`, the semantic notion of Section 31) that is nonnegative and positive
semidefinite and has no zero row is a nonnegative endpoint (`NonnegEndpoint`): uniform row
classes, uniform support components, and on each component a strict Ising cube
(`nonnegEndpoint_together_fullRow`). The proof is that of `nonnegEndpoint_of_realAdjoinable`:
the planar nonnegative theorem (`InsertableTogether.nonnegativeClass`) and equal even row moments
(the diagonal of `X^{∘k} (X^{∘k})ᵀ`, constant by the unary test `InsertableTogether.diag_eq`).
-/

noncomputable section

namespace SymPlGH.Paper.Together

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IsingTest
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {Pal₀ : ClassPalette P}

/-- Positive Hadamard powers of an insertable matrix are insertable. -/
theorem InsertableTogether.hadamardPow {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (k : ℕ) (hk : 0 < k) :
    InsertableTogether L Pal₀ (fun a b => M a b ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [pow_one] using hM
  | succ k _ ih => simpa only [pow_succ] using ih.had hM

/-- **Equal even row moments**: for a matrix insertable together with a palette carrying the edge with
positive diagonal at a sheet that is not hard, the sums
`∑_j (X(a, j)²)^k`, `k > 0`, do not depend on the row `a`. -/
theorem rowMoments_eq_together (nh : ¬ IsTuringHard P) (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (hpos : ∀ a, 0 < X a a) (k : ℕ) (hk : 0 < k) (a b : Fin L.order) :
    ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k := by
  let Y : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => X a b ^ k
  have hY : InsertableTogether L Pal₀ Y := hX.hadamardPow k hk
  have hW : InsertableTogether L Pal₀ (Y * Y.transpose) := hY.mul hY.transpose
  have hdiag : ∀ e, (Y * Y.transpose) e e = ∑ j, (X e j ^ 2) ^ k := by
    intro e
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    change X e j ^ k * X e j ^ k = _
    ring
  have hposW : ∀ e, 0 < ∑ j, (X e j ^ 2) ^ k := fun e =>
    lt_of_lt_of_le (pow_pos (pow_pos (hpos e) 2) k)
      (Finset.single_le_sum (f := fun j => (X e j ^ 2) ^ k) (fun j _ => by positivity)
        (Finset.mem_univ e))
  have := InsertableTogether.diag_eq hedge nh hW (fun e => by rw [hdiag]; exact (hposW e).le)
    (by rw [hdiag]; exact (hposW a).ne') (by rw [hdiag]; exact (hposW b).ne')
  rwa [hdiag, hdiag] at this

/-- **The Ising test at a constant diagonal**: at a sheet that is not hard,
a matrix insertable together with a palette carrying the edge with nonnegative entries that is positive
semidefinite and has a constant diagonal `c > 0` is a nonnegative endpoint:
uniform row classes and support components, a strict Ising cube with
couplings in `(0, 1)` on every component, rank and ratio. -/
theorem nonnegEndpoint_together (nh : ¬ IsTuringHard P) (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) {c : ℝ} (c_pos : 0 < c)
    (diag : ∀ a, X a a = c) : Nonempty (NonnegEndpoint X) := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  refine nonnegEndpoint_of_moments X nn psd c_pos diag
    (InsertableTogether.nonnegativeClass nh hX (fun a b => (psd_symm psd a b).symm) nn) ?_
  intro a b k hk
  exact rowMoments_eq_together nh hedge hX (fun e => by rw [diag]; exact c_pos) k hk a b

/-- **The Ising test with no zero row**: at a sheet that is not hard, a matrix insertable
together with a palette carrying the edge with nonnegative entries that is positive
semidefinite and has no zero row has a constant positive diagonal and is a
nonnegative endpoint. -/
theorem nonnegEndpoint_together_fullRow (nh : ¬ IsTuringHard P) (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    Nonempty (NonnegEndpoint X) := by
  have hpos : ∀ a, 0 < X a a := by
    intro a
    refine lt_of_le_of_ne (nn a a) (Ne.symm fun h0 => ?_)
    obtain ⟨b, hb⟩ := full a
    exact hb (psd_eq_zero_of_diag psd h0 b)
  let a0 : Fin L.order := ⟨0, L.order_pos⟩
  exact nonnegEndpoint_together nh hedge hX nn psd (hpos a0) fun a =>
    InsertableTogether.diag_eq hedge nh hX (fun e => nn e e) (hpos a).ne' (hpos a0).ne'

end SymPlGH.Paper.Together
