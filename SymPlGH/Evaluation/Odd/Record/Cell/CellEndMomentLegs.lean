module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandCut
public import SymPlGH.Evaluation.Odd.Codes.EndMomentChannel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the channel of the passed centre on the right legs of the strand of the cell (Section 15)

Section 15 (the closure of the passed centre at the matched copy), Lemma 15.17 (frame coordinates
for the trace; the right legs act on `Wᵛ`; the pins commute with the legs).

On the strand `Fin q` of the cell at the copied point pair, the right legs `X_a` on `Wᵛ` (before the transpose of
`strandLeg`) read the labels through a chart `U₀`, `X(y) = Σ_a U₀(a, y) X_a` (`labelLegR`). The pins of `Wᵛ` at the
copied pin (`wvPin`) are orthogonal projections summing to `1` that commute with every `X(y)`, and the squares of
their traces sum to `|S| |T|`. When `U₀ᴴ E U₀ = 1` for the trace form `E` of the legs, the vectorized right legs are
orthonormal (`labelLegR_chart_iso`). So if the channel `B ↦ Σ_z A_z B A_zᴴ` of slices `A_z` commutes with the pins and
carries each `X(y)` to `Σ_g D(g, y) X(g)`, its total moment is the trace of `D`:
`Σ_z |tr A_z|² = tr D` (`labelLegR_endMoment`). The commutation follows from a Hermitian pin moving the slices by a
Hermitian coefficient matrix (`labelLegR_endMoment_of_slide`), and the channel identity from the unpassed slices
`A_z = Σ_i N_i S_iz`, the row coisometry of the passage, its naturality for the right legs and the controlled cup
(`labelLegR_endMoment_of_passage`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (U₀ : Matrix Y.strandIdx Lab ℂ)

/-- **The right leg of a label on `Wᵛ`**: `X(y) = Σ_a U₀(a, y) X_a`, with `X_a = (strandLeg a)ᵀ`. -/
def labelLegR (y : Lab) : Matrix (Fin q) (Fin q) ℂ := ∑ a, U₀ a y • (Y.strandLeg a)ᵀ

/-- **The pin of `Wᵛ` at the copied pin**, before the transpose of `strandPin`. -/
abbrev wvPin (s : oneSlotPt S) : Matrix (Fin q) (Fin q) ℂ := (Y.strandPin s)ᵀ

/-- The pins on `Wᵛ` are self-adjoint. -/
theorem wvPin_herm (s : oneSlotPt S) : (Y.wvPin s)ᴴ = Y.wvPin s := by
  have h := Y.strandPin_herm s
  ext i j
  have e := congrFun (congrFun h j) i
  simp only [conjTranspose_apply, transpose_apply] at e ⊢
  exact e

/-- The pins on `Wᵛ` are idempotent. -/
theorem wvPin_idem (s : oneSlotPt S) : Y.wvPin s * Y.wvPin s = Y.wvPin s := by
  rw [wvPin, ← Matrix.transpose_mul, Y.strandPin_mul, ite_eq_left rfl]

/-- Distinct pins on `Wᵛ` are orthogonal. -/
theorem wvPin_orth (s t : oneSlotPt S) (h : s ≠ t) : Y.wvPin s * Y.wvPin t = 0 := by
  rw [wvPin, ← Matrix.transpose_mul, Y.strandPin_mul, ite_eq_right (Ne.symm h), Matrix.transpose_zero]

/-- The pins on `Wᵛ` sum to the identity. -/
theorem wvPin_sum : ∑ s, Y.wvPin s = 1 := by
  rw [← Matrix.transpose_sum, Y.strandPin_sum, Matrix.transpose_one]

/-- The pins on `Wᵛ` commute with the right legs. -/
theorem wvPin_comm (s : oneSlotPt S) (y : Lab) : Y.wvPin s * Y.labelLegR U₀ y = Y.labelLegR U₀ y * Y.wvPin s := by
  have hc : ∀ a, (Y.strandPin s)ᵀ * (Y.strandLeg a)ᵀ = (Y.strandLeg a)ᵀ * (Y.strandPin s)ᵀ := fun a => by
    have h := congrArg Matrix.transpose (Y.strandPin_comm s a)
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
    exact h.symm
  unfold labelLegR
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hc a]

/-- **The squared traces of the pins sum to `|S| |T|`.** -/
theorem wvPin_trace_sq : ∑ s, star (Y.wvPin s).trace * (Y.wvPin s).trace =
    (pair.rightSupport.card : ℂ) * pair.leftSupport.card := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Y.positive.ne'
  have ht : ∀ s, (Y.wvPin s).trace = (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := fun s =>
    (Matrix.trace_transpose _).trans (Y.strandPin_trace s)
  have hsum : ∑ s, (Y.wvPin s).trace = q := by
    rw [← Matrix.trace_sum, Y.wvPin_sum, Matrix.trace_one, Fintype.card_fin]
  have hst : ∀ s, star (Y.wvPin s).trace = (Y.wvPin s).trace := fun s => by
    rw [ht s]
    simp
  calc ∑ s, star (Y.wvPin s).trace * (Y.wvPin s).trace =
        ∑ s, (Y.wvPin s).trace * ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) :=
        Finset.sum_congr rfl fun s _ => by rw [hst s, ht s]
    _ = _ := by
        rw [← Finset.sum_mul, hsum]
        field_simp

omit [DecidableEq Lab] in
/-- The Hilbert–Schmidt pairing of two matrices is the pairing of their vectorizations. -/
theorem sum_star_vec_mul_vec (A B : Matrix (Fin q) (Fin q) ℂ) :
    ∑ v, star (A.vec v) * B.vec v = (Aᴴ * B).trace := by
  simp only [Matrix.vec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
