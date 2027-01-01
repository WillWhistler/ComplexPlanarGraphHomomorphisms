module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandProbe
public import SymPlGH.Evaluation.Odd.Codes.EndMomentCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total moment of the passed centre from the end map on the wire twin (Section 15)

Lemma 15.17 (the closure of the passed centre; frame coordinates and the calibration).

The right leg of a chart `M ≫ χ` at the copied point pair combines the legs of `χ` by the reading of `M`
(`legR_comp_chart`). So if the channel of the slices `A_z` carries every right leg `X_a` of the wire twin to the leg of
`M ≫ jHostChartW` at `a` (the reading at the pins of the closure `(A* ⊗ 1)(1 ⊗ r) A = (Wᵛ ◁ M) r`), it carries `X_a`
to `Σ_b D_W(b, a) X_b` with `D_W` the reading of `M` (`channel_wire_of_closure`). With the pin slide and the label
chart `U₀` (`U₀ᴴ U₀ = 1`, `E U₀ = U₀`), the total moment is the compressed trace `tr (U₀ᴴ D_W U₀)`
(`endMoment_corner_of_closure`).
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

open scoped Notation.EActY

/-- **The reading of an end map on the wire twin at the copied point pair.** -/
def wireEndMat (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord) :
    Matrix Y.strandIdx Y.strandIdx ℂ :=
  Matrix.of fun b a => pairReadAll Y Mw (cellPairPt S, b) (cellPairPt S, a)

/-- **The right leg of `M ≫ χ` at the copied point pair**: `X_a(M ≫ χ) = Σ_b M(b | a) X_b(χ)`. -/
theorem legR_comp_chart (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord) (hM : Mw.hom ∈ (EActY).actual)
    (a : Y.strandIdx) :
    cellLegRChart Y (Mw ≫ Y.jHostChartW) a = ∑ b, Y.wireEndMat Mw b a • cellLegRChart Y Y.jHostChartW b :=
  (cellPtRead Y).chartAt_comp_submatrix Mw Y.jHostChartW rfl hM (jHostChartW_actual Y) (Equiv.refl (Fin q × Unit))
    (cellPairPt S) (cellWireLetterEquiv Y true).symm a

/-- **The channel on the right legs of the wire twin from the reading of the closure.** -/
theorem channel_wire_of_closure {Z : Type} [Fintype Z] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord) (hM : Mw.hom ∈ (EActY).actual)
    (hL : ∀ a, EndMoment.channel A (cellLegRChart Y Y.jHostChartW a) = cellLegRChart Y (Mw ≫ Y.jHostChartW) a)
    (a : Y.strandIdx) :
    EndMoment.channel A (Y.strandLeg a)ᵀ = ∑ b, Y.wireEndMat Mw b a • (Y.strandLeg b)ᵀ :=
  (hL a).trans (Y.legR_comp_chart Mw hM a)

omit [DecidableEq Lab] in
/-- The vectorized raw legs: `R(v, a) = vec (X_a) v`. -/
def rawLegVec : Matrix (Fin q × Fin q) Y.strandIdx ℂ := Matrix.of fun v a => ((Y.strandLeg a)ᵀ).vec v

omit [DecidableEq Lab] in
/-- The Gram matrix of the raw leg vectors is the strand Gram. -/
theorem rawLegVec_gram : (Y.rawLegVec)ᴴ * Y.rawLegVec = Y.strandGram := by
  ext a a'
  have h := sum_star_vec_mul_vec ((Y.strandLeg a)ᵀ) ((Y.strandLeg a')ᵀ)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rawLegVec, Matrix.of_apply, strandGram] at h ⊢
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The columns of the raw leg vectors times `U₀` are the right leg vectors of the labels. -/
theorem rawLegVec_mul_col (y : Lab) : (Y.rawLegVec * U₀).col y = (Y.labelLegR U₀ y).vec := by
  funext v
  simp only [Matrix.col_apply, Matrix.mul_apply, rawLegVec, Matrix.of_apply, labelLegR, Matrix.vec,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **The total moment of the passed centre is the compressed trace of the end map on the wire twin**:
the pin slide, `U₀ᴴ U₀ = 1`, `E U₀ = U₀` and the reading of the closure `(A* ⊗ 1)(1 ⊗ r) A = (Wᵛ ◁ M) r` at the pins
give `Σ_z |tr A_z|² = tr (U₀ᴴ D_W U₀)`, `D_W` the reading of `M` at the copied point pair. -/
theorem endMoment_corner_of_closure (hU : U₀ᴴ * U₀ = 1) (hE : Y.strandGram * U₀ = U₀)
    (hcard : (Fintype.card Lab : ℂ) = (pair.rightSupport.card : ℂ) * pair.leftSupport.card)
    {Z : Type} [Fintype Z] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Le : oneSlotPt S → Matrix Z Z ℂ) (hLe : ∀ s, (Le s)ᴴ = Le s)
    (hm : ∀ s z, Y.wvPin s * A z = ∑ w, Le s w z • A w)
    (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord) (hM : Mw.hom ∈ (EActY).actual)
    (hL : ∀ a, EndMoment.channel A (cellLegRChart Y Y.jHostChartW a) = cellLegRChart Y (Mw ≫ Y.jHostChartW) a) :
    ∑ z, star (A z).trace * (A z).trace = (U₀ᴴ * Y.wireEndMat Mw * U₀).trace :=
  EndMoment.trace_channel_corner A Y.wvPin Y.wvPin_herm Y.wvPin_sum Y.wvPin_idem Y.wvPin_orth Y.rawLegVec U₀
    (Y.wireEndMat Mw) hU (by rw [Y.rawLegVec_gram, hE]) ((Y.wvPin_trace_sq).trans hcard.symm) (Y.labelLegR U₀)
    (Y.rawLegVec_mul_col U₀) (fun y s => Y.wvPin_comm U₀ s y)
    (fun B s => EndMoment.pin_slide A (Y.wvPin s) (Le s) (Y.wvPin_herm s) (hLe s) (hm s) B)
    (EndMoment.channel_columns A (fun a => (Y.strandLeg a)ᵀ) (Y.wireEndMat Mw) U₀ Y.rawLegVec
      (fun a => by funext v; rfl) (Y.channel_wire_of_closure A Mw hM hL))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
