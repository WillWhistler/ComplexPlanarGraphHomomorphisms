module

public import SymPlGH.Evaluation.Odd.Record.JointRightSlices
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLegForm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTranspose
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKillsW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The legs of the comparison action at the copied point pair (Lemma 15.17)

See Lemma 15.17.

On the split coordinates of the opened word of a comparison code, the middle action of the scaled legs of the chart
of the host letters with the pin moved is `Q_k = Σ_(a, b) (c E((a, b), k)) X_a ⊗ X_bᵀ`, with `E` the row block of the
embedding at the copied point pair (`cellRowE`) and `X_a` the chart with its first letter turned
(`middleAction_pinLegForm`): the right leg is pinched by the pin blocks of `Wᵛ` (`cellLegRChart_pinch`), and the left
leg is the transposed chart (`cellMidL_eq_padLetter`). The trace of `X_a` is `conj(η_a) / conj(c_S)` for the copied
row `η` of the unit of the host on the wire twin (`cellLegRChart_trace`), and `X_a` commutes with every pin block of
`Wᵛ` at the copied point pair (`cellLegRChart_comm_pinBlock`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {I K B P : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype B] [DecidableEq B] [Fintype P]

/-- **The diagonal sums of a block with a unit column and a fixing Gram**: if `X η = c δ` with `δ` the diagonal
vector and `Xᴴ X = G` with `G η = η`, then `Σ_x X_((x, x), v) = conj(η_v) / conj(c)`. -/
theorem diag_sum_of_unit_gram (X : Matrix (I × I) K ℂ) (η : K → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hX : X *ᵥ η = c • pairDiagVec I) (G : Matrix K K ℂ) (hG : Xᴴ * X = (1 : ℂ) • G) (hGη : G *ᵥ η = η) (v : K) :
    ∑ x, X (x, x) v = (star c)⁻¹ * star (η v) := by
  have e1 : (Xᴴ *ᵥ (X *ᵥ η)) v = η v := by
    rw [Matrix.mulVec_mulVec, hG, one_smul, hGη]
  have e2 : (Xᴴ *ᵥ (X *ᵥ η)) v = c * star (∑ x, X (x, x) v) := by
    rw [hX]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.smul_apply, pairDiagVec, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have e3 : star (∑ x, X (x, x) v) = c⁻¹ * η v := by
    rw [← e1, e2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have e4 := congrArg star e3
  rw [star_star] at e4
  rw [e4, star_mul', star_inv₀]

/-- **A pinched matrix commutes with the pin blocks**: `Σ_s B_s X B_s` commutes with every block `B_t` of a row of
checkerboard block projections. -/
theorem supportLeg_comm_block {A : Type} [DecidableEq P] (Bm : Matrix (B × P) (P × B) ℂ)
    (hmag : CheckerboardBlockProjections Bm) (t₀ : P) (X : A → Matrix B B ℂ) (a : A) (t : P) :
    supportLeg Bm t₀ X a * passageBlock Bm t₀ t = passageBlock Bm t₀ t * supportLeg Bm t₀ X a := by
  unfold supportLeg
  rw [Finset.sum_mul, Finset.mul_sum]
  have l : ∀ s, passageBlock Bm t₀ s * X a * passageBlock Bm t₀ s * passageBlock Bm t₀ t =
      if s = t then passageBlock Bm t₀ t * X a * passageBlock Bm t₀ t else 0 := fun s => by
    rw [Matrix.mul_assoc _ (passageBlock Bm t₀ s), hmag.rowProduct t₀ s t]
    split_ifs with h
    · subst h; rfl
    · rw [Matrix.mul_zero]
  have r : ∀ s, passageBlock Bm t₀ t * (passageBlock Bm t₀ s * X a * passageBlock Bm t₀ s) =
      if s = t then passageBlock Bm t₀ t * X a * passageBlock Bm t₀ t else 0 := fun s => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmag.rowProduct t₀ t s]
    by_cases h : s = t
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Matrix.zero_mul, Matrix.zero_mul]
  simp only [l, r]

/-- A scalar moved out of a Kronecker product of two rewritten factors. -/
theorem smul_kron_congr {A C : Type} (x c : ℂ) (S X : Matrix A A ℂ) (L Q : Matrix C C ℂ) (hS : S = X) (hL : L = Q) :
    x • ((c • S) ⊗ₖ L) = (c * x) • (X ⊗ₖ Q) := by
  rw [hS, hL, Matrix.smul_kronecker, smul_smul, mul_comm]

/-- **A sum over coordinates supported at one pin**, reindexed by the split of the coordinates. -/
theorem sum_pin_reindex {W Pt Kt M : Type} [Fintype W] [Fintype Pt] [DecidableEq Pt] [Fintype Kt]
    [AddCommMonoid M] [Module ℂ M] (e : W ≃ Pt × Kt) (w : W → ℂ) (A : W → M) (t₀ : Pt) (F : Kt → M)
    (hA : ∀ x, A x = if (e x).1 = t₀ then F (e x).2 else 0) :
    ∑ x, w x • A x = ∑ ab, w (e.symm (t₀, ab)) • F ab := by
  rw [Fintype.sum_equiv e _ (fun p => w (e.symm p) • (if p.1 = t₀ then F p.2 else 0))
    (fun x => by rw [hA x, Equiv.symm_apply_apply]), Fintype.sum_prod_type,
    Finset.sum_eq_single t₀ (fun s _ hs => by simp only [hs, ite_false, smul_zero, Finset.sum_const_zero])
      (by simp)]
  simp only [ite_true]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY



/-- **The row block of the embedding of a comparison code at the copied point pair**, on the split coordinates of
its opened word `X X`: `E((a, b), k) = emb(x_(t₀, a, b), k)`. -/
def cellRowE {w₀ : List (Fin (Charged.dLetters period))} {Hc : Type} (emb : Matrix (openedIdx S w₀) Hc ℂ)
    (hw : w₀ = keptWord Y ((XW) ⊗ (XW))) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) Hc ℂ :=
  fun ab k => emb ((cellPinProdE Y hw).symm (cellPairPt S, ab)) k

/-- **The left leg of the chart of the host letters is its turned chart transposed**, beside the terminal `Unit`. -/
theorem cellMidL_eq_padLetter (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    cellMidL Y (cellLegL Y Y.jHostChartW) b =
      ComplexRecordData.padLetter (cellLegRChart Y Y.jHostChartW b)ᵀ := by
  have e := cellLegRChart_eq_transpose Y (jHostChartW_actual Y) b
  rw [e, Matrix.transpose_transpose]
  ext ⟨y, u⟩ ⟨y', u'⟩
  cases u
  cases u'
  simp [ComplexRecordData.padLetter, Matrix.kroneckerMap_apply]

/-- **The pinched right leg of the chart of the host letters is the turned chart.** -/
theorem cellLegRChart_pinch (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a = cellLegRChart Y Y.jHostChartW a :=
  jHostChartW_chart_block_diag Y a

/-- **The turned chart commutes with the pin blocks of `Wᵛ` at the copied point pair.** -/
theorem cellLegRChart_comm_pinBlock (a : Fine.wordTy (YB) ((CBaseY) (XW))) (t : oneSlotPt S) :
    cellLegRChart Y Y.jHostChartW a * cellWvPinBlock Y (cellPairPt S) t =
      cellWvPinBlock Y (cellPairPt S) t * cellLegRChart Y Y.jHostChartW a := by
  have h := supportLeg_comm_block (cellWvB Y) (cellWvB_magic Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a t
  rw [cellLegRChart_pinch Y a] at h
  exact h

/-- **The trace of the turned chart** (Lemma 15.17): `tr X_a = conj(η_a) / conj(c_S)`, `η` the copied row of the unit
of the host on the wire twin. -/
theorem cellLegRChart_trace (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    (cellLegRChart Y Y.jHostChartW a).trace = (star (cSY))⁻¹ * star (pairStateBlock Y (hostWireUnit Y) a) := by
  have hχ := jHostChartW_actual Y
  have htL : (cellLegRChart Y Y.jHostChartW a).trace = (cellMidL Y (cellLegL Y Y.jHostChartW) a).trace := by
    rw [cellMidL_eq_padLetter Y a, ComplexRecordData.padLetter, Matrix.trace_kronecker, Matrix.trace_transpose,
      Matrix.trace_one, Fintype.card_unit, Nat.cast_one, mul_one]
  have hsum : (cellMidL Y (cellLegL Y Y.jHostChartW) a).trace = ∑ x, chartPairBlock Y Y.jHostChartW (x, x) a := by
    rw [trace_cellMidL_legL Y hχ a]; rfl
  rw [htL, hsum]
  exact diag_sum_of_unit_gram (chartPairBlock Y Y.jHostChartW) (pairStateBlock Y (hostWireUnit Y)) (cSY)
    (hostChartScale_ne_zero Y)
    (chartPairBlock_mulVec Y hχ (hostWireUnit_actual Y) (cSY)
      ((congrArg (pairReadAll Y) (hostWireUnit_jHostChartW Y)).trans (hostLetterUnit_jHostChartL Y)))
    _ (chartPairBlock_gram Y hχ)
    (chartGramBlock_mulVec Y hχ (hostWireUnit_actual Y) (hostWireUnit_jHostChartW_gram Y)) a

/-- **The trace of the left leg of the chart of the host letters** (Lemma 15.17): `tr L_b = conj(η_b) / conj(c_S)`. -/
theorem cellMidL_trace (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    (cellMidL Y (cellLegL Y Y.jHostChartW) b).trace =
      (star (cSY))⁻¹ * star (pairStateBlock Y (hostWireUnit Y) b) := by
  rw [cellMidL_eq_padLetter Y b, ComplexRecordData.padLetter, Matrix.trace_kronecker, Matrix.trace_transpose,
    Matrix.trace_one, Fintype.card_unit, Nat.cast_one, mul_one]
  exact cellLegRChart_trace Y b

set_option maxHeartbeats 1600000 in
/-- **The middle action of the scaled legs at the copied point pair** (Lemma 15.17): with the action of
the legs with the pin moved, `Q_k = Σ_(a, b) (c E((a, b), k)) X_a ⊗ X_bᵀ`. -/
theorem middleAction_pinLegForm {w₀ : List (Fin (Charged.dLetters period))} {Hc : Type} [Fintype Hc]
    [DecidableEq Hc] (emb : Matrix (openedIdx S w₀) Hc ℂ) (hw : w₀ = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (k : Hc) :
    middleAction emb (fun x => c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (cast (congrArg (openedIdx S) hw) x)) k =
      ∑ ab : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)),
        (c * cellRowE Y emb hw ab k) • (cellLegRChart Y Y.jHostChartW ab.1 ⊗ₖ
          ComplexRecordData.padLetter (cellLegRChart Y Y.jHostChartW ab.2)ᵀ) := by
  unfold middleAction
  exact (sum_pin_reindex (cellPinProdE Y hw) (fun x => emb x k) _ (cellPairPt S)
    (fun ab => (c • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) ab.1) ⊗ₖ
      cellMidL Y (cellLegL Y Y.jHostChartW) ab.2) (fun x => cellPinAct_legForm Y hw c x)).trans
    (Finset.sum_congr rfl fun ab _ =>
      smul_kron_congr _ c _ _ _ _ (cellLegRChart_pinch Y ab.1) (cellMidL_eq_padLetter Y ab.2))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
