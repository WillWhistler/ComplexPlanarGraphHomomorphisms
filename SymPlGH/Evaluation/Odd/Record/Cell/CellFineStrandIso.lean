module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The premise `hiso` of the matching cut on the strand from the realized fine host (Lemmas 15.16 and 15.17)

Lemma 15.17 (the positive bends of the opened carriers are standard for the canonical module traces), Lemma 15.16
(`Θ := G^*`, `G` a scaled isometry).

* `PtRead.chartAt_gram`, `trace_transpose_submatrix_gram`: the trace form of the turned charts at a point is the
  Gram of the chart there;
* `RNatCell.strandGram_eq_probeRange`: **the trace form of the legs on the strand is the reading of the range of the
  realization of the two probes at the copied point pair** (the Gram of the chart of the host letters, whose initial
  projection is the position times that range, `jHostChartW_comp_adjoint`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **The trace form of the turned chart at a point is the Gram of the chart there.** -/
theorem chartAt_gram {H W Wv : C} (χ : H ⟶ W ⊗ Wv) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt) (a a' : K.ι H) :
    ∑ y, ∑ y₁, star (K.chartAt χ σ t₀ a y y₁) * K.chartAt χ σ t₀ a' y y₁ =
      ∑ v, star (K.rd χ (t₀, v) (t₀, a)) * K.rd χ (t₀, v) (t₀, a') := by
  let f : K.ι (W ⊗ Wv) → ℂ := fun v => star (K.rd χ (t₀, v) (t₀, a)) * K.rd χ (t₀, v) (t₀, a')
  have e : ∀ y y₁, star (K.chartAt χ σ t₀ a y y₁) * K.chartAt χ σ t₀ a' y y₁ = f ((K.tens W Wv).symm (σ y₁, y)) :=
    fun _ _ => rfl
  simp only [e]
  calc ∑ y, ∑ y₁, f ((K.tens W Wv).symm (σ y₁, y))
      = ∑ y, ∑ x, f ((K.tens W Wv).symm (x, y)) :=
        Finset.sum_congr rfl fun y _ => σ.sum_comp (fun x => f ((K.tens W Wv).symm (x, y)))
    _ = ∑ x, ∑ y, f ((K.tens W Wv).symm (x, y)) := Finset.sum_comm
    _ = ∑ p : K.ι W × K.ι Wv, f ((K.tens W Wv).symm p) :=
        (Fintype.sum_prod_type (fun p => f ((K.tens W Wv).symm p))).symm
    _ = ∑ v, f v := (K.tens W Wv).symm.sum_comp f

end PtRead

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- **The trace form of transposed reindexed matrices** is the entrywise pairing. -/
theorem trace_transpose_submatrix_gram {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m m ℂ) (e : n ≃ m) :
    (((A.submatrix e e)ᵀ)ᴴ * (B.submatrix e e)ᵀ).trace = ∑ y : m, ∑ y₁ : m, star (A y y₁) * B y y₁ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  exact (Finset.sum_congr rfl fun i _ => e.sum_comp (fun y₁ => star (A (e i) y₁) * B (e i) y₁)).trans
    (e.sum_comp (fun y => ∑ y₁, star (A y y₁) * B y y₁))

namespace RNatCell

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY

/-- **The trace form of the legs on the strand is the reading of the range of the realization of the two probes at
the copied point pair** (Lemmas 15.16 and 15.17). -/
theorem strandGram_eq_probeRange (a a' : Y.strandIdx) :
    Y.strandGram a a' = (cellPtRead Y).rd (probeRangeY) (cellPairPt S, a) (cellPairPt S, a') := by
  have hpr : ∀ y y', (cellPtRead Y).rd (unitLeft (cellPosAW Y) (XW)) (cellPairPt S, y) (cellPairPt S, y') =
      if y = y' then 1 else 0 := fun y y' => rd_unitLeft_cellPosAW Y (xw_wire Y) y y'
  have hg := (cellPtRead Y).gram_eq_of_split (jHostChartW_actual Y) ((EActY).adjoint_mem (jHostChartW_actual Y))
    (unitLeft_cellPosAW_XW_actual Y) (probeRangeY_actual Y) (pairReadAll_adjoint Y (jHostChartW_actual Y))
    (jHostChartW_comp_adjoint Y) (cellPairPt S)
    (fun y y' => (hpr y y').trans (if_congr Iff.rfl rfl rfl)) a a'
  have ht := trace_transpose_submatrix_gram
    ((cellPtRead Y).chartAt Y.jHostChartW (Equiv.refl (Fin q × Unit)) (cellPairPt S) a)
    ((cellPtRead Y).chartAt Y.jHostChartW (Equiv.refl (Fin q × Unit)) (cellPairPt S) a')
    (cellWireLetterEquiv Y true).symm
  exact ht.trans (((cellPtRead Y).chartAt_gram Y.jHostChartW (Equiv.refl (Fin q × Unit)) (cellPairPt S) a a').trans
    hg)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
