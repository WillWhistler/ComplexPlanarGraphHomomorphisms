module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradePoints
public import SymPlGH.Evaluation.Odd.Record.PadGradePoints
public import SymPlGH.Evaluation.Odd.Structure.RangePoints
public import SymPlGH.Evaluation.Odd.Structure.PointActs
public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Odd.Chains.BimWordsRows
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The grade idempotents of the code of each probe at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the code of the maximal anchored expectation is spanned by its atoms),
Lemma 15.17 (the grade points of the codes; on the diagonal pairs `(i, i)` the group
algebra of the grades of `H`, spanned by the splits of `p_i`).

On the square of the probe of each shore at the cell, for the code as a range Frobenius algebra
(`cellGradeRF`, product `r^(1/2) μ`, unit `r^(-1/2)` times the cup):

* `cellGradeRF_mul_reads`, `cellGradeRF_unit_reads`: the padding reads its product and its unit;
* `cellGradeReadPts`: the read points of the range of the code projection;
* `cellGradeRF_ptMul_comm`: the product of the code is commutative on the read points;
* `cellGrade_exists_idempotents`: **the read points have minimal idempotents summing to the unit of the code**;
* `cellGradeCount`, `cellGradeIdem`: a choice of them, the grade points `e_a` of the probe, with their laws
  (`cellGradeIdem_mem`, `_sum`, `_orth`, `_idem`, `_ne_zero`, `_min`); `cellGradeRF_star_mem`: the read points are
  closed under the conjugate points; `cellGradeIdem_ptAct_adjoint`: **the grade points act by self-adjoint maps**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (ReadsL₂)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre Notation.actc Notation.ExtC RNatCell.Notation.SPad Notation.XoC RNatCell.Notation.PMul_PUnit₀
  Notation.DagW Notation.WdC Notation.Pb RNatCell.Notation.GCap RNatCell.Notation.GComp

variable (d : FineCodeData M.X S.charts.right S.charts.left)

open scoped RNatCell.Notation.GE RNatCell.Notation.At RNatCell.Notation.IF_IT_etc RNatCell.Notation.GMul
  RNatCell.Notation.SPadT RNatCell.Notation.RF RNatCell.Notation.UF_UT

/-- **The padding reads the product of the code of each probe.** -/
theorem cellGradeRF_mul_reads (b : Bool) :
    ∃ Mm, ReadsL₂ (PaddingPresentations.tensor (SPadT) (SPadT)) (SPadT) ((RF) b).mul Mm := by
  cases b with
  | false =>
    have a := PaddingPresentations.readsL₂_isoRangeMul (PaddingPresentations.tensor (SPad false) (SPad false))
      (Coord.copyAlgebra (At false).G) (IF) (CF)
    have a' := PaddingPresentations.readsL₂_smul ((Real.sqrt ((At) false).r : ℝ) : ℂ) a
    exact ⟨_, a'⟩
  | true =>
    have a := PaddingPresentations.readsL₂_isoRangeMul (PaddingPresentations.tensor (SPad true) (SPad true))
      (Coord.copyAlgebra (At true).G) (IT) (CT)
    have a' := PaddingPresentations.readsL₂_smul ((Real.sqrt ((At) true).r : ℝ) : ℂ) a
    exact ⟨_, a'⟩

/-- **The padding reads the unit of the code of each probe.** -/
theorem cellGradeRF_unit_reads (b : Bool) :
    ∃ U : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (SPadT).Xo,
      ReadsL₂ (PaddingPresentations.unit (SPad b).left_cancel (SPad b).right_cancel) (SPadT) ((RF) b).unit U := by
  cases b with
  | false =>
    have a' := PaddingPresentations.readsL₂_smul ((Real.sqrt ((At) false).r : ℝ) : ℂ)⁻¹ (UF)
    exact ⟨_, a'⟩
  | true =>
    have a' := PaddingPresentations.readsL₂_smul ((Real.sqrt ((At) true).r : ℝ) : ℂ)⁻¹ (UT)
    exact ⟨_, a'⟩

/-- **The read points of the range of the code projection of each probe.** -/
abbrev cellGradeReadPts (b : Bool) : Submodule ℂ (𝟙_ _ ⟶ Pb ⊗ Pb) :=
  PaddingPresentations.readPoints (SPadT) (SPad b).left_cancel (SPad b).right_cancel ((RF) b).e

open scoped RNatCell.Notation.RP

/-- **The product of the code of each probe is commutative on its read points.** -/
theorem cellGradeRF_ptMul_comm (b : Bool) :
    ∀ x ∈ (RP) b, ∀ y ∈ (RP) b, ptMul ((RF) b).mul x y = ptMul ((RF) b).mul y x := by
  intro x hx y hy
  obtain ⟨hxe, X, hX⟩ := hx
  obtain ⟨hye, Y, hY⟩ := hy
  have hc := cellGrade_ptMul_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw d b hX hY hxe hye
  have e := ptMul_comm_smul ((Real.sqrt ((At) b).r : ℝ) : ℂ) hc
  exact e

/-- **The read points of the code of each probe have minimal idempotents summing to the unit of the code**: the
grade points of the probe. -/
theorem cellGrade_exists_idempotents (b : Bool) :
    ∃ (k : ℕ) (e : Fin k → (𝟙_ _ ⟶ Pb ⊗ Pb)), (∀ i, e i ∈ (RP) b) ∧ ∑ i, e i = ((RF) b).unit ∧
      (∀ i j, i ≠ j → ptMul ((RF) b).mul (e i) (e j) = 0) ∧ (∀ i, ptMul ((RF) b).mul (e i) (e i) = e i) ∧
      (∀ i, e i ≠ 0) ∧ ∀ i, ∀ x ∈ (RP) b, ∃ c : ℂ, ptMul ((RF) b).mul (e i) x = c • e i := by
  have am := cellGradeRF_mul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw d b
  obtain ⟨Mm, hm⟩ := am
  have au := cellGradeRF_unit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw d b
  obtain ⟨U, hu⟩ := au
  have hcomm := cellGradeRF_ptMul_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw d b
  have := ReadWords.word_finiteDimensional _ (𝟙_ _) (Pb ⊗ Pb)
  have a := PaddingPresentations.exists_read_grade_idempotents (SPadT) (SPad b).left_cancel (SPad b).right_cancel
    ((RF) b) hm hu hcomm (fun f h => ReadWords.eq_zero_of_comp_adjoint f h)
  exact a

/-- **The number of grade points of the probe of each shore.** -/
def cellGradeCount (b : Bool) : ℕ :=
  Classical.choose (cellGrade_exists_idempotents M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw d b)

/-- **The grade points `e_a` of the probe of each shore**: minimal idempotents of the read points of its code. -/
def cellGradeIdem (b : Bool) :
    Fin (cellGradeCount M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b) →
      (𝟙_ _ ⟶ Pb ⊗ Pb) :=
  Classical.choose (Classical.choose_spec (cellGrade_exists_idempotents M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
    pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b))

open scoped RNatCell.Notation.EI

end SymPlGH.Evaluation.Odd.Record
