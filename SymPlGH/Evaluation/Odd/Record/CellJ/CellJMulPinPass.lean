module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinRead
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarriesPin
public import SymPlGH.Evaluation.Odd.Chains.PtReadPassKeep
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the product restricts to the code at the copied pin (Lemma 15.17)

Lemma 15.17 (the passage of the pair through the third letter keeps J; one position at both
ends of a letter), Lemma 15.17.

For a code on the word of two host letters with projection `e`, product `(e ⊗ e) ≫ pairMidMul r_(J,C) 𝟙 μ_C μ_C`, and
`r_(J,C)` keeping the range of `e` on its pair output (`hJP`), the passage `P = jMulPass` of the form
restricts at the copied pin to its compression `jMulQ` by the rows of the isometry of the code at `t₀`
(`jMulPass_hq`, the premise `hq` of `jHostChartW_carries_of_code_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF

/-- The conjugate of an idempotent range is idempotent. -/
theorem probeConjR_idem {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hRR : R ≫ R = R) : probeConjR Y R ≫ probeConjR Y R = probeConjR Y R :=
  InducedCategory.hom_ext (conj_idem_retract (tensorHom_retract (probeIncl_adjS Y) (probeIncl_adjS Y)) hRR)

set_option maxHeartbeats 2500000 in
/-- **The rows of the conjugated ranges followed by the merged pins absorb the range on the passed pair.** -/
theorem jMulPinN_row {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (V W : (cellPtRead Y).ι ((XW) ⊗ (XW)))
    (c : openedIdx S (keptWord Y Y.jWord) × openedIdx S (keptWord Y Y.jWord)) :
    jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt ((XW) ⊗ (XW)) ((XW) ⊗ (XW)) V W) c =
      ∑ V', (cellPtRead Y).rd (probeConjR Y R) (cellPairPt S, V) (cellPairPt S, V') *
        jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt ((XW) ⊗ (XW)) ((XW) ⊗ (XW)) V' W) c := by
  have hw2 : (cellPtRead Y).wire ((XW) ⊗ (XW)) := (cellPtRead Y).wire_tensor (jHostWire_wire Y) (jHostWire_wire Y)
  have hRR' : (probeConjR Y R ⊗ₘ probeConjR Y R).hom ∈ (EActY).actual :=
    tensor_actual (probeConjR_actual Y hR) (probeConjR_actual Y hR)
  have hab := tensorHom_whiskerRight_idem (probeConjR_idem Y hRR) (probeConjR Y R)
  unfold jMulPinN
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(cellPtRead Y).rd_row_of_whiskerRight (X := (XW) ⊗ (XW)) (Y := (XW) ⊗ (XW)) hw2 hRR'
    (probeConjR_actual Y hR) hab (cellPairPt S) V W, Finset.sum_mul]
  exact Finset.sum_congr rfl fun V' _ => by ring

/-- **The passage `r_(J,C)` on the wire twins, after the range on its pair input, is kept by the range of the probes
on the first output and the range on the pair output** (Lemma 15.17), from `hJP` at the host letters. -/
theorem probePair3_keep {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) :
    ((probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y) ≫ (probeRange Y ⊗ₘ probeConjR Y R) =
      (probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y := by
  have hS : ((probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y) ≫ ((probeAdjS Y ≫ probeIncl Y) ⊗ₘ probeConjR Y R) =
      (probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y :=
    InducedCategory.hom_ext (conj_passKeep (inclTF) (adjTF) (probeIncl_adjS Y) R (Pair3Y) hJP)
  have hr : probeRange Y = probeAdjS Y ≫ probeIncl Y := congrArg (· ≫ probeIncl Y) (probeAdjS_eq Y)
  exact (congrArg (fun f => ((probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y) ≫ (f ⊗ₘ probeConjR Y R)) hr).trans hS

/-- **The passage of the form is fixed by the range on the passed pair at the copied pin.** -/
theorem pairMidPass_jMul_fix {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (a b : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW))
    (c : openedIdx S (keptWord Y Y.jWord) × openedIdx S (keptWord Y Y.jWord)) :
    ∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), (cellPtRead Y).rd (probeConjR Y R)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b.1 b.2) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b'.1 b'.2) *
        (cellPtRead Y).pairMidPass (probeConjPair3 Y) (jMulPinN Y R) (cellPairPt S) a b' c =
      (cellPtRead Y).pairMidPass (probeConjPair3 Y) (jMulPinN Y R) (cellPairPt S) a b c :=
  (cellPtRead Y).pairMidPass_fix (X₁ := XW) (X₂ := XW) (jHostWire_wire Y) (jHostWire_wire Y)
    (probeConjPair3_actual Y) (probeConjR_actual Y hR) (probeRange_actual Y) (cellPairPassMat_unitary' Y (XW))
    (cellPairPt S) (probeRange_cut_fix Y) (probeConjR_idem Y hRR) (probePair3_keep Y hJP) (jMulPinN Y R)
    (jMulPinN_row Y hR hRR) a b c

/-- The range of the code conjugated by the adjoint of the probes is the conjugated range. -/
theorem probeConj_eq_probeConjR {e : Y.jWord ⟶ Y.jWord}
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord} (he : e.hom = R) :
    probeConj Y e = probeConjR Y R :=
  InducedCategory.hom_ext ((congrArg (fun x => (x ⊗ₘ x) ≫ e.hom ≫ ((inclTF) ⊗ₘ (inclTF))) (adjoint_inclTF Y)).trans
    (congrArg (fun z => ((adjTF) ⊗ₘ (adjTF)) ≫ z ≫ ((inclTF) ⊗ₘ (inclTF))) he))

/-- **The compression of the passage of the form by the rows of the code at the copied pin.** -/
def jMulQ {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u)
    (R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) :
    Matrix (openedIdx S (keptWord Y Y.jWord) × K.codeR.H) (K.codeR.H × openedIdx S (keptWord Y Y.jWord)) ℂ :=
  fun p r => ∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW),
    (∑ v, K.embR ((cellPinProdE Y hw).symm v) r.1 *
      jMulPass Y K R hw ((cellPinProdE Y hw) p.1, (cellPairPt S, b')) (v, (cellPinProdE Y hw) r.2)) *
    star (K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b')) p.2)

set_option maxHeartbeats 9000000 in
/-- **The passage of the form restricts to the code at the copied pin** (Lemma 15.17): the premise `hq` of
`jHostChartW_carries_of_code_pin` with `qJ = jMulQ`, for a code whose projection is the range `R` and with `r_(J,C)`
keeping that range on its pair output. -/
theorem jMulPass_hq {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (he : e.hom = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (a b : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ : K.codeR.H)
    (w : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))) :
    ∑ v, K.embR ((cellPinProdE Y hw).symm v) y₁ * jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, b)) (v, w) =
      ∑ y, jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, (cellPinProdE Y hw).symm w) *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y := by
  set F : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW) → ℂ := fun b' =>
    ∑ v, K.embR ((cellPinProdE Y hw).symm v) y₁ * jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, b')) (v, w)
    with hFdef
  have hF : ∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), (cellPtRead Y).rd (probeConjR Y R)
      (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b.1 b.2) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b'.1 b'.2) *
      F b' = F b := by
    simp only [hFdef, jMulPass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pairMidPass_jMul_fix Y hR hRR hJP a b, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by ring
  have hG : ∀ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW),
      ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y *
        star (K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b')) y) =
      (cellPtRead Y).rd (probeConjR Y R)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b.1 b.2) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b'.1 b'.2) := by
    intro b'
    have h := jWord_embR_range_prodE Y K hw (cellPairPt S) (cellPairPt S) b b'
    rw [Matrix.mul_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id] at h
    rw [h, probeConj_eq_probeConjR Y he]
  have hR' : ∑ y, jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, (cellPinProdE Y hw).symm w) *
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y =
      ∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), F b' *
        ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y *
          star (K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b')) y) := by
    unfold jMulQ
    simp only [Equiv.apply_symm_apply]
    change ∑ y, (∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), F b' *
        star (K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b')) y)) *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y = _
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine (hF.symm.trans (Finset.sum_congr rfl fun b' _ => ?_)).trans hR'.symm
  exact (mul_comm _ _).trans (congrArg (F b' * ·) (hG b').symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
