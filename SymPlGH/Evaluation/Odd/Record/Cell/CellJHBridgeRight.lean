module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight2
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight3
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the cut code at the copied pin is the passage of the form (Lemma 15.17)

See Section 15.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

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
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF Notation.X2 Notation.PBY
  Notation.WlY

/-- **A fourfold sum whose two inner indices are contracted to a kernel** is the sum of the second weight against
the first weight contracted with the kernel. -/
theorem sum_four_contract {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (P : α → ℂ) (Q : β → ℂ)
    (H : α → β → γ → δ → ℂ) (c : γ → δ → ℂ) (L : α → β → ℂ) (hc : ∀ x y, ∑ z, ∑ w, H x y z w * c z w = L x y) :
    ∑ x, ∑ y, ∑ z, ∑ w, P x * Q y * H x y z w * c z w = ∑ y, Q y * ∑ x, P x * L x y := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, P x * Q y * H x y z w * c z w = ∑ x, ∑ y, P x * Q y * L x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ y, ∑ x, P x * Q y * L x y := Finset.sum_comm
    _ = ∑ y, Q y * ∑ x, P x * L x y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}
set_option maxHeartbeats 16000000 in
/-- **The bridge of the two passages of the product at the copied pin** (Lemma 15.17): the
compression `jMulQ` of the passage of the form, contracted with the rows of the code at the copied pin on its row
index and with the columns of the code on its column index, is `a c_S⁻²` times the compressed passage of the opened
code through the first wire twin, contracted alike, the second factor at the copied pin. -/
theorem jMulQ_bridge (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (he : e.hom = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom)
    (hB : (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y) ≫
        ((hostWireIncl Y probeLetters).hom ▷ Detectors.Alpha.aread (LObjY) Y.jWord) =
      (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫
        (Detectors.Alpha.aread (LObjY) Y.jWord ◁ (hostWireIncl Y probeLetters).hom) ≫
          (hostCable Y Pp ((AlphY).rword probeLetters)).hom)
    (LPf : Fin (Charged.dLetters period) →
      Matrix (Fin q × openedIdx S (keptWord Y Y.jWord)) (openedIdx S (keptWord Y Y.jWord) × Fin q) ℂ)
    (hLP : ∀ b, LPf (wireDLetter period b) = letterPassA Y Pp b (wireDLetter period b))
    (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
        ∑ w, K.embR w y₂ * jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
      K.a * ((cSY) * (cSY))⁻¹ * ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
        ∑ w₁, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (w₁, a.2))) y₂ *
          reindexCarrierPassage (cellKeptEquiv Y (XW)).symm
            (passCompress K.embR (listCable LPf (keptWord Y (XW)))) (a.1, y) (y₁, w₁) := by
  set ψ := jWordCodeCol Y K y₁ with hψ
  set φ : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ := fun w₁ =>
    jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2) with hφdef
  set Lq : Fine.wordTy (YB) ((CBaseY) (XW)) → Fine.wordTy (YB) ((CBaseY) (X2)) → ℂ := fun c V₀ =>
    ∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c V₀)
      (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) * (ψ V * φ w₁) with hLq
  have hcoord : ∀ y (c b : Fine.wordTy (YB) ((CBaseY) (XW))),
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (c, b))) y =
        jWordCodeCol Y K y ((cellPtRead Y).pt (XW) (XW) c b) := by
    intro y c b
    have h := jWord_prodE_coord Y hw (cellPairPt S) c b
    exact congrArg (fun z => K.embR z y) ((Equiv.symm_apply_eq _).2 h.symm).symm
  rw [jMulQ_contract_two Y K hR hRR he hJP hw v a y₁ y₂]
  congr 1
  -- the right side through the host cable
  have hcoord' : ∀ y (p : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)),
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, p)) y =
        jWordCodeCol Y K y ((cellPtRead Y).pt (XW) (XW) p.1 p.2) :=
    fun y p => hcoord y p.1 p.2
  simp only [hcoord']
  have hRd := compressCable_read Y K Pp LPf hLP ((cellPtRead Y).pt (XW) (XW) v.1 v.2) a.1 y₁ φ
  simp only [hφdef] at hRd
  rw [hRd]
  have hφ1 : ∀ w', ∑ w, (cellPtRead Y).passCut (WlY) (cellPairPt S) (cellPairPt S) w' w * φ w = φ w' := by
    intro w'
    have h := jWordCode_pin_fix_left Y K hw w' a.2 y₂
    simp only [hcoord'] at h
    exact h
  have hφ2 : ∀ w, ∑ w', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, w) (cellPairPt S, w') * φ w' = φ w :=
    fun w => jWordCodeCol_probe_fix Y K hw y₂ a.2 w
  have hC := hostCableHat_actual Y K Pp
  refine Eq.trans ?_ (Fintype.sum_eq_single (cellPairPt S) ?_).symm
  swap
  · intro t ht
    simp only [hostCable_entry_hat Y Pp]
    exact hostCableHat_off_pin Y K Pp hC ht a.1 ((cellPtRead Y).pt (XW) (XW) v.1 v.2) y₁ φ hφ1
  simp only [hostCable_entry_hat Y Pp]
  -- the copied pin: the cable is `r_(J,C)`, its first letter returns literally, the projection on the pair is absorbed
  have hcols : ∀ x y', ∑ z, ∑ w, (cellPtRead Y).rd (hostCableHat Y Pp) (cellPairPt S, (cellPtRead Y).pt (WlY) (X2) x y')
      (cellPairPt S, (cellPtRead Y).pt (X2) (WlY) z w) * (ψ z * φ w) = Lq x y' := fun x y' =>
    (probePair3_cols Y hR he K Pp hC hB x y' y₁ φ hφ2).symm
  have hrow : ∀ y', ∑ x, (cellPtRead Y).pass (WlY) (a.1, cellPairPt S) (cellPairPt S, x) * Lq x y' = Lq a.1 y' := by
    intro y'
    refine probe_row_pass_fix Y (fun x => Lq x y') (fun x => ?_) a.1
    simp only [hLq, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun V _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => ?_))
    rw [← probeConjPair3_row_fix Y x y' ((cellPtRead Y).pt (X2) (XW) V w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have e1 := sum_four_contract (fun x => (cellPtRead Y).pass (WlY) (a.1, cellPairPt S) (cellPairPt S, x))
    (fun y' => pairReadAll Y e (cellPairPt S, (cellPtRead Y).pt (XW) (XW) v.1 v.2) (cellPairPt S, y'))
    (fun x y' z w => (cellPtRead Y).rd (hostCableHat Y Pp) (cellPairPt S, (cellPtRead Y).pt (WlY) (X2) x y')
      (cellPairPt S, (cellPtRead Y).pt (X2) (WlY) z w)) (fun z w => ψ z * φ w) Lq hcols
  have e2 : ∑ y', pairReadAll Y e (cellPairPt S, (cellPtRead Y).pt (XW) (XW) v.1 v.2) (cellPairPt S, y') *
      Lq a.1 y' = ∑ y', pairReadAll Y e (cellPairPt S, (cellPtRead Y).pt (XW) (XW) v.1 v.2) (cellPairPt S, y') *
        ∑ x, (cellPtRead Y).pass (WlY) (a.1, cellPairPt S) (cellPairPt S, x) * Lq x y' :=
    Finset.sum_congr rfl fun y' _ => congrArg (_ * ·) (hrow y').symm
  exact ((probePair3_cols_rhat_fix Y K hR hRR he hJP hw v a y₁ y₂).symm.trans e2).trans e1.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
