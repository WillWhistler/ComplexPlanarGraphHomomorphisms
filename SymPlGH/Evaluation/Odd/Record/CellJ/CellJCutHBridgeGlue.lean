module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The bridge of the passage of the form and the passage of the cut code at the copied pin (Lemma 15.17)

See Lemma 15.17.

`RNatCell.jCutSort_hbridge`: the premise `hbridge` of `jCutSort_placeAction_at`, from `r_(J,C)` keeping the cut range
on its pair output (`hJP`), `r_(J,C)` carried to the host cable of the cut letter passages after the cut range (`hB`,
B2) and the pin passage of the opened code literal at the copied pin (`hL`).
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
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y Notation.RawY
  Notation.X2

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) (hper : 2 < period)

open scoped Notation.DtC_KC

set_option maxRecDepth 8000 in
/-- **The premise `hbridge` of `jCutSort_placeAction_at`** (Lemma 15.17): the compression `jMulQ` of the
passage of the form of the cut code, contracted with the rows of the code at the copied pin and with its columns,
is the scaled passage of the opened cut code through the pin and the first wire twin, contracted alike. -/
theorem jCutSort_hbridge (i : Fin 2) (hw : ((DtC) (RNatSort.comp i)).word = keptWord Y (X2))
    (hJP : (((JCRY Dm) ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ (JCRY Dm)) =
        ((JCRY Dm) ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hB : ((JCRY Dm) ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y) ≫
        ((hostWireIncl Y probeLetters).hom ▷ Detectors.Alpha.aread (LObjY) Y.jWord) =
      ((JCRY Dm) ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫
        (Detectors.Alpha.aread (LObjY) Y.jWord ◁ (hostWireIncl Y probeLetters).hom) ≫
          (hostCable Y (Y.jCutLetterPasses Dm n h hE) ((AlphY).rword probeLetters)).hom)
    (hL : ∀ k g u, successiveCarrierPassage (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
        ((DtC) (RNatSort.comp i)).emb false)ᴴ
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb true)ᴴ (cellPairPt S, k) (g, u) =
      if k = g ∧ u = cellPairPt S then 1 else 0) :
    ∀ (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : (KC).codeR.H),
      ∑ y, (KC).embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * jMulQ Y (KC) (JCRY Dm) hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
        ∑ y, (KC).embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * ((Y.jScale n * ((cSY) ^ 2)⁻¹) • cellPinOnPass Y hw ((DtC) (RNatSort.comp i)))
            ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) := by
  intro v a y₁ y₂
  have hR : (JCRY Dm) ∈ (EActY).actual := h.2.2.1
  have hlaws := h.2.1
  have hRR : (JCRY Dm) ≫ (JCRY Dm) = (JCRY Dm) := by with_reducible_and_instances exact hlaws.idem
  have he : (Y.jCutCode Dm n h).e.hom = (JCRY Dm) := Eq.refl (JCRY Dm)
  have hLP := fun b => sortOpened_letterPassA_wire Y (Y.jCutSortCodeOld Dm n h hs hE) hper b
  have hb := jMulQ_bridge Y (KC) hR hRR he hJP hw (Y.jCutLetterPasses Dm n h hE) hB
    ((DtC) (RNatSort.comp i)).letterPassA hLP v a y₁ y₂
  have hcomp : ((DtC) (RNatSort.comp i)).wordCable (keptWord Y (XW)) =
      passCompress (KC).embR (listCable ((DtC) (RNatSort.comp i)).letterPassA (keptWord Y (XW))) :=
    ((DtC) (RNatSort.comp i)).wordCable_eq_compress (keptWord Y (XW)) (wireKept_kept _)
  have hsc : Y.jScale n * ((cSY) ^ 2)⁻¹ = (KC).a * ((cSY) * (cSY))⁻¹ := by rw [sq]; rfl
  have hrow : ∀ y, ∑ w, (KC).embR w y₂ * ((Y.jScale n * ((cSY) ^ 2)⁻¹) •
      cellPinOnPass Y hw ((DtC) (RNatSort.comp i))) ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
      (KC).a * ((cSY) * (cSY))⁻¹ * ∑ w₁, (KC).embR ((cellPinProdE Y hw).symm (cellPairPt S, (w₁, a.2))) y₂ *
        reindexCarrierPassage (cellKeptEquiv Y (XW)).symm
          (passCompress (KC).embR (listCable ((DtC) (RNatSort.comp i)).letterPassA (keptWord Y (XW)))) (a.1, y)
            (y₁, w₁) := by
    intro y
    have hc := cellPinOnPass_contract_pin Y ((DtC) (RNatSort.comp i)) hw hL (fun w => (KC).embR w y₂) a y y₁
    simp only [Matrix.smul_apply, smul_eq_mul, hsc]
    rw [← hcomp]
    simp only [mul_left_comm _ ((KC).a * ((cSY) * (cSY))⁻¹), ← Finset.mul_sum]
    exact congrArg ((KC).a * ((cSY) * (cSY))⁻¹ * ·) hc
  refine hb.trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_))
  exact (mul_left_comm _ _ _).trans (congrArg (_ * ·) (hrow y).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
