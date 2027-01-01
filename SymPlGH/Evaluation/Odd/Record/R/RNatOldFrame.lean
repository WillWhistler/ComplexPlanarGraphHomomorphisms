module

public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyFrame
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Evaluation.Frames.PaletteMonoidalBank
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Evaluation.Odd.Fine.PalettePairWords
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The frame of the outer codes inside the placement of the extended family

Lemma 13.19 (the regular frame of a family of codes; the old codes beside the new ones; one
physical boundary at the palette), Lemma 15.17 (the lifted codes and the old codes form one family; the old
reference sits inside the extended one).

At a placement of the new codes (`FrobNewCodes.Placement`), the extended family is placed by ranges with the outer
codes on their class charts (`familyRanges`). For a word of sorts of the outer codes, the ambient word of the old word
of the sorts in the extended family is the frame cable of the outer codes with an empty word at its end: the two have
the same length (`len_wordAmb_oldWord`), the same shores and currents (`shores_wordAmb_oldWord`,
`currents_wordAmb_oldWord`), and the chart of the old word is the frame cable chart of the outer codes read on the
points of the old word as tuples (`wordChart_oldWord`). So a member at the frame of the outer codes is a member at the
old word of the extended family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart frameCableWord frameCableChart shores_frameCableWord_succ
  currents_frameCableWord_succ)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

namespace Placement

variable {N : FrobNewCodes S} (Np : N.Placement)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

open scoped Notation.Cr

/-- **The ambient word of the old word of a word of outer sorts has the length of the frame cable of the outer
codes.** -/
theorem len_wordAmb_oldWord : ∀ {n : ℕ} (s : Fin (n + 1) → Bool),
    len ((Cr).wordAmb (CopyFrame.oldWord N.τ s)) = len (frameCableWord fun i => outerCodeWord D period (s i))
  | 0, _ => rfl
  | _ + 1, s => congrArg (len (outerCodeWord D period (s 0)) + ·) (len_wordAmb_oldWord (fun i => s i.succ))

/-- **The shores of the frame cable of the outer codes are those of the ambient word of the old word.** -/
theorem shores_wordAmb_oldWord : ∀ {n : ℕ} (s : Fin (n + 1) → Bool),
    shores (frameCableWord fun i => outerCodeWord D period (s i)) ∘
        Fin.cast (len_wordAmb_oldWord Np xfer roots C conj keep s) =
      shores ((Cr).wordAmb (CopyFrame.oldWord N.τ s))
  | 0, s => shores_empty_right_cast' (outerCodeWord D period (s 0))
  | _ + 1, s => by
    rw [shores_frameCableWord_succ]
    change _ = shores (.tensor (outerCodeWord D period (s 0))
      ((Cr).wordAmb (CopyFrame.oldWord N.τ (fun i => s i.succ))))
    rw [shores_tensor, ← shores_wordAmb_oldWord (fun i => s i.succ)]
    exact Fine.append_comp_castRight _ _ _

/-- **The currents of the frame cable of the outer codes are those of the ambient word of the old word.** -/
theorem currents_wordAmb_oldWord : ∀ {n : ℕ} (s : Fin (n + 1) → Bool),
    currents (frameCableWord fun i => outerCodeWord D period (s i)) ∘
        Fin.cast (len_wordAmb_oldWord Np xfer roots C conj keep s) =
      currents ((Cr).wordAmb (CopyFrame.oldWord N.τ s))
  | 0, s => currents_empty_right_cast' (outerCodeWord D period (s 0))
  | _ + 1, s => by
    rw [currents_frameCableWord_succ]
    change _ = currents (.tensor (outerCodeWord D period (s 0))
      ((Cr).wordAmb (CopyFrame.oldWord N.τ (fun i => s i.succ))))
    rw [currents_tensor, ← currents_wordAmb_oldWord (fun i => s i.succ)]
    exact Fine.append_comp_castRight _ _ _

/-- **The chart of the old word of a word of outer sorts is the frame cable chart of the outer codes**, read on the
points of the old word as tuples. -/
theorem wordChart_oldWord : ∀ {n : ℕ} (s : Fin (n + 1) → Bool),
    (frameCableChart (fun i => outerCodeWord D period (s i)) (fun i => outerCodeChart S.charts (s i))).submatrix
        (fun pins => pins ∘ Fin.cast (len_wordAmb_oldWord Np xfer roots C conj keep s).symm)
        (CopyFrame.tupWord S.outer N.G N.mixed s) =
      (Cr).wordChart (CopyFrame.oldWord N.τ s)
  | 0, s => by
    change _ = (Cr).wordChart (Sum.inl (s 0) :: [])
    have hc : (Cr).codeChart (Sum.inl (s 0)) = outerCodeChart S.charts (s 0) := Matrix.mul_one _
    rw [CodeRanges.wordChart_cons, CodeRanges.orderedProductChart_wordChart_nil_right, hc]
    change _ = orderedProductChart (n := 1) (m := 0) (outerCodeChart S.charts (s 0)) (emptyChart q)
    rw [← Fine.chart_emptyRight]
    ext pins x
    rfl
  | _ + 1, s => by
    change _ = (Cr).wordChart (Sum.inl (s 0) :: CopyFrame.oldWord N.τ (fun i => s i.succ))
    have hc : (Cr).codeChart (Sum.inl (s 0)) = outerCodeChart S.charts (s 0) := Matrix.mul_one _
    rw [CodeRanges.wordChart_cons, hc, ← wordChart_oldWord (fun i => s i.succ)]
    ext pins x
    rfl

end Placement

end FrobNewCodes

end SymPlGH.Evaluation.Odd.Record
