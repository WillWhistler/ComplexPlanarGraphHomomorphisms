module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank

/-!
# The outer codes and the charged letters as palette frame data (Theorem 15.11)

Section 15 (`F := F_K` is the joint old opening of Theorem 15.11; the actual opened maps are composites of
openings of actual maps of the palette natural for the passages of the reference), Theorem 15.11 (the passages of the
outer codes through every charge object), Lemmas 13.19 and 13.28.

At a support pair, the outer codes on their class charts and the charged letters on their pins are palette frame data of
the local palette (`outerFrameData`): codes and letters placed by isometric charts whose identities are members. The
passages of the outer codes through the charged letters are members (`outerFrameData_slotPasses`: the charged passages
of Theorem 15.11, `chargedPass_mem`), and the bank has finitely many rays at every pair of words at finite raw type.
So for every sort of slots the frame matrices realized on the palette with scalars of the field form a frame bank
(`outerFrameBank`): the frame of the outer codes beside a word of charged letters is the opening of the word by the
joint old reference, and the bank members are its actual opened maps. The frame product and unit of the outer codes on
any slots are members (`outerFrame_mul`, `outerFrame_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct frameCableWord frameCableChart)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

include xfer roots in
/-- **The frame product of the outer codes on any slots is a member** (Lemma 13.28 and Theorem 15.11): the COPY
products of the two outer codes interleaved by their crossings (the self-passages and the literal mixed exchange). -/
theorem outerFrame_mul {N : ℕ} (sort : Fin (N + 1) → Bool) :
    S.outer.frameMul sort ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (frameCableWord (fun i => outerCodeWord D period (sort i))))
        (shores (frameCableWord (fun i => outerCodeWord D period (sort i)))))
      (shores (frameCableWord (fun i => outerCodeWord D period (sort i))))
      (Fin.append (currents (frameCableWord (fun i => outerCodeWord D period (sort i))))
        (currents (frameCableWord (fun i => outerCodeWord D period (sort i)))))
      (currents (frameCableWord (fun i => outerCodeWord D period (sort i))))
      (orderedProductChart (frameCableChart (fun i => outerCodeWord D period (sort i))
          (fun i => outerCodeChart S.charts (sort i)))
        (frameCableChart (fun i => outerCodeWord D period (sort i)) (fun i => outerCodeChart S.charts (sort i))))
      (frameCableChart (fun i => outerCodeWord D period (sort i)) (fun i => outerCodeChart S.charts (sort i))) :=
  SymPlGH.Record.Direct.currentCodeMapBank_frameMul S.outer (outerCodeWord D period) (outerCodeChart S.charts)
    (outerCodeChart_iso S.charts) (outerCode_wire xfer S.charts) (outerCode_mul xfer S.charts roots)
    (outerCode_cross xfer S.charts S.hL S.hR) sort

end SymPlGH.Evaluation.Odd.Record
