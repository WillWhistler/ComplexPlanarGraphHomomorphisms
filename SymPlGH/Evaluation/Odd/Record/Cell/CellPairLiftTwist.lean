module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotTwistWords
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossing of the lift words of two codes from the slot conjugates of the second (Section 15)

See Section 15.

The slot conjugates `Q_g`, `l_g` of the range of the lift word of a code and of its passages through the word of
another are determined by their opened transports (`eq_of_openedTr`). Hence the double crossing of the lift words
(`PairLiftCore`) holds as soon as, for every slot permutation `g`, there are maps carried to the range and to the
passages by the twisted unitaries of their realization words (`TwCarried`) on which the double crossing is the
identity (`pairLiftCore_of_carried`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY Notation.UC Notation.WC

/-- **The double crossing of the lift words from carried slot conjugates** (Lemmas 13.27, 15.16 and 15.17): if for
every slot permutation `g` there are maps `Q_g`, `l_g` carried by the twisted unitaries to the range of the lift word
of the second code and to its passages through the word of the first, on which the double crossing of the lift words
is the identity, then the double crossing holds for all slot conjugates. -/
theorem pairLiftCore_of_carried {ct cs : Y.CellSortCode} (Lt : Y.CellLiftData ct) (Ls : Y.CellLiftData cs)
    (H : ∀ g : SlotPerm (S.outer.slotCount Y.O.sort), ∃ (Qg : (WC cs) ⟶ (WC cs))
      (lg : (WC cs) ⊗ (WC ct) ⟶ (WC ct) ⊗ (WC cs)),
      Y.TwCarried g Ls.Q.hom.hom Qg.hom.hom ∧
      Y.TwCarried g (Ls.U (WireTree.ofList (Y.sortList ct))).hom.hom lg.hom.hom ∧
      (Lt.Q ⊗ₘ Qg) ≫ Lt.U (WireTree.ofList (Y.sortList cs)) ≫ (Qg ⊗ₘ Lt.Q) ≫ lg ≫ (Lt.Q ⊗ₘ Qg) = Lt.Q ⊗ₘ Qg) :
    Y.PairLiftCore Lt Ls := by
  intro g Qg lg tQ tl
  obtain ⟨Qg₀, lg₀, cQ, cl, hcore⟩ := H g
  have eQ : Qg = Qg₀ := ObjectProperty.hom_ext _
    (eq_of_openedTr Y tQ (Y.openedTr_twist_words g (openedTr_of_act Y Ls.Q_act).1 cQ))
  have el : lg = lg₀ := ObjectProperty.hom_ext _
    (eq_of_openedTr Y tl (Y.openedTr_twist_words g (openedTr_of_act Y (Ls.U_act _)).1 cl))
  subst eQ el
  exact hcore

end RNatCell

end SymPlGH.Evaluation.Odd.Record
