module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotTwistFam
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoreTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossing of the lift words of two codes from models in the family (Section 15)

Lemma 15.17 (the crossings of the codes on their ranges are the crossings of the lifts),
Lemmas 13.27 and 15.16.

For two codes with lift data, the double crossing of the lift words (`PairLiftCore`) follows from maps of the words
of the family agreeing, along the equal readings of the words of the cell and of the family, with the realizations of
the range of the lift word of the first code and of its passages through the word of the second, and for every slot
permutation, maps of words of the cell carried by the twisted unitaries to the range and passages of the second code
(`TwCarried`) with agreeing maps of the family, when the double crossing holds in the family (`pairLiftCore_of_fam`):
the slot conjugates are the carried maps (`eq_of_openedTr`) and the identity is carried from the family
(`Detectors.Alpha.doubleCross_of_homTr`).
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
  Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y Notation.ExtF Notation.hLY Notation.hWY Notation.TC

set_option maxHeartbeats 400000 in
/-- **The double crossing of the lift words of two codes from a double crossing in the family**
(Lemmas 13.27, 15.16 and 15.17): maps `P`, `l` of the words of the family agreeing, along the equal readings, with the
realizations of the range of the lift word of the first code and of its passages through the word of the second; and for
every slot permutation `g`, maps `Q_g`, `l_g` of words of the cell carried by the twisted unitaries to the range of the
lift word of the second code and to its passages through the word of the first, with agreeing maps `P_g`, `l'_g` of the
family, such that `(P ⊗ P_g) l (P_g ⊗ P) l'_g (P ⊗ P_g) = P ⊗ P_g`. -/
theorem pairLiftCore_of_fam {ct cs : Y.CellSortCode} (Lt : Y.CellLiftData ct) (Ls : Y.CellLiftData cs)
    (P : (ExtF).wordObj (TC ct) ⟶ (ExtF).wordObj (TC ct))
    (hP : HomTr ((hWY) (TC ct)) ((hWY) (TC ct)) P.hom ((AlphY).realize Lt.Q.hom.hom).hom)
    (l : (ExtF).wordObj (TC ct) ⊗ (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs) ⊗ (ExtF).wordObj (TC ct))
    (hl : HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC ct)) ((hWY) (TC cs)))
      (congrArg₂ (· ⊗ ·) ((hWY) (TC cs)) ((hWY) (TC ct))) l.hom
      (((ExtCY).appendIso (TC ct) (TC cs)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj)
          (V := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
          (Lt.U (WireTree.ofList (Y.sortList cs))).hom.hom ≫ ((ExtCY).appendIso (TC cs) (TC ct)).hom).hom)
    (H : ∀ g : SlotPerm (S.outer.slotCount Y.O.sort), ∃ (Qg : (WC cs) ⟶ (WC cs))
      (lg : (WC cs) ⊗ (WC ct) ⟶ (WC ct) ⊗ (WC cs)) (Pg : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
      (lgF : (ExtF).wordObj (TC cs) ⊗ (ExtF).wordObj (TC ct) ⟶ (ExtF).wordObj (TC ct) ⊗ (ExtF).wordObj (TC cs)),
      Y.TwCarried g Ls.Q.hom.hom Qg.hom.hom ∧
      Y.TwCarried g (Ls.U (WireTree.ofList (Y.sortList ct))).hom.hom lg.hom.hom ∧
      HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) Pg.hom ((AlphY).realize Qg.hom.hom).hom ∧
      HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC cs)) ((hWY) (TC ct)))
        (congrArg₂ (· ⊗ ·) ((hWY) (TC ct)) ((hWY) (TC cs))) lgF.hom
        (((ExtCY).appendIso (TC cs) (TC ct)).inv ≫
          (AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
            (V := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj) lg.hom.hom ≫
          ((ExtCY).appendIso (TC ct) (TC cs)).hom).hom ∧
      (P ⊗ₘ Pg) ≫ l ≫ (Pg ⊗ₘ P) ≫ lgF ≫ (P ⊗ₘ Pg) = P ⊗ₘ Pg) :
    Y.PairLiftCore Lt Ls := by
  refine Y.pairLiftCore_of_carried Lt Ls fun g => ?_
  obtain ⟨Qg, lg, Pg, lgF, cQ, cl, hPg, hlg, hcore⟩ := H g
  refine ⟨Qg, lg, cQ, cl, Y.homW_ext ?_⟩
  exact Detectors.Alpha.doubleCross_of_homTr (ExtF) (ExtCY) (hLY) (AlphY) Lt.Q.hom.hom Qg.hom.hom
    (Lt.U (WireTree.ofList (Y.sortList cs))).hom.hom lg.hom.hom P Pg l lgF hP hPg hl hlg hcore

end RNatCell

end SymPlGH.Evaluation.Odd.Record
