module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftBoth
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftFamBothList
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the passages of the lift word of a code through a list of wires, from the family

See Lemmas 13.27 and 15.17.

`slotConj_of_fam` with the spectator the word of a list `l` of wires in place of the word of a second code: when the
realized range of the lift word of a code and its realized passages through `l` agree with maps of the family, and
these are carried by the twisted unitaries to `P'`, `l'`, the maps of the cell realized by `P'`, `l'` are carried from
the range and the passages by the slot action (`slotConj_of_fam_list`).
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
  Notation.uLY Notation.WTF Notation.WL Notation.TL

set_option maxHeartbeats 2000000 in
/-- **The realization of the word of a list of wires is unitary.** -/
theorem rincl_wireL_unitary (l : List Bool) :
    (EDagY).adjoint ((AlphY).rincl ((RY).wire l).obj) ≫ (AlphY).rincl ((RY).wire l).obj = 𝟙 _ :=
  Detectors.Alpha.rincl_unitary_of_eq (ExtCY) (AlphY) (Y.wireL_obj l)
    (Detectors.Alpha.rincl_unitary_of_eqToHom (ExtCY) (AlphY) _ (Y.rincl_wire l))

set_option maxHeartbeats 20000000 in
/-- **The slot conjugates of the range of the lift word of a code and of its passages through a list of wires, from
the family** (Lemmas 13.27 and 15.17). -/
theorem slotConj_of_fam_list (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode} (ws : List Bool)
    (Ls : Y.CellLiftData cs) (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (l l' : (ExtF).wordObj (TC cs) ⊗ (ExtF).wordObj (TL ws) ⟶ (ExtF).wordObj (TL ws) ⊗ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize Ls.Q.hom.hom).hom)
    (hl : HomTr ((hWY) (TC cs ++ TL ws)) ((hWY) (TL ws ++ TC cs))
      (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l ≫ ((ExtF).appendIso (TL ws) (TC cs)).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WL ws).obj)
        (V := FreeMonoidalCategory.tensor (WL ws).obj (WC cs).obj)
        (Ls.U (WireTree.ofList ws)).hom.hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U)
    (tl : ((WTF (TL ws)).tensor (WTF (TC cs))).U * BimCat.mat l.hom =
      BimCat.mat l'.hom * ((WTF (TC cs)).tensor (WTF (TL ws))).U) :
    ∃ (Qg : (WC cs) ⟶ (WC cs)) (lg : (WC cs) ⊗ (WL ws) ⟶ (WL ws) ⊗ (WC cs)),
      Y.TwCarried g Ls.Q.hom.hom Qg.hom.hom ∧
      Y.TwCarried g (Ls.U (WireTree.ofList ws)).hom.hom lg.hom.hom ∧
      HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P'.hom ((AlphY).realize Qg.hom.hom).hom ∧
      HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC cs)) ((hWY) (TL ws)))
        (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC cs))) l'.hom
        (((ExtCY).appendIso (TC cs) (TL ws)).inv ≫
          (AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WL ws).obj)
            (V := FreeMonoidalCategory.tensor (WL ws).obj (WC cs).obj) lg.hom.hom ≫
          ((ExtCY).appendIso (TL ws) (TC cs)).hom).hom := by
  have uS := Y.rincl_sortWire_unitary cs
  have uT := Y.rincl_wireL_unitary ws
  obtain ⟨cQ, hQ'⟩ := Detectors.Alpha.carriedPair_of_fam (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g)
    (Y.famCellLetterTwist_heq g) (AlphY) (U := (WC cs).obj) (V := (WC cs).obj) Ls.Q.hom.hom P P' hP tP uS uS
  obtain ⟨cl, hl'⟩ := Detectors.Alpha.carriedPair_of_fam (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g)
    (Y.famCellLetterTwist_heq g) (AlphY) (U := FreeMonoidalCategory.tensor (WC cs).obj (WL ws).obj)
    (V := FreeMonoidalCategory.tensor (WL ws).obj (WC cs).obj) (Ls.U (WireTree.ofList ws)).hom.hom
    (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l ≫ ((ExtF).appendIso (TL ws) (TC cs)).inv)
    (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l' ≫ ((ExtF).appendIso (TL ws) (TC cs)).inv) hl
    (Detectors.Alpha.carried_appendConj (ExtF) (uLY) tl)
    (Detectors.Alpha.Realized.rincl_tensor_unitary (AlphY) uS uT)
    (Detectors.Alpha.Realized.rincl_tensor_unitary (AlphY) uT uS)
  refine ⟨ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize
      (Detectors.Alpha.transportMap (ExtF) (ExtCY) (hLY) P'))),
    ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize
      (U := FreeMonoidalCategory.tensor (WC cs).obj (WL ws).obj)
      (V := FreeMonoidalCategory.tensor (WL ws).obj (WC cs).obj) (Detectors.Alpha.transportMap (ExtF) (ExtCY) (hLY)
        (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l' ≫ ((ExtF).appendIso (TL ws) (TC cs)).inv)))),
    cQ, cl, hQ', ?_⟩
  have e : (((ExtF).appendIso (TC cs) (TL ws)).inv ≫ (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l' ≫
      ((ExtF).appendIso (TL ws) (TC cs)).inv) ≫ ((ExtF).appendIso (TL ws) (TC cs)).hom).hom = l'.hom := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← e]
  exact (appendInv_hom_tr (ExtF) (ExtCY) (hLY) (TC cs) (TL ws)).comp
    (hl'.comp (appendHom_hom_tr (ExtF) (ExtCY) (hLY) (TL ws) (TC cs)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
