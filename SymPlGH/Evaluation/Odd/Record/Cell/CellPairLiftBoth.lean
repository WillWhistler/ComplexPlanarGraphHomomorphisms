module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftFam
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTwistTransport
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the lift words of the codes of the cell from the family (Lemmas 13.27 and 15.17)

See Section 15.

For a code of the cell whose range of the lift word and whose passages through the word of a second code agree, along
the equal readings, with maps `P`, `l` of the words of the family, and maps `P'`, `l'` of the family to which the slot
action carries them, the maps of the words of the cell with realizations the transports of `P'` and of `l'` (through
the append isomorphisms) are carried by the twisted unitaries to the range and the passages, and agree with `P'`, `l'`
(`slotConj_of_fam`), the slot conjugates required by `pairLiftCore_of_fam`.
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

without_info_trees
open scoped Notation.ExtCY
without_info_trees
open scoped Notation.EDagY_2
without_info_trees
open scoped Notation.AlphY_2
without_info_trees
open scoped Notation.RY_2
without_info_trees
set_option hygiene false in
local macro "WC" c:term:max : term => `((RY).wire (Y.sortList $c))
without_info_trees
open scoped Notation.FmY_2
without_info_trees
open scoped Notation.c0Y_2
without_info_trees
open scoped Notation.ExtF_2
without_info_trees
open scoped Notation.hLY_2
without_info_trees
open scoped Notation.hWY_2
without_info_trees
set_option hygiene false in
local macro "TC" c:term:max : term => `((AlphY).rword (WC $c).obj)
without_info_trees
open scoped Notation.uLY_2
without_info_trees
open scoped Notation.WTF_2
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### The realizations of the probes and of the total-zero lifts -/

without_info_trees
/-- **The realization of the word of the realization list of a code is unitary** (Lemma 15.16: the letters `W`, `Wᵛ`
are realized in their one-letter words). -/
theorem rincl_sortWire_unitary (c : Y.CellSortCode) :
    (EDagY).adjoint ((AlphY).rincl (WC c).obj) ≫ (AlphY).rincl (WC c).obj = 𝟙 _ :=
  Detectors.Alpha.rincl_unitary_of_eq (ExtCY) (AlphY) (Y.sortWire_obj c)
    (Detectors.Alpha.rincl_unitary_of_eqToHom (ExtCY) (AlphY) _ (Y.rincl_wire (Y.sortList c)))

without_info_trees
/-- A transport along equalities of sources and targets moves along an equality of the first map. -/
theorem homTr_of_eq_left {C : Type*} [Category C] {X₁ Y₁ X₂ Y₂ : C} {hX : X₁ = X₂} {hY : Y₁ = Y₂}
    {f f' : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HomTr hX hY f g) (e : f = f') : HomTr hX hY f' g :=
  e ▸ h

without_info_trees
set_option maxHeartbeats 490000 in
/-- **The slot conjugates of the range of the lift word of a code and of its passages through the word of another
code, from the family** (Lemmas 13.27 and 15.17). -/
theorem slotConj_of_fam (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs ct : Y.CellSortCode}
    (Ls : Y.CellLiftData cs) (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (l l' : (ExtF).wordObj (TC cs) ⊗ (ExtF).wordObj (TC ct) ⟶ (ExtF).wordObj (TC ct) ⊗ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize Ls.Q.hom.hom).hom)
    (hl : HomTr ((hWY) (TC cs ++ TC ct)) ((hWY) (TC ct ++ TC cs))
      (((ExtF).appendIso (TC cs) (TC ct)).hom ≫ l ≫ ((ExtF).appendIso (TC ct) (TC cs)).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
        (V := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj)
        (Ls.U (WireTree.ofList (Y.sortList ct))).hom.hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U)
    (tl : ((WTF (TC ct)).tensor (WTF (TC cs))).U * BimCat.mat l.hom =
      BimCat.mat l'.hom * ((WTF (TC cs)).tensor (WTF (TC ct))).U) :
    ∃ (Qg : (WC cs) ⟶ (WC cs)) (lg : (WC cs) ⊗ (WC ct) ⟶ (WC ct) ⊗ (WC cs)),
      Y.TwCarried g Ls.Q.hom.hom Qg.hom.hom ∧
      Y.TwCarried g (Ls.U (WireTree.ofList (Y.sortList ct))).hom.hom lg.hom.hom ∧
      HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P'.hom ((AlphY).realize Qg.hom.hom).hom ∧
      HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC cs)) ((hWY) (TC ct)))
        (congrArg₂ (· ⊗ ·) ((hWY) (TC ct)) ((hWY) (TC cs))) l'.hom
        (((ExtCY).appendIso (TC cs) (TC ct)).inv ≫
          (AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
            (V := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj) lg.hom.hom ≫
          ((ExtCY).appendIso (TC ct) (TC cs)).hom).hom := by
  have uS := Y.rincl_sortWire_unitary cs
  have uT := Y.rincl_sortWire_unitary ct
  have hQ0 := Detectors.Alpha.carriedPair_of_fam (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g)
    (Y.famCellLetterTwist_heq g) (AlphY) (U := (WC cs).obj) (V := (WC cs).obj) Ls.Q.hom.hom P P' hP tP uS uS
  have hl0 := Detectors.Alpha.carriedPair_of_fam (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g)
    (Y.famCellLetterTwist_heq g) (AlphY) (U := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
    (V := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj) (Ls.U (WireTree.ofList (Y.sortList ct))).hom.hom
    (((ExtF).appendIso (TC cs) (TC ct)).hom ≫ l ≫ ((ExtF).appendIso (TC ct) (TC cs)).inv)
    (((ExtF).appendIso (TC cs) (TC ct)).hom ≫ l' ≫ ((ExtF).appendIso (TC ct) (TC cs)).inv) hl
    (Detectors.Alpha.carried_appendConj (ExtF) (uLY) tl)
    (Detectors.Alpha.Realized.rincl_tensor_unitary (AlphY) uS uT)
    (Detectors.Alpha.Realized.rincl_tensor_unitary (AlphY) uT uS)
  refine hQ0.elim fun cQ hQ' => hl0.elim fun cl hl' => ?_
  refine ⟨ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize
      (Detectors.Alpha.transportMap (ExtF) (ExtCY) (hLY) P'))),
    ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize
      (U := FreeMonoidalCategory.tensor (WC cs).obj (WC ct).obj)
      (V := FreeMonoidalCategory.tensor (WC ct).obj (WC cs).obj) (Detectors.Alpha.transportMap (ExtF) (ExtCY) (hLY)
        (((ExtF).appendIso (TC cs) (TC ct)).hom ≫ l' ≫ ((ExtF).appendIso (TC ct) (TC cs)).inv)))),
    cQ, cl, hQ', ?_⟩
  have e : (((ExtF).appendIso (TC cs) (TC ct)).inv ≫ (((ExtF).appendIso (TC cs) (TC ct)).hom ≫ l' ≫
      ((ExtF).appendIso (TC ct) (TC cs)).inv) ≫ ((ExtF).appendIso (TC ct) (TC cs)).hom).hom = l'.hom := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact homTr_of_eq_left ((appendInv_hom_tr (ExtF) (ExtCY) (hLY) (TC cs) (TC ct)).comp
    (hl'.comp (appendHom_hom_tr (ExtF) (ExtCY) (hLY) (TC ct) (TC cs)))) e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
