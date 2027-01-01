module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLift
public import SymPlGH.Evaluation.Odd.Detectors.LiftSelfMate
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero lifts at the cell are their own mates (Lemma 15.16)

Lemma 15.16 (the
total-zero projection), Lemma 15.16 (the total-zero projection is closed under the reversal of
grades).

* `cellPDDE_chainCup`: **the total-zero pair on the square of the probe of each shore at the cell is its own mate under
  the Frobenius cup of the square**: the opened total-zero pair is fixed by the transpose with the two letters
  exchanged (`PDD.reversedTranspose`), and the descent carries that transpose to the mate under the nested cup
  (`PairCode.map_cup`, `FrobeniusPair.cup_pairPower`);
* `cellPDDLift_chainSelfMate`: the same for the projection of the total-zero lift.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- **A map of `P (P 𝟙)` that is its own mate under the Frobenius cup of the square is its own mate on the words with
more letters.** -/
theorem cupPowTwo_mate_inl {P : Words B} (u : 𝟙_ (Words B) ⟶ P) (m : P ⊗ P ⟶ P)
    {f : P ⊗ (P ⊗ 𝟙_ (Words B)) ⟶ P ⊗ (P ⊗ 𝟙_ (Words B))}
    (h : (nestCup (u ≫ (dagger B d).adjoint m) (u ≫ (dagger B d).adjoint m) ≫
        ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv))) ≫ (f ▷ _) =
      (nestCup (u ≫ (dagger B d).adjoint m) (u ≫ (dagger B d).adjoint m) ≫
        ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv))) ≫ (_ ◁ f)) :
    (nestCup (C := Words (Sum.elim B B')) (inlHom (B' := B') u ≫ (dagger (Sum.elim B B') d).adjoint
          (inlHom m)) (inlHom (B' := B') u ≫ (dagger (Sum.elim B B') d).adjoint (inlHom m)) ≫
        @MonoidalCategoryStruct.tensorHom (Words (Sum.elim B B')) _ _ _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord P) _ _
            (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord P)).inv)
          (@MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord P) _ _
            (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord P)).inv)) ≫
        @MonoidalCategoryStruct.whiskerRight (Words (Sum.elim B B')) _ _ _ _ (inlHom (B' := B') f) _ =
      (nestCup (C := Words (Sum.elim B B')) (inlHom (B' := B') u ≫ (dagger (Sum.elim B B') d).adjoint
          (inlHom m)) (inlHom (B' := B') u ≫ (dagger (Sum.elim B B') d).adjoint (inlHom m)) ≫
        @MonoidalCategoryStruct.tensorHom (Words (Sum.elim B B')) _ _ _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord P) _ _
            (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord P)).inv)
          (@MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord P) _ _
            (@MonoidalCategoryStruct.rightUnitor (Words (Sum.elim B B')) _ _ (inlWord P)).inv)) ≫
        @MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ _ _ _ (inlHom (B' := B') f) := by
  have e := congrArg (inlHom (B' := B')) h
  simp only [inlHom_comp, inlHom_nestCup, inlHom_tensorHom', inlHom_whiskerLeft, inlHom_whiskerRight,
    inlHom_rightUnitor_inv, inlHom_adjoint] at e
  exact e

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre RNatCell.Notation.ChAct Notation.ExtC Notation.PRC RNatCell.Notation.EDagC
  RNatCell.Notation.EActC RNatCell.Notation.NtP_Kw_etc RNatCell.Notation.Sw RNatCell.Notation.PE Notation.PLift

/-- The opened total-zero pair of each shore is fixed by the transpose with the two letters exchanged. -/
theorem cellPDDMat_reversedTranspose : ∀ b, ((cellPDDMat M d b)ᵀ).submatrix (Equiv.prodComm _ _)
    (Equiv.prodComm _ _) = cellPDDMat M d b
  | false => (M.leftPDD d).reversedTranspose
  | true => (M.rightPDD d).reversedTranspose

/-- **The total-zero pair on the square of the probe is its own mate under the nested cup** of the square, in the words
of the cell. -/
theorem cellPDDW_cupPow (b : Bool) :
    FrobeniusPair.cupPow ((Sw) b).X ≫ ((PW) b ▷ _) = FrobeniusPair.cupPow ((Sw) b).X ≫ (_ ◁ (PW) b) := by
  have hc := FrobeniusPair.cup_pairPower ((Sw) b).X ((Sw) b).he (((Kw) b).host _ ((NtP) b))
    (((Kw) b).host _ (((Kw) b).natural_transpose _ ((NtP) b))) (((Kw) b).map_cup _ ((NtP) b))
  have ht := PairCode.map_eq_of_eq ((Kw) b) (cellPDDMat_reversedTranspose M d b)
    (((Kw) b).natural_transpose _ ((NtP) b)) ((NtP) b)
  have hr := congrArg (fun g => FrobeniusPair.cupPow ((Sw) b).X ≫ (_ ◁ FrobeniusPair.pairPower ((Sw) b).X g)) ht
  exact hc.trans hr

set_option maxHeartbeats 270000 in
/-- **The total-zero pair on the square of the probe of each shore at the cell is its own mate under the Frobenius
cup of the square of the probe** (Section 44): that cup is the image of the nested cup of the square in the words of the
cell. -/
theorem cellPDDE_chainSelfMate (b : Bool) :
    ((ExtC).side b).chainCup 2 ≫ ((PE) b ▷ _) = ((ExtC).side b).chainCup 2 ≫ (_ ◁ (PE) b) := by
  cases b
  · have k := ReadWords.cupPowTwo_mate_inl (B' := PRC) ((Sw) false).X.unitP ((Sw) false).X.mulP
      (cellPDDW_cupPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw false)
    rw [chainCup_two_eq']
    exact k
  · have k := ReadWords.cupPowTwo_mate_inl (B' := PRC) ((Sw) true).X.unitP ((Sw) true).X.mulP
      (cellPDDW_cupPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw true)
    rw [chainCup_two_eq']
    exact k

set_option maxHeartbeats 260000 in
/-- **The projection of each total-zero lift at the cell is its own mate under the Frobenius cup of the square of its
probe** (Section 44). -/
theorem cellPDDLift_chainSelfMate (b : Bool) :
    ((ExtC).side b).chainCup ((PLift) b).n ≫ (((PLift) b).proj ▷ _) =
      ((ExtC).side b).chainCup ((PLift) b).n ≫ (_ ◁ ((PLift) b).proj) := by
  have k := cellPDDE_chainSelfMate M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw b
  have hp := cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw b
  rw [hp]
  exact k

end SymPlGH.Evaluation.Odd.Record
