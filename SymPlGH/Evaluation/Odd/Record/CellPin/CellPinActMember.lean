module

public import SymPlGH.Evaluation.Odd.Record.PinMovedMember
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMerge
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreRanges
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Core.MixedMatrixWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The matrix of the action with the pin moved is a member (Lemmas 15.17 and 13.19)

Lemma 15.17 (the reader and its adjoint are actual; J is brought through W^v by its
half-passage), Lemma 15.17 (the readings of actual maps at the opened words are members),
Lemma 13.19 (the passage of the one-slot algebra through a word is a member).

At the cell of a support pair:

* `oneSlot_counit_mem`: the counit of the one-slot algebra (the row of ones) is a member from its word to the empty
  word;
* `cellPinMidK_mem`: the pinned reading of an actual map `(Wᵛ X) W → Wᵛ W` on the coordinates of the opened words is
  a member from `P ((Wᵛ X) W)` to `P (Wᵛ W)`;
* `cellPinMatK_mem`: **the reading with the pin moved past `Wᵛ` is a member** from `(Wᵛ (P X)) W` to `Wᵛ W`;
* `cellPinAct_midMat_mem`: **the matrix of the action with the pin moved in the middle of the pair is a member** from
  `Wᵛ · (opened word of X₁ X₂) · W` to the pair `Wᵛ W` (the premise of the actuality of the adjoint slices).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (emptyChart unitColumn)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.cw_cellPin Notation.WI Notation.LObjY Notation.EActY Notation.AlphY

/-! ### The counit of the one-slot algebra -/

include Y in
/-- **The counit of the one-slot algebra is a member** from its word to the empty word: the adjoint of the tensor of
the units of the two outer codes at their class charts. -/
theorem oneSlot_counit_mem : CodeFamily.Carrier.onesRow (oneSlotPt S) ∈ (Lp).currentCodeMapBank
    (shores (oneSlotWord D period)) (shores (.empty : Word (Letter Lp))) (currents (oneSlotWord D period))
    (currents (.empty : Word (Letter Lp))) (oneSlotChart S) (emptyChart q) := by
  have hU := (Lp).currentCodeMapBank_parallel (outerCode_unit Y.xfer S.charts Y.roots false)
    (outerCode_unit Y.xfer S.charts Y.roots true)
  have h := (Lp).currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter Lp)))
    (v' := shores (oneSlotWord D period)) (p' := currents (.empty : Word (Letter Lp)))
    (q' := currents (oneSlotWord D period)) (A' := emptyChart q) (B' := oneSlotChart S) hU rfl rfl
    (funext fun j => j.elim0) (by
      rw [shores_tensor (outerCodeWord D period false) (outerCodeWord D period true)]; try rfl)
    (funext fun j => j.elim0) (by
      rw [currents_tensor (outerCodeWord D period false) (outerCodeWord D period true)]; try rfl)
    (Equiv.prodUnique Unit Unit).symm (Equiv.refl _)
    (by
      ext z u
      show (1 : ℂ) * 1 = 1
      rw [mul_one]) rfl
  have h' := local_adjoint C Y.conj Y.keep h
  refine Set.mem_of_eq_of_mem ?_ h'
  ext u x
  simp [SymPlGH.Record.Direct.unitColumn, CodeFamily.Carrier.onesRow]

/-! ### The pinned reading on the coordinates of the opened words -/

/-- **A member into the word of a list is a member into the word of an equal list**, read through the cast. -/
theorem bank_keptWord_castOut {v v' : List (Fin (Charged.dLetters period))} (h : v = v') {Jt : Type} [Fintype Jt]
    {a : ℕ} {sh : Fin a → Bool} {cu : Fin a → (Lp).PortCurrent} {χ : Matrix (Fin a → Fin q ⊕ Fin q) Jt ℂ}
    {Mx : Matrix (WI v) Jt ℂ}
    (hM : Mx ∈ (Lp).currentCodeMapBank sh (shores (cw v)) cu (currents (cw v)) χ (chargedWordChart D period v)) :
    Mx.submatrix (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) h.symm)) id ∈
      (Lp).currentCodeMapBank sh (shores (cw v')) cu (currents (cw v')) χ (chargedWordChart D period v') := by
  subst h
  exact hM

include Y in
/-- The splitting of the coordinates of the word of the letters of charge `±1` of a concatenation, as a member from
the ordered product of the charts of the two parts. -/
theorem keptSplit_mem (l₀ l₁ : List Bool) :
    (ofEquiv (keptCoord2 q period l₀ l₁).symm : Matrix (WI (wireKept period (l₀ ++ l₁)))
      (WI (wireKept period l₀) × WI (wireKept period l₁)) ℂ) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (cw (wireKept period l₀))) (shores (cw (wireKept period l₁))))
      (shores (cw (wireKept period (l₀ ++ l₁))))
      (Fin.append (currents (cw (wireKept period l₀))) (currents (cw (wireKept period l₁))))
      (currents (cw (wireKept period (l₀ ++ l₁))))
      (orderedProductChart (chargedWordChart D period (wireKept period l₀))
        (chargedWordChart D period (wireKept period l₁)))
      (chargedWordChart D period (wireKept period (l₀ ++ l₁))) := by
  have h := bank_keptWord_castOut (wireKept_append period l₀ l₁).symm
    (wordSplit_mem C Y.positive (wireKept period l₀) (wireKept period l₁))
  refine Set.mem_of_eq_of_mem ?_ h
  ext x y
  simp only [Matrix.submatrix_apply, id, wordSplit, ofEquiv_apply, keptCoord2, Equiv.symm_trans_apply,
    Equiv.eq_symm_apply]

include Y in
/-- The splitting of the coordinates of the word of the letters of charge `±1` of a word of three parts, as a member
from the ordered product of the charts of the parts. -/
theorem keptSplit3_mem (l₀ l l₁ : List Bool) :
    (ofEquiv (keptCoord3 q period l₀ l l₁).symm : Matrix (WI (wireKept period (l₀ ++ l ++ l₁)))
      ((WI (wireKept period l₀) × WI (wireKept period l)) × WI (wireKept period l₁)) ℂ) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (cw (wireKept period l₀))) (shores (cw (wireKept period l))))
        (shores (cw (wireKept period l₁))))
      (shores (cw (wireKept period (l₀ ++ l ++ l₁))))
      (Fin.append (Fin.append (currents (cw (wireKept period l₀))) (currents (cw (wireKept period l))))
        (currents (cw (wireKept period l₁))))
      (currents (cw (wireKept period (l₀ ++ l ++ l₁))))
      (orderedProductChart (orderedProductChart (chargedWordChart D period (wireKept period l₀))
        (chargedWordChart D period (wireKept period l))) (chargedWordChart D period (wireKept period l₁)))
      (chargedWordChart D period (wireKept period (l₀ ++ l ++ l₁))) := by
  have h1 := (Lp).currentCodeMapBank_parallel (keptSplit_mem Y l₀ l)
    (chargedWordChart_wire C Y.positive (wireKept period l₁))
  have h2 := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (chargedWordChart_iso _) (chargedWordChart_iso _))) h1 (keptSplit_mem Y (l₀ ++ l) l₁)
  refine Set.mem_of_eq_of_mem ?_ h2
  rw [show (1 : Matrix (WI (wireKept period l₁)) (WI (wireKept period l₁)) ℂ) = ofEquiv (Equiv.refl _) from
    (SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl).symm, SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
  rfl

include Y in
/-- **A member between opened words of the letters of charge `±1` of `l₀ l l₁` and of `l₀ l₁` is a member between
the opened products of their parts**, read through the splittings of the coordinates. -/
theorem bank_opened_split3 (l₀ l l₁ : List Bool)
    {G : Matrix (openedIdx S (wireKept period (l₀ ++ l₁))) (openedIdx S (wireKept period (l₀ ++ l ++ l₁))) ℂ}
    (hG : G ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period (wireKept period (l₀ ++ l ++ l₁))))
      (shores (openedKeptWord D period (wireKept period (l₀ ++ l₁))))
      (currents (openedKeptWord D period (wireKept period (l₀ ++ l ++ l₁))))
      (currents (openedKeptWord D period (wireKept period (l₀ ++ l₁))))
      (openedKeptChart S (wireKept period (l₀ ++ l ++ l₁))) (openedKeptChart S (wireKept period (l₀ ++ l₁)))) :
    G.submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (keptCoord2 q period l₀ l₁).symm)
        ((Equiv.refl (oneSlotPt S)).prodCongr (keptCoord3 q period l₀ l l₁).symm) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (Fin.append (shores (cw (wireKept period l₀)))
        (shores (cw (wireKept period l)))) (shores (cw (wireKept period l₁)))))
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (shores (cw (wireKept period l₀)))
        (shores (cw (wireKept period l₁)))))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (Fin.append (currents (cw (wireKept period l₀)))
        (currents (cw (wireKept period l)))) (currents (cw (wireKept period l₁)))))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (currents (cw (wireKept period l₀)))
        (currents (cw (wireKept period l₁)))))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (orderedProductChart
        (chargedWordChart D period (wireKept period l₀)) (chargedWordChart D period (wireKept period l)))
          (chargedWordChart D period (wireKept period l₁))))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (chargedWordChart D period (wireKept period l₀))
        (chargedWordChart D period (wireKept period l₁)))) := by
  rw [shores_tensor (oneSlotWord D period) (cw (wireKept period (l₀ ++ l ++ l₁))),
    shores_tensor (oneSlotWord D period) (cw (wireKept period (l₀ ++ l₁))),
    currents_tensor (oneSlotWord D period) (cw (wireKept period (l₀ ++ l ++ l₁))),
    currents_tensor (oneSlotWord D period) (cw (wireKept period (l₀ ++ l₁)))] at hG
  have hIn := (Lp).currentCodeMapBank_parallel (oneSlot_wire S Y.xfer) (keptSplit3_mem Y l₀ l l₁)
  have hOut := (Lp).currentCodeMapBank_parallel (oneSlot_wire S Y.xfer)
    (local_adjoint C Y.conj Y.keep (keptSplit_mem Y l₀ l₁))
  have hN := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (oneSlotChart_iso S) (chargedWordChart_iso _))) hIn hG
  have hN' := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (oneSlotChart_iso S) (chargedWordChart_iso _))) hN hOut
  refine Set.mem_of_eq_of_mem ?_ hN'
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj, Equiv.symm_symm,
    ← SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl (X := oneSlotPt S), SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_prod, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
  rfl

variable {Y}

/-- **The pinned reading of an actual map `(Wᵛ X) W → Wᵛ W` on the coordinates of the opened words is a member**
from `P ((Wᵛ X) W)` to `P (Wᵛ W)` (Lemma 15.17): the reading at the opened words (`rhat_mem`) between the splittings of
the coordinates of the words of the letters of charge `±1`. -/
theorem cellPinMidK_mem {X : Detectors.Alpha.AWords (LObjY)}
    {θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y} (hθ : θ.hom ∈ (EActY).actual) :
    cellPinMidK Y θ ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (Fin.append (shores (cw (wireKept period [true])))
        (shores (cw (keptWord Y X)))) (shores (cw (wireKept period [false])))))
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (shores (cw (wireKept period [true])))
        (shores (cw (wireKept period [false])))))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (Fin.append (currents (cw (wireKept period [true])))
        (currents (cw (keptWord Y X)))) (currents (cw (wireKept period [false])))))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (currents (cw (wireKept period [true])))
        (currents (cw (wireKept period [false])))))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (orderedProductChart
        (chargedWordChart D period (wireKept period [true])) (chargedWordChart D period (keptWord Y X)))
          (chargedWordChart D period (wireKept period [false]))))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (chargedWordChart D period (wireKept period [true]))
        (chargedWordChart D period (wireKept period [false])))) := by
  exact bank_opened_split3 Y [true] ((AlphY).rword X) [false] (rhat_mem Y hθ)

/-- **The reading with the pin moved past `Wᵛ` of an actual map is a member** from `(Wᵛ (P X)) W` to `Wᵛ W`
Lemmas 15.17 and 13.19: the pinned reading is a member, the passage of the one-slot algebra through `Wᵛ` is a member
and the counit of the one-slot algebra is a member. -/
theorem cellPinMatK_mem {X : Detectors.Alpha.AWords (LObjY)}
    {θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y} (hθ : θ.hom ∈ (EActY).actual) :
    cellPinMatK Y θ ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (cw (wireKept period [true])))
        (Fin.append (shores (oneSlotWord D period)) (shores (cw (keptWord Y X)))))
          (shores (cw (wireKept period [false]))))
      (Fin.append (shores (cw (wireKept period [true]))) (shores (cw (wireKept period [false]))))
      (Fin.append (Fin.append (currents (cw (wireKept period [true])))
        (Fin.append (currents (oneSlotWord D period)) (currents (cw (keptWord Y X)))))
          (currents (cw (wireKept period [false]))))
      (Fin.append (currents (cw (wireKept period [true]))) (currents (cw (wireKept period [false]))))
      (orderedProductChart (orderedProductChart (chargedWordChart D period (wireKept period [true]))
        (orderedProductChart (oneSlotChart S) (chargedWordChart D period (keptWord Y X))))
          (chargedWordChart D period (wireKept period [false])))
      (orderedProductChart (chargedWordChart D period (wireKept period [true]))
        (chargedWordChart D period (wireKept period [false]))) :=
  pinMovedRead_mem (Lp) (oneSlotChart_iso S) (chargedWordChart_iso _) (chargedWordChart_iso _)
    (chargedWordChart_iso _) (oneSlot_wire S Y.xfer) (chargedWordChart_wire C Y.positive _)
    (chargedWordChart_wire C Y.positive _) (chargedWordChart_wire C Y.positive _) (oneSlot_counit_mem Y)
    (cellPinMidK_mem hθ)
    (local_adjoint C Y.conj Y.keep (wordPairPassage_mem Y.xfer S C Y.positive Y.conj Y.keep (wireKept period [true])))

set_option maxHeartbeats 700000 in
/-- **The matrix of the action with the pin moved in the middle of the pair is a member** (Lemma 15.17: the reader
and its adjoint are actual) from `Wᵛ · (opened word of X₁ X₂) · W` to the pair `Wᵛ W`, for actual maps `r`, `l`:
the reading with the pin moved, the coordinates of the pair joined. -/
theorem cellPinAct_midMat_mem {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) :
    (fun (y : WI (wireKept period ([true] ++ [false])))
        (x : (WI (wireKept period [true]) × openedIdx S (keptWord Y (X₁ ⊗ X₂))) × WI (wireKept period [false])) =>
      cellPinAct Y r l x.1.2 y (x.1.1.1, x.2)) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (cw (wireKept period [true])))
        (shores (openedKeptWord D period (keptWord Y (X₁ ⊗ X₂))))) (shores (cw (wireKept period [false]))))
      (shores (cw (wireKept period ([true] ++ [false]))))
      (Fin.append (Fin.append (currents (cw (wireKept period [true])))
        (currents (openedKeptWord D period (keptWord Y (X₁ ⊗ X₂))))) (currents (cw (wireKept period [false]))))
      (currents (cw (wireKept period ([true] ++ [false]))))
      (orderedProductChart (orderedProductChart (chargedWordChart D period (wireKept period [true]))
        (openedKeptChart S (keptWord Y (X₁ ⊗ X₂)))) (chargedWordChart D period (wireKept period [false])))
      (chargedWordChart D period (wireKept period ([true] ++ [false]))) := by
  have h := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (chargedWordChart_iso _) (chargedWordChart_iso _))) (cellPinMatK_mem (cellMidTheta_actual Y hr hl))
    (keptSplit_mem Y [true] [false])
  rw [shores_tensor (oneSlotWord D period) (cw (keptWord Y (X₁ ⊗ X₂))),
    currents_tensor (oneSlotWord D period) (cw (keptWord Y (X₁ ⊗ X₂)))]
  refine Set.mem_of_eq_of_mem ?_ h
  rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
  ext y x
  exact cellPinAct_eq_K r l x.1.2 y (x.1.1.1, x.2)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
