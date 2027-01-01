module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The half-passages of a code of the cell at its opened word are members (Lemma 15.17)

Lemma 15.17, Section 13 (the
passage of an object through a word; a word is the tensor product of its letters).

The half-passage of a code of the cell at its opened word through a left letter `a` of charge `±1` is the passage of the
one-slot algebra past the letter (`pinPassWord_mem`) after the reading of the passage of the word of the code through
the letter `W` or `Wᵛ` of the grade of `a` (`rhat_mem`), read on the opened word of the word followed by the letter
(`openedLetterSplit_mem`); the letter of the cell carries the typed letter of `a` (`chargeOf_left_wire`). Hence
`passAc_mem`, the field `passMem` of `CellLetterData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix (ofEquiv mul_ofEquiv)
open scoped Kronecker

/-- **A left letter of charge `±1` has the charge of the letter of the cell of its kept grade**: `l(L, 1)` (the letter
of `W`) at the grade `1`, `l(L, −1)` (the letter of `Wᵛ`) at the grade `N − 1`. -/
theorem chargeOf_left_wire {period : ℕ} [NeZero period] {a : Fin (Charged.dLetters period)}
    (ha : Charged.IsKeptD period a) (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    Charged.chargeOf period a = Charged.chargeOf period
      (shoreDLetter period (wireLetter (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))) := by
  apply (Charged.letterEquiv period).injective
  have hm : (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1 =
      (Charged.letterEquiv period (Charged.chargeOf period a)).2.val := by
    simp [Charged.keptGradeOf_val, h]
  by_cases h1 : (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1 = 1 % period
  · have hb : letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha) = false := by
      simp [letterOf, h1]
    rw [hb]
    show _ = Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.one))
    rw [Charged.chargeOf_dletter, Degree.charge_one, Charged.letter, Equiv.apply_symm_apply]
    refine Prod.ext h (ZMod.val_injective period ?_)
    rw [← hm, h1, ZMod.val_one_eq_one_mod]
  · have hb : letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha) = true := by
      simp [letterOf, h1]
    rw [hb]
    show _ = Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.negOne))
    rw [Charged.chargeOf_dletter, Degree.charge_negOne, Charged.letter, Equiv.apply_symm_apply]
    refine Prod.ext h (ZMod.val_injective period ?_)
    rw [← hm, (keptGrade_ne_one h1).1, Charged.negOne_val]

section Cast

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Frames Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **A member into the opened word of a word is a member into the opened word of an equal word**, reindexed by the
cast of the coordinates. -/
theorem bank_keptWord_cast_out {u u' v : List (Fin (Charged.dLetters period))} (h : u = u')
    {Mx : Matrix (openedIdx S u) (openedIdx S v) ℂ}
    (hM : Mx ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (openedKeptWord D period v)) (shores (openedKeptWord D period u))
      (currents (openedKeptWord D period v)) (currents (openedKeptWord D period u)) (openedKeptChart S v)
      (openedKeptChart S u)) :
    Mx.submatrix (Prod.map id (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
        h.symm))) id ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (openedKeptWord D period v))
        (shores (openedKeptWord D period u')) (currents (openedKeptWord D period v))
        (currents (openedKeptWord D period u')) (openedKeptChart S v) (openedKeptChart S u') := by
  subst h
  convert hM using 1
  ext ⟨i, x⟩ j
  rfl

/-- A member at a letter is a member at an equal letter. -/
theorem bank_letter_congr {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Word (Letter (FramedCyclicPresentation.localPalette D period))}
    {cA : Matrix (Fin (len A) → Fin q ⊕ Fin q) I ℂ} {cB : Matrix (Fin (len B) → Fin q ⊕ Fin q) J ℂ}
    {c c' : Letter (FramedCyclicPresentation.localPalette D period)} (h : c = c')
    {Mx : Matrix (oneSlotPt S × (Fin q × J)) (I × Fin q) ℂ}
    (hM : Mx ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores A) (shores (.letter c : Word _)))
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (shores (.letter c : Word _)) (shores B)))
      (Fin.append (currents A) (currents (.letter c : Word _)))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (currents (.letter c : Word _)) (currents B)))
      (orderedProductChart cA (wordPinChart (.letter c : Word _)))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (wordPinChart (.letter c : Word _)) cB))) :
    Mx ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores A) (shores (.letter c' : Word _)))
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (shores (.letter c' : Word _)) (shores B)))
      (Fin.append (currents A) (currents (.letter c' : Word _)))
      (Fin.append (currents (oneSlotWord D period)) (Fin.append (currents (.letter c' : Word _)) (currents B)))
      (orderedProductChart cA (wordPinChart (.letter c' : Word _)))
      (orderedProductChart (oneSlotChart S) (orderedProductChart (wordPinChart (.letter c' : Word _)) cB)) := by
  subst h
  exact hM

end Cast

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted.MarkedRectangularOperator Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.EActY Notation.WI Notation.AlphY

set_option hygiene false in
/-- The letter of charge `±1` of the letter `W` (`b = false`) or `Wᵛ` (`b = true`) of the cell. -/
local notation "lb" => shoreDLetter period (wireLetter b)

variable {U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))} {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}

/-- The coordinates of the word `W ⊗ U` (or `Wᵛ ⊗ U`) split along the concatenation are the coordinate of the letter
and those of `U`. -/
theorem cellAppend_cellKept_cons (b : Bool) (y : Fin q) (w : WI (keptWord Y U)) :
    cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl b)) U
        (cellKeptEquiv Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U) (y, w)) =
      ((cellWireLetterEquiv Y b).symm y, cellKeptEquiv Y U w) := by
  refine (wireCoordEquiv_append Y [b] ((AlphY).rword U) (y, w)).trans ?_
  cases b
  · exact Prod.ext ((wireCoordEquiv_cons_false Y [] y ()).trans rfl) rfl
  · exact Prod.ext ((wireCoordEquiv_cons_true Y [] y ()).trans rfl) rfl

/-- The coordinates of the word `U ⊗ W` (or `U ⊗ Wᵛ`) split along the concatenation are those of `U` and the coordinate
of the letter. -/
theorem cellAppend_cellKept_snoc (b : Bool) (y : Fin q) (w : WI (keptWord Y U)) :
    cellAppendEquiv Y U (FreeMonoidalCategory.of (Sum.inl b))
        (cellKeptEquiv Y (U ⊗ FreeMonoidalCategory.of (Sum.inl b))
          (Equiv.cast (congrArg WI (wireKept_append period ((AlphY).rword U) [b]).symm)
            ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)
              [lb]).symm (w, (y, ()))))) =
      (cellKeptEquiv Y U w, (cellWireLetterEquiv Y b).symm y) := by
  have hz : appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))
      (wireKept period [b]) ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)
        [lb]).symm (w, (y, ()))) = (w, (y, ())) :=
    Equiv.apply_symm_apply _ _
  refine ((wireCoordEquiv_append Y ((AlphY).rword U) [b]
    (((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)
      [lb]).symm (w, (y, ())) :
        WI (wireKept period ((AlphY).rword U) ++ wireKept period [b])))).trans
    (congrArg (Prod.map (wireCoordEquiv Y ((AlphY).rword U)) (wireCoordEquiv Y [b])) hz)).trans ?_
  cases b
  · exact Prod.ext rfl ((wireCoordEquiv_cons_false Y [] y ()).trans rfl)
  · exact Prod.ext rfl ((wireCoordEquiv_cons_true Y [] y ()).trans rfl)

/-- The letters of charge `±1` of `W ⊗ U` (or `Wᵛ ⊗ U`): the letter of the cell followed by those of `U`. -/
theorem keptWord_letter_tensor (b : Bool) :
    keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U) = lb :: keptWord Y U :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **The reading of the passage of the word through a letter at the opened coordinates is the reading of the passage
read on the opened word of the word followed by the letter.** -/
theorem rhatPass_eq (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    rhatPass Y P b = ((((rhat Y (wordPass Y P b)).submatrix id
        (Prod.map id (Equiv.cast (congrArg WI (wireKept_append period ((AlphY).rword U) [b]).symm))) :
          Matrix (openedIdx S (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U)))
            (openedIdx S (keptWord Y U ++ [lb])) ℂ).submatrix
        (Prod.map id (Equiv.cast (congrArg WI (keptWord_letter_tensor Y (U := U) b).symm))) id) :
          Matrix (openedIdx S (lb :: keptWord Y U))
            (openedIdx S (keptWord Y U ++ [lb])) ℂ).submatrix id
      (openedLetterEquiv q S (keptWord Y U) (lb)) := by
  ext i j
  obtain ⟨p, y, w⟩ := i
  obtain ⟨⟨p', w'⟩, y'⟩ := j
  unfold rhatPass rhat
  rw [cellLastRead_eq_cellRead]
  simp only [Matrix.submatrix_apply, id, Function.comp_apply]
  rw [(Equiv.symm_apply_eq _).mpr (cellAppend_cellKept_cons Y b y w).symm,
    (Equiv.symm_apply_eq _).mpr (cellAppend_cellKept_snoc Y b y' w').symm]
  rfl

/-- The passage of the word of a code through a letter is an actual map of words. -/
theorem wordPass_actual (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    (wordPass Y P b).hom ∈ (EActY).actual :=
  P.pass_actual b

set_option maxHeartbeats 4000000 in
/-- **The reading of the passage of the word through a letter is a member** out of the opened word of the word
followed by the letter (`rhat_mem`, `bank_keptWord_cast`). -/
theorem rhatCast_mem (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    ((rhat Y (wordPass Y P b)).submatrix id
        (Prod.map id (Equiv.cast (congrArg WI (wireKept_append period ((AlphY).rword U) [b]).symm))) :
          Matrix (openedIdx S (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U)))
            (openedIdx S (keptWord Y U ++ [lb])) ℂ) ∈ (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U ++ [lb])))
      (shores (openedKeptWord D period (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U))))
      (currents (openedKeptWord D period (keptWord Y U ++ [lb])))
      (currents (openedKeptWord D period (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U))))
      (openedKeptChart S (keptWord Y U ++ [lb]))
      (openedKeptChart S (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U))) :=
  bank_keptWord_cast S (wireKept_append period ((AlphY).rword U) [b]) (rhat_mem Y (wordPass_actual Y P b))

set_option maxHeartbeats 4000000 in
/-- **The reading of the passage of the word through a letter is a member** between the opened word of the word
followed by the letter and the opened word of the letter followed by the word. -/
theorem rhatCons_mem (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    (((rhat Y (wordPass Y P b)).submatrix id
        (Prod.map id (Equiv.cast (congrArg WI (wireKept_append period ((AlphY).rword U) [b]).symm))) :
          Matrix (openedIdx S (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U)))
            (openedIdx S (keptWord Y U ++ [lb])) ℂ).submatrix
        (Prod.map id (Equiv.cast (congrArg WI (keptWord_letter_tensor Y (U := U) b).symm))) id) ∈
      (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U ++ [lb])))
      (shores (openedKeptWord D period (lb :: keptWord Y U)))
      (currents (openedKeptWord D period (keptWord Y U ++ [lb])))
      (currents (openedKeptWord D period (lb :: keptWord Y U)))
      (openedKeptChart S (keptWord Y U ++ [lb]))
      (openedKeptChart S (lb :: keptWord Y U)) :=
  bank_keptWord_cast_out S (keptWord_letter_tensor Y (U := U) b) (rhatCast_mem Y P b)

/-- **The reading of the passage of the word through a letter on the opened words**: out of the opened word of the
word beside the letter, into the opened word of the letter followed by the word. -/
def rhatOpened (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    Matrix (openedIdx S (lb :: keptWord Y U)) (openedIdx S (keptWord Y U) × Fin q) ℂ :=
  ((((rhat Y (wordPass Y P b)).submatrix id
      (Prod.map id (Equiv.cast (congrArg WI (wireKept_append period ((AlphY).rword U) [b]).symm))) :
        Matrix (openedIdx S (keptWord Y (FreeMonoidalCategory.of (Sum.inl b) ⊗ U)))
          (openedIdx S (keptWord Y U ++ [lb])) ℂ).submatrix
      (Prod.map id (Equiv.cast (congrArg WI (keptWord_letter_tensor Y (U := U) b).symm))) id) :
        Matrix (openedIdx S (lb :: keptWord Y U))
          (openedIdx S (keptWord Y U ++ [lb])) ℂ) *
    ofEquiv (openedLetterEquiv q S (keptWord Y U) (lb))

/-- The half-passage of a code through a letter is its opened half-passage. -/
theorem rhatPass_eq_opened (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    rhatPass Y P b = rhatOpened Y P b := by
  rw [rhatOpened, mul_ofEquiv]
  exact rhatPass_eq Y P b

set_option maxHeartbeats 4000000 in
/-- **The reading of the passage on the opened words is a member** (`rhatCons_mem`, `openedLetterSplit_mem`). -/
theorem rhatOpened_mem (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    rhatOpened Y P b ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U))) (shores (chargedLetterWord D period (lb))))
      (shores (openedKeptWord D period ((lb) :: keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U))) (currents (chargedLetterWord D period (lb))))
      (currents (openedKeptWord D period ((lb) :: keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (wordPinChart (chargedLetterWord D period (lb))))
      (openedKeptChart S ((lb) :: keptWord Y U)) :=
  (Lp).currentCodeMapBank_series (chart_iso_classical (openedKeptChart_iso S _))
    (openedLetterSplit_mem Y.xfer S C Y.positive (keptWord Y U) (lb)) (rhatCons_mem Y P b)

set_option maxHeartbeats 4000000 in
/-- The reading of the passage on the opened words, with the letter beside the opened word of the word. -/
theorem rhatOpened_mem' (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    rhatOpened Y P b ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U))) (shores (chargedLetterWord D period (lb))))
      (Fin.append (shores (oneSlotWord D period))
        (Fin.append (shores (chargedLetterWord D period (lb))) (shores (keptPalWord D period (keptWord Y U)))))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U))) (currents (chargedLetterWord D period (lb))))
      (Fin.append (currents (oneSlotWord D period))
        (Fin.append (currents (chargedLetterWord D period (lb))) (currents (keptPalWord D period (keptWord Y U)))))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (wordPinChart (chargedLetterWord D period (lb))))
      (orderedProductChart (oneSlotChart S)
        (orderedProductChart (wordPinChart (chargedLetterWord D period (lb)))
          (chargedWordChart D period (keptWord Y U)))) := by
  have h := (Lp).currentCodeMapBank_recastCuts (rhatOpened_mem Y P b) rfl rfl rfl
    ((shores_tensor (oneSlotWord D period) _).trans (congrArg (Fin.append (shores (oneSlotWord D period)))
      (shores_tensor (chargedLetterWord D period (lb)) (keptPalWord D period (keptWord Y U)))))
    rfl
    ((currents_tensor (oneSlotWord D period) _).trans (congrArg (Fin.append (currents (oneSlotWord D period)))
      (currents_tensor (chargedLetterWord D period (lb)) (keptPalWord D period (keptWord Y U)))))
    (Equiv.refl _) (Equiv.refl _) (Matrix.ext fun _ _ => rfl)
    (B' := orderedProductChart (oneSlotChart S)
      (orderedProductChart (wordPinChart (chargedLetterWord D period (lb))) (chargedWordChart D period (keptWord Y U))))
    (Matrix.ext fun _ _ => rfl)
  rwa [Equiv.coe_refl, Equiv.coe_refl, Matrix.submatrix_id_id] at h

set_option maxHeartbeats 4000000 in
/-- **The half-passage at the opened word through a letter is a member** (Lemmas 15.17 and 13.19), when the letter has
the typed letter of the letter `W` or `Wᵛ` of the passage: the passage of the one-slot algebra past the letter after
the reading of the passage of the word, on the opened word of the word followed by the letter. -/
theorem letterPassA_mem (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (a : Fin (Charged.dLetters period))
    (hc : chargeLetter (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) a =
      chargeLetter (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (lb)) :
    letterPassA Y P b a ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U))) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period (keptWord Y U))))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U))) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period (keptWord Y U))))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S (keptWord Y U))) := by
  have h3 := bank_letter_congr S hc.symm (rhatOpened_mem' Y P b)
  have hiso := orderedProductChart_isometry _ _ (oneSlotChart_iso S)
    (orderedProductChart_isometry _ _ (CodeRanges.letter_iso (D := D) a) (chargedWordChart_iso (D := D) (keptWord Y U)))
  have h4 := (Lp).currentCodeMapBank_series (by convert hiso) h3
    (pinPassWord_mem Y.xfer S C Y.positive Y.conj Y.keep a (keptWord Y U))
  rw [letterPassA, rhatPass_eq_opened]
  exact h4

/-- **The half-passage at the opened word through a left letter of charge `±1` is a member** (Lemma 15.17): the
field `passMem` of `CellLetterData`, for every word and every passage of the word through `W` and `Wᵛ`. -/
theorem letterPassA_left_mem (P : LetterPasses (AlphY) U e Pi mu u) (a : Fin (Charged.dLetters period))
    (ha : Charged.IsKeptD period a) (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    letterPassA Y P (letterOf (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) a ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U))) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period (keptWord Y U))))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U))) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period (keptWord Y U))))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S (keptWord Y U))) :=
  letterPassA_mem Y P _ a (chargeLetter_congr (D := D) (chargeOf_left_wire ha h))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
