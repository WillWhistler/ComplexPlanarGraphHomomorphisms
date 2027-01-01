module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassages
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Opened.Notation

/-!
# The opened word of a word followed by a letter, and the pins passing a letter (Lemmas 13.19 and 15.17)

Lemma 13.19 (a word is the tensor product of its letters; successive passages through a word),
Lemma 15.17 (the opened words of the codes), Theorem 15.11 (the passages of the
outer codes through the charged letters are members).

* `wordSplit_mem`: the coordinates of a concatenation `v ++ w` of words of charged letters are the pairs of coordinates
  of the two words, as a member between the ordered product of the charts and the chart of the concatenation;
* `openedLetterSplit_mem`: the opened word of `w ++ [l]` is the opened word of `w` beside the letter `l`, as a member;
* `pinPass_mem`, `pinPassWord_mem`: the passage of the one-slot algebra (the pins of the two outer codes) past a letter
  is a member, and so is the same passage beside a word of charged letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_refl ofEquiv_prod ofEquiv_trans mul_ofEquiv)
open scoped Kronecker

/-! ## Permutation matrices -/

section Perm

variable {X Y X' Y' A : Type} [DecidableEq Y] [DecidableEq Y'] [DecidableEq A]

/-- A permutation matrix read along bijections of its rows and columns is a permutation matrix. -/
theorem ofEquiv_submatrix_equiv (e : X ≃ Y) (t : Y' ≃ Y) (s : X' ≃ X) :
    (ofEquiv e).submatrix t s = ofEquiv ((s.trans e).trans t.symm) := by
  ext i j
  simp only [Matrix.submatrix_apply, ofEquiv_apply, Equiv.trans_apply, Equiv.eq_symm_apply]

/-- A permutation matrix read along a bijection of its columns is a permutation matrix. -/
theorem ofEquiv_submatrix_cols (e : X ≃ Y) (s : X' ≃ X) : (ofEquiv e).submatrix id s = ofEquiv (s.trans e) := by
  ext i j
  simp only [Matrix.submatrix_apply, ofEquiv_apply, Equiv.trans_apply, id]
  exact if_congr Iff.rfl rfl rfl

/-- The identity beside a permutation matrix is a permutation matrix. -/
theorem ofEquiv_oneKron (e : X ≃ Y) :
    (1 : Matrix A A ℂ) ⊗ₖ ofEquiv e = ofEquiv ((Equiv.refl A).prodCongr e) := by
  rw [← ofEquiv_refl, ofEquiv_prod]

end Perm

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

open scoped Notation.Lp Notation.cw_opened RNatCell.Notation.WI

/-! ## The coordinates of a concatenation -/

section Split

variable (q) in
/-- **The coordinates of a concatenation as the pairs of coordinates of its two words**, as a matrix. -/
def wordSplit (v w : List (Fin (Charged.dLetters period))) : Matrix (WI (v ++ w)) (WI v × WI w) ℂ :=
  ofEquiv (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) v w).symm

/-- **The coordinates of a concatenation are the pairs of coordinates of its words** (Lemma 13.19), as a member between
the ordered product of the charts of the two words and the chart of the concatenation. -/
theorem wordSplit_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    ∀ v w : List (Fin (Charged.dLetters period)), wordSplit q v w ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (cw v)) (shores (cw w))) (shores (cw (v ++ w)))
      (Fin.append (currents (cw v)) (currents (cw w))) (currents (cw (v ++ w)))
      (orderedProductChart (chargedWordChart D period v) (chargedWordChart D period w))
      (chargedWordChart D period (v ++ w))
  | [], w => by
    have hw := chargedWordChart_wire C positive w
    have h := (Lp).currentCodeMapBank_recastCuts (u' := Fin.append (shores (cw [])) (shores (cw w)))
      (p' := Fin.append (currents (cw [])) (currents (cw w))) (v' := shores (cw w)) (q' := currents (cw w))
      (A' := orderedProductChart (chargedWordChart D period []) (chargedWordChart D period w))
      (B' := chargedWordChart D period w)
      hw (Nat.zero_add _) rfl (Fin.append_left_nil _ _ rfl).symm rfl (Fin.append_left_nil _ _ rfl).symm rfl
      (Equiv.punitProd _) (Equiv.refl _) ?_ (by ext z x; rfl)
    · rw [← ofEquiv_refl, ofEquiv_submatrix_equiv] at h
      exact h
    · ext z ⟨u, x⟩
      change chargedWordChart D period w (z ∘ Fin.cast _) x = (1 : ℂ) * chargedWordChart D period w _ x
      rw [one_mul]
      exact congrArg (fun z' => chargedWordChart D period w z' x)
        (funext fun i => congrArg z (Fin.ext (Nat.zero_add _).symm))
  | a :: v, w => by
    have h1 := (Lp).currentCodeMapBank_parallel (CodeRanges.letter_wire C positive a) (wordSplit_mem C positive v w)
    have h2 := (Lp).currentCodeMapBank_assocInputLeft h1
    have e : wordSplit q (a :: v) w = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ wordSplit q v w).submatrix id
        (Equiv.prodAssoc _ _ _) := by
      rw [wordSplit, wordSplit, ofEquiv_oneKron, ofEquiv_submatrix_cols]
      rfl
    rw [e]
    refine (Lp).currentCodeMapBank_recastCuts h2 rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
    · exact (congrArg (fun f => Fin.append f (shores (cw w)))
        (shores_tensor (chargedLetterWord D period a) (cw v))).symm
    · exact (shores_tensor (chargedLetterWord D period a) (cw (v ++ w))).symm
    · exact (congrArg (fun f => Fin.append f (currents (cw w)))
        (currents_tensor (chargedLetterWord D period a) (cw v))).symm
    · exact (currents_tensor (chargedLetterWord D period a) (cw (v ++ w))).symm
    · ext z ⟨⟨x, y⟩, y'⟩
      rfl
    · ext z ⟨x, y⟩
      rfl

end Split

/-! ## The pins passing a letter, and the opened word beside a letter -/

section Pins

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (S : ChargedSupportInputs D period pair)
  (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer C conj keep in
/-- **The passage of the one-slot algebra past a letter is a member** (Lemma 13.19 and Theorem 15.11): the letter
passes the two outer codes by the inverses of their passages through it, successively. -/
theorem pinPass_mem (a : Fin (Charged.dLetters period)) :
    pairPassage (S := S) (chargedDCarrier period S.V S.W a) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (oneSlotWord D period)))
      (Fin.append (currents (oneSlotWord D period)) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (oneSlotWord D period)))
      (orderedProductChart (oneSlotChart S) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (oneSlotChart S)) := by
  have hf := local_adjoint C conj keep (chargedPass_mem xfer S a false)
  have ht := local_adjoint C conj keep (chargedPass_mem xfer S a true)
  have hm := (Lp).currentCodeMapBank_successiveCarrierPassage (CodeRanges.letter_iso a)
    (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts true) hf ht
    (outerCode_wire xfer S.charts false) (outerCode_wire xfer S.charts true)
  have hm' := local_adjoint C conj keep hm
  have e : pairPassage (S := S) (chargedDCarrier period S.V S.W a) = (successiveCarrierPassage
      ((chargedDCarrier period S.V S.W a).pass false)ᴴ ((chargedDCarrier period S.V S.W a).pass true)ᴴ)ᴴ := by
    rw [successiveCarrierPassage_adjoint, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [e]
  refine (Lp).currentCodeMapBank_recastCuts hm' rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (fun f => Fin.append f (shores (chargedLetterWord D period a)))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (Fin.append (shores (chargedLetterWord D period a)))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (fun f => Fin.append f (currents (chargedLetterWord D period a)))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (Fin.append (currents (chargedLetterWord D period a)))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · ext z ⟨⟨x, y⟩, y'⟩
    rfl
  · ext z ⟨x, ⟨y, y'⟩⟩
    rfl

include xfer C positive conj keep in
/-- **The passage of the one-slot algebra past a letter beside a word is a member** at the opened word of the word
Lemma 13.19: the passage of the pins beside the identity of the word. -/
theorem pinPassWord_mem (a : Fin (Charged.dLetters period)) (k : List (Fin (Charged.dLetters period))) :
    Fine.passInMat (pairPassage (S := S) (chargedDCarrier period S.V S.W a)) (WI k) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (Fin.append (shores (chargedLetterWord D period a)) (shores (cw k))))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period k)))
      (Fin.append (currents (oneSlotWord D period))
        (Fin.append (currents (chargedLetterWord D period a)) (currents (cw k))))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period k)))
      (orderedProductChart (oneSlotChart S)
        (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (chargedWordChart D period k)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S k)) := by
  have h1 := (Lp).currentCodeMapBank_parallel (pinPass_mem xfer S C conj keep a) (chargedWordChart_wire C positive k)
  have h2 := (Lp).currentCodeMapBank_assocOutputRight ((Lp).currentCodeMapBank_assocInputRight h1)
  have e : Fine.passInMat (pairPassage (S := S) (chargedDCarrier period S.V S.W a)) (WI k) =
      (((pairPassage (S := S) (chargedDCarrier period S.V S.W a) ⊗ₖ (1 : Matrix (WI k) (WI k) ℂ)).submatrix id
        (Equiv.prodAssoc _ _ _).symm).submatrix (Equiv.prodAssoc _ _ _).symm id) := by
    ext ⟨x, ⟨p, w⟩⟩ ⟨p', ⟨x', w'⟩⟩
    rfl
  rw [e]
  refine (Lp).currentCodeMapBank_recastCuts h2 rfl rfl rfl ?_ rfl ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (Fin.append (shores (chargedLetterWord D period a)))
      (shores_tensor (oneSlotWord D period) (cw k))).symm
  · exact (congrArg (Fin.append (currents (chargedLetterWord D period a)))
      (currents_tensor (oneSlotWord D period) (cw k))).symm
  · ext z ⟨p, ⟨x, w⟩⟩
    rfl
  · ext z ⟨x, ⟨p, w⟩⟩
    rfl

variable (q) in
/-- **The coordinates of the opened word of `k ++ [l]` as those of the opened word of `k` beside the letter.** -/
def openedLetterEquiv (k : List (Fin (Charged.dLetters period))) (l : Fin (Charged.dLetters period)) :
    (oneSlotPt S × WI k) × Fin q ≃ oneSlotPt S × WI (k ++ [l]) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr (Equiv.prodPUnit (Fin q)).symm).trans
      (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) k [l]).symm))

include xfer C positive in
/-- **The opened word of `k ++ [l]` is the opened word of `k` beside the letter `l`**
(Lemmas 13.19 and 15.17), as a member:
the permutation of the coordinates. -/
theorem openedLetterSplit_mem (k : List (Fin (Charged.dLetters period))) (l : Fin (Charged.dLetters period)) :
    ofEquiv (openedLetterEquiv q S k l) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period k)) (shores (chargedLetterWord D period l)))
      (shores (openedKeptWord D period (k ++ [l])))
      (Fin.append (currents (openedKeptWord D period k)) (currents (chargedLetterWord D period l)))
      (currents (openedKeptWord D period (k ++ [l])))
      (orderedProductChart (openedKeptChart S k) (wordPinChart (chargedLetterWord D period l)))
      (openedKeptChart S (k ++ [l])) := by
  have r := (Lp).currentCodeMapBank_recastCuts (u' := shores (chargedLetterWord D period l))
    (p' := currents (chargedLetterWord D period l)) (v' := shores (cw [l])) (q' := currents (cw [l]))
    (A' := wordPinChart (chargedLetterWord D period l)) (B' := chargedWordChart D period [l])
    (CodeRanges.letter_wire C positive l) rfl (Nat.add_zero _) rfl
    ((shores_tensor (chargedLetterWord D period l) (cw [])).trans (Fin.append_right_nil _ _ rfl)).symm rfl
    ((currents_tensor (chargedLetterWord D period l) (cw [])).trans (Fin.append_right_nil _ _ rfl)).symm
    (Equiv.refl _) (Equiv.prodPUnit _) (by ext z x; rfl) ?_
  · rw [← ofEquiv_refl, ofEquiv_submatrix_equiv] at r
    have h1 := (Lp).currentCodeMapBank_parallel (chargedWordChart_wire C positive k) r
    have h2 := (Lp).currentCodeMapBank_series
      (by convert orderedProductChart_isometry _ _ (chargedWordChart_iso (D := D) k) (chargedWordChart_iso [l])) h1
      (wordSplit_mem C positive k [l])
    have h3 := (Lp).currentCodeMapBank_assocInputLeft ((Lp).currentCodeMapBank_parallel (oneSlot_wire S xfer) h2)
    have e : ofEquiv (openedLetterEquiv q S k l) = ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        (wordSplit q k [l] * ((1 : Matrix (WI k) (WI k) ℂ) ⊗ₖ
          ofEquiv (((Equiv.refl (Fin q)).trans (Equiv.refl (Fin q))).trans (Equiv.prodPUnit (Fin q)).symm)))).submatrix
        id (Equiv.prodAssoc _ _ _) := by
      rw [wordSplit, ofEquiv_oneKron, ofEquiv_trans, ofEquiv_oneKron, ofEquiv_submatrix_cols]
      rfl
    rw [e]
    refine (Lp).currentCodeMapBank_recastCuts h3 rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
    · exact (congrArg (fun f => Fin.append f (shores (chargedLetterWord D period l)))
        (shores_tensor (oneSlotWord D period) (cw k))).symm
    · exact (shores_tensor (oneSlotWord D period) (cw (k ++ [l]))).symm
    · exact (congrArg (fun f => Fin.append f (currents (chargedLetterWord D period l)))
        (currents_tensor (oneSlotWord D period) (cw k))).symm
    · exact (currents_tensor (oneSlotWord D period) (cw (k ++ [l]))).symm
    · ext z ⟨⟨p, w⟩, x⟩
      rfl
    · ext z ⟨p, w⟩
      rfl
  · ext z ⟨x, u⟩
    change wordPinChart (chargedLetterWord D period l) (z ∘ Fin.cast _) x =
      wordPinChart (chargedLetterWord D period l) (fun i => z (Fin.castAdd 0 i)) x * 1
    rw [mul_one]
    rfl

end Pins

end SymPlGH.Evaluation.Odd.Record
