module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBaseChange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Opened.Notation

/-!
# The merge of two opened words is a member (Lemma 15.17 of (b) and the product of `A`)

Lemma 15.17 and its proof (the base change: the second pair of pins moved back across the first
word by the inverse passage of the one-slot algebra; the product of `A`, the COPY product of the one-slot
algebra), Theorem 15.11 (the passages of the outer codes through the letters are members; the
mixed passage of `O_L` and `O_R` is the literal exchange), Section 13.

* `pairPassage_mem`: the passage of the one-slot algebra through an object is a member when the passages of the two
  outer codes through it are;
* `wordPairPassage_mem`: the passage of the one-slot algebra through a word of charged letters is a member;
* `baseChange_mem`: the base change of two opened words is a member;
* `oneSlotCopy_mem`: the COPY product of the one-slot algebra is a member;
* `mergeOpened_mem`: the merge of two opened words into the opened word of their concatenation is a member, for all
  words.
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
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_refl ofEquiv_prod ofEquiv_trans mul_ofEquiv
  ofEquiv_mul)
open SymPlGH.Record.Direct (copyProduct)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

open scoped Notation.Lp Notation.cw_opened RNatCell.Notation.WI

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (S : ChargedSupportInputs D period pair)
  (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- A member equal to a matrix makes the matrix a member. -/
theorem bank_mem_of_eq {α : Type*} {s : Set α} {a b : α} (h : a ∈ s) (e : a = b) : b ∈ s := e ▸ h

/-! ## The one-slot algebra passing an object -/

include xfer C conj keep in
/-- **The passage of the one-slot algebra through an object is a member** (Lemma 13.19 and Theorem 15.11) when the
passages of the two outer codes through it are: the object passes the two outer codes by the inverses of their
passages, successively. -/
theorem pairPassage_mem {K : Type} [Fintype K] [DecidableEq K] {U : Word (Letter Lp)}
    {F : Matrix (Fin (len U) → Fin q ⊕ Fin q) K ℂ} (fIso : Fᴴ * F = 1) (Pc : S.outer.Carrier K)
    (hp : ∀ o, Pc.pass o ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period o)) (shores U))
      (Fin.append (shores U) (shores (outerCodeWord D period o)))
      (Fin.append (currents (outerCodeWord D period o)) (currents U))
      (Fin.append (currents U) (currents (outerCodeWord D period o)))
      (orderedProductChart (outerCodeChart S.charts o) F) (orderedProductChart F (outerCodeChart S.charts o))) :
    pairPassage (S := S) Pc ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (shores U)) (Fin.append (shores U) (shores (oneSlotWord D period)))
      (Fin.append (currents (oneSlotWord D period)) (currents U))
      (Fin.append (currents U) (currents (oneSlotWord D period)))
      (orderedProductChart (oneSlotChart S) F) (orderedProductChart F (oneSlotChart S)) := by
  have hm := (Lp).currentCodeMapBank_successiveCarrierPassage fIso
    (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts true)
    (local_adjoint C conj keep (hp false)) (local_adjoint C conj keep (hp true))
    (outerCode_wire xfer S.charts false) (outerCode_wire xfer S.charts true)
  have hm' := local_adjoint C conj keep hm
  have e : pairPassage (S := S) Pc = (successiveCarrierPassage (Pc.pass false)ᴴ (Pc.pass true)ᴴ)ᴴ := by
    rw [successiveCarrierPassage_adjoint, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [e]
  refine (Lp).currentCodeMapBank_recastCuts hm' rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg (fun f => Fin.append f (shores U))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (Fin.append (shores U))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (fun f => Fin.append f (currents U))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (congrArg (Fin.append (currents U))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · ext z ⟨⟨x, y⟩, y'⟩
    rfl
  · ext z ⟨x, ⟨y, y'⟩⟩
    rfl

include xfer C positive conj keep in
/-- **The passage of the one-slot algebra through a word of charged letters is a member** (Lemma 13.19): the outer codes
pass the word letter by letter. -/
theorem wordPairPassage_mem (w : List (Fin (Charged.dLetters period))) :
    pairPassage (S := S) (oldWordCarrier S w) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (oneSlotWord D period)) (shores (cw w)))
      (Fin.append (shores (cw w)) (shores (oneSlotWord D period)))
      (Fin.append (currents (oneSlotWord D period)) (currents (cw w)))
      (Fin.append (currents (cw w)) (currents (oneSlotWord D period)))
      (orderedProductChart (oneSlotChart S) (chargedWordChart D period w))
      (orderedProductChart (chargedWordChart D period w) (oneSlotChart S)) :=
  pairPassage_mem xfer S C conj keep (chargedWordChart_iso w) (oldWordCarrier S w) fun o => by
    rw [oldWordCarrier_pass]
    exact listCable_mem C positive (outerCodeChart_iso S.charts o) (outerCode_wire xfer S.charts o) _ w
      (fun a _ => chargedPass_mem xfer S a o)

/-! ## The base change and the product of the one-slot algebra -/

include xfer C positive conj keep in
/-- **The base change of two opened words is a member** (Lemma 15.17 of (b)): the second pair of pins moved back
across the first word by the inverse passage of the one-slot algebra through it. -/
theorem baseChange_mem (w w' : List (Fin (Charged.dLetters period))) :
    baseChange S w w' ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period w)) (shores (openedKeptWord D period w')))
      (Fin.append (Fin.append (shores (oneSlotWord D period)) (shores (oneSlotWord D period)))
        (Fin.append (shores (cw w)) (shores (cw w'))))
      (Fin.append (currents (openedKeptWord D period w)) (currents (openedKeptWord D period w')))
      (Fin.append (Fin.append (currents (oneSlotWord D period)) (currents (oneSlotWord D period)))
        (Fin.append (currents (cw w)) (currents (cw w'))))
      (orderedProductChart (openedKeptChart S w) (openedKeptChart S w'))
      (orderedProductChart (orderedProductChart (oneSlotChart S) (oneSlotChart S))
        (orderedProductChart (chargedWordChart D period w) (chargedWordChart D period w'))) := by
  have hQ := local_adjoint C conj keep (wordPairPassage_mem xfer S C positive conj keep w)
  have h1 := (Lp).currentCodeMapBank_assocOutputRight ((Lp).currentCodeMapBank_assocInputRight
    ((Lp).currentCodeMapBank_parallel hQ (chargedWordChart_wire C positive w')))
  have h2 := (Lp).currentCodeMapBank_assocOutputLeft ((Lp).currentCodeMapBank_assocInputLeft
    ((Lp).currentCodeMapBank_parallel (oneSlot_wire S xfer) h1))
  have e : baseChange S w w' = ((((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
      ((((pairPassage (S := S) (oldWordCarrier S w))ᴴ ⊗ₖ (1 : Matrix (WI w') (WI w') ℂ)).submatrix id
        (Equiv.prodAssoc _ _ _).symm).submatrix (Equiv.prodAssoc _ _ _).symm id)).submatrix id
          (Equiv.prodAssoc _ _ _)).submatrix (Equiv.prodAssoc _ _ _) id) := by
    ext i j
    rfl
  rw [e]
  refine (Lp).currentCodeMapBank_recastCuts h2 rfl rfl ?_ rfl ?_ rfl (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg₂ Fin.append (shores_tensor (oneSlotWord D period) (cw w))
      (shores_tensor (oneSlotWord D period) (cw w'))).symm
  · exact (congrArg₂ Fin.append (currents_tensor (oneSlotWord D period) (cw w))
      (currents_tensor (oneSlotWord D period) (cw w'))).symm
  · ext z j
    rfl
  · ext z j
    rfl

/-- The swap of the middle factors of two pairs. -/
def middleSwap (A B : Type) : (A × B) × (A × B) ≃ (A × A) × (B × B) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

include xfer roots in
/-- **The COPY product of the one-slot algebra is a member** (for Lemma 15.17): the COPY products of the two
outer codes after the literal exchange of the middle factors. -/
theorem oneSlotCopy_mem : copyProduct (oneSlotPt S) ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (oneSlotWord D period)) (shores (oneSlotWord D period))) (shores (oneSlotWord D period))
    (Fin.append (currents (oneSlotWord D period)) (currents (oneSlotWord D period))) (currents (oneSlotWord D period))
    (orderedProductChart (oneSlotChart S) (oneSlotChart S)) (oneSlotChart S) := by
  have hx := outerCode_cross xfer S.charts S.hL S.hR true false
  have inner := (Lp).currentCodeMapBank_assocOutputRight ((Lp).currentCodeMapBank_assocInputRight
    ((Lp).currentCodeMapBank_parallel hx (outerCode_wire xfer S.charts true)))
  have sw := (Lp).currentCodeMapBank_assocOutputLeft ((Lp).currentCodeMapBank_assocInputLeft
    ((Lp).currentCodeMapBank_parallel (outerCode_wire xfer S.charts false) inner))
  have swm : ofEquiv (middleSwap (S.outer.X false) (S.outer.X true)) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (outerCodeWord D period false)) (shores (outerCodeWord D period true)))
        (Fin.append (shores (outerCodeWord D period false)) (shores (outerCodeWord D period true))))
      (Fin.append (Fin.append (shores (outerCodeWord D period false)) (shores (outerCodeWord D period false)))
        (Fin.append (shores (outerCodeWord D period true)) (shores (outerCodeWord D period true))))
      (Fin.append (Fin.append (currents (outerCodeWord D period false)) (currents (outerCodeWord D period true)))
        (Fin.append (currents (outerCodeWord D period false)) (currents (outerCodeWord D period true))))
      (Fin.append (Fin.append (currents (outerCodeWord D period false)) (currents (outerCodeWord D period false)))
        (Fin.append (currents (outerCodeWord D period true)) (currents (outerCodeWord D period true))))
      (orderedProductChart (orderedProductChart (outerCodeChart S.charts false) (outerCodeChart S.charts true))
        (orderedProductChart (outerCodeChart S.charts false) (outerCodeChart S.charts true)))
      (orderedProductChart (orderedProductChart (outerCodeChart S.charts false) (outerCodeChart S.charts false))
        (orderedProductChart (outerCodeChart S.charts true) (outerCodeChart S.charts true))) := by
    refine bank_mem_of_eq sw ?_
    ext i j
    obtain ⟨⟨f₁, f₂⟩, ⟨t₁, t₂⟩⟩ := i
    obtain ⟨⟨f, t⟩, ⟨f', t'⟩⟩ := j
    change (if f₁ = f then (1 : ℂ) else 0) * ((if (t₁, f₂) = (t, f') then (1 : ℂ) else 0) *
        (if t₂ = t' then (1 : ℂ) else 0)) =
      (if ((f₁, f₂), (t₁, t₂)) = ((f, f'), (t, t')) then (1 : ℂ) else 0)
    simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap,
      Prod.mk.injEq, id]
    by_cases a : f₁ = f <;> by_cases b : f₂ = f' <;> by_cases c : t₁ = t <;> by_cases d : t₂ = t' <;>
      simp [a, b, c, d, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply]
  have hcp := (Lp).currentCodeMapBank_parallel (outerCode_mul xfer S.charts roots false)
    (outerCode_mul xfer S.charts roots true)
  have hiso := orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts false))
    (orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts true) (outerCodeChart_iso S.charts true))
  have h := (Lp).currentCodeMapBank_series (chart_iso_classical hiso) swm hcp
  have ecp : copyProduct (oneSlotPt S) = (copyProduct (S.outer.X false) ⊗ₖ copyProduct (S.outer.X true)) *
      ofEquiv (middleSwap (S.outer.X false) (S.outer.X true)) := by
    rw [mul_ofEquiv]
    ext ⟨f₀, t₀⟩ ⟨⟨f, t⟩, ⟨f', t'⟩⟩
    simp only [copyProduct, Matrix.submatrix_apply, kroneckerMap_apply, middleSwap, Equiv.coe_fn_mk, id,
      Prod.mk.injEq]
    by_cases a : f = f₀ <;> by_cases b : f' = f₀ <;> by_cases c : t = t₀ <;> by_cases d : t' = t₀ <;>
      simp [a, b, c, d]
  rw [ecp]
  refine (Lp).currentCodeMapBank_recastCuts h rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (congrArg₂ Fin.append (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))
      (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (shores_tensor (outerCodeWord D period false) (outerCodeWord D period true)).symm
  · exact (congrArg₂ Fin.append (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))
      (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true))).symm
  · exact (currents_tensor (outerCodeWord D period false) (outerCodeWord D period true)).symm
  · ext z j
    rfl
  · ext z j
    rfl

/-! ## The merge -/

include xfer C positive conj keep roots in
/-- **The merge of two opened words into the opened word of their concatenation is a member** (Lemma 15.17 of (b)
and the product of `A`): the base change, the COPY product of the one-slot algebra beside the two words, and the
coordinates of the concatenation (`wordSplit_mem`). -/
theorem mergeOpened_mem (w w' : List (Fin (Charged.dLetters period))) :
    mergeOpened S w w' ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period w)) (shores (openedKeptWord D period w')))
      (shores (openedKeptWord D period (w ++ w')))
      (Fin.append (currents (openedKeptWord D period w)) (currents (openedKeptWord D period w')))
      (currents (openedKeptWord D period (w ++ w')))
      (orderedProductChart (openedKeptChart S w) (openedKeptChart S w'))
      (openedKeptChart S (w ++ w')) := by
  have hb := baseChange_mem xfer S C positive conj keep w w'
  have hwire := (Lp).currentCodeMapBank_parallel (chargedWordChart_wire C positive w)
    (chargedWordChart_wire C positive w')
  rw [Matrix.one_kronecker_one] at hwire
  have hc := (Lp).currentCodeMapBank_parallel (oneSlotCopy_mem xfer S roots) hwire
  have hs := (Lp).currentCodeMapBank_parallel (oneSlot_wire S xfer) (wordSplit_mem C positive w w')
  have iso1 := orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (oneSlotChart_iso S)
    (oneSlotChart_iso S)) (orderedProductChart_isometry _ _ (chargedWordChart_iso (D := D) w)
      (chargedWordChart_iso (D := D) w'))
  have iso2 := orderedProductChart_isometry _ _ (oneSlotChart_iso S)
    (orderedProductChart_isometry _ _ (chargedWordChart_iso (D := D) w) (chargedWordChart_iso (D := D) w'))
  have h1 := (Lp).currentCodeMapBank_series (by convert iso1) hb hc
  have h2 := (Lp).currentCodeMapBank_series (by convert iso2) h1 hs
  have e : mergeOpened S w w' = ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ wordSplit q w w') *
      ((copyProduct (oneSlotPt S) ⊗ₖ (1 : Matrix (WI w × WI w') (WI w × WI w') ℂ)) * baseChange S w w') := by
    rw [wordSplit, ofEquiv_oneKron, ofEquiv_mul]
    rfl
  rw [e]
  refine (Lp).currentCodeMapBank_recastCuts h2 rfl rfl rfl ?_ rfl ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (shores_tensor (oneSlotWord D period) (cw (w ++ w'))).symm
  · exact (currents_tensor (oneSlotWord D period) (cw (w ++ w'))).symm
  · ext z j
    rfl
  · ext z j
    rfl

end SymPlGH.Evaluation.Odd.Record
