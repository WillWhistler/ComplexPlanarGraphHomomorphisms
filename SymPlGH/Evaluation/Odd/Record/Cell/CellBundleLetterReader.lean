module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReaderNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the charged letters pass a code of the cell (Section 15)

Lemma 15.17 (the readers of the letters of charge `±1` pass the new codes, with the crossings of
the new codes with the old codes), Section 15 (every letter is read at the copied point of the
outer code of its shore), Lemma 13.19.

The readers of the charged letters are natural for the half-passages of a code of the cell on its range
(`cellReaderNew`, `cellReaderNewR`, the fields `readerNew` and `readerNewR` of `CellLetterData`), from its other
fields: the half-passage through the left letter of the grade is natural for the outer code of the shore of the letter
(`oldPass`), the range of the code is kept by the passages of the outer codes (`oldE`), and the crossing of the code
with the outer code is literal at the copied point (`flipL`, `flipR`; `reader_of_hom`). At a right letter the reader
is carried to the left carrier of its grade by the source identification (`srcMat_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

/-- **A crossing literal at a point** in the form of the flips: its column at the point is literal. -/
theorem passageBlock_col_of_flip {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    (Mx : Matrix (H × O) (O × H) ℂ) (p₀ : O)
    (h : Mx * (Matrix.single p₀ () (1 : ℂ) ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ Matrix.single p₀ () (1 : ℂ)).submatrix id (Equiv.prodComm _ _)) (x : O) :
    SymPlGH.CopyPartition.passageBlock Mx x p₀ = if x = p₀ then 1 else 0 := by
  ext h₁ h₂
  have e := congrFun (congrFun h (h₁, x)) ((), h₂)
  rw [Matrix.mul_apply, Finset.sum_eq_single (p₀, h₂)] at e
  · simp only [kroneckerMap_apply, Matrix.single_apply_same, Matrix.one_apply_eq, mul_one, Matrix.submatrix_apply,
      id, Equiv.prodComm_apply, Prod.swap] at e
    change Mx (h₁, x) (p₀, h₂) = _
    rw [e]
    by_cases hx : x = p₀
    · subst hx
      simp [Matrix.single_apply_same]
    · simp [hx, Matrix.single_apply_of_ne, Ne.symm hx]
  · rintro ⟨x', h'⟩ _ hne
    by_cases hx : x' = p₀
    · subst hx
      have hh : h' ≠ h₂ := fun e => hne (by rw [e])
      simp [Matrix.one_apply_ne hh]
    · simp [Matrix.single_apply, Ne.symm hx]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- The carrier of a left letter of charge `±1` is the left carrier of its kept grade. -/
theorem chargedCarrier_left (x : Fin (2 * period)) (hx : Charged.IsKept period x)
    (h : chargedShore period x = false) :
    chargedCarrier period S.V S.W x = S.W (Charged.keptGradeOf period x hx).1 := by
  have h0 : (Charged.letterEquiv period x).1 = false := h
  unfold chargedCarrier
  rw [Charged.keptGradeOf_val]
  simp [h0]

/-- The carrier of a right letter of charge `±1` is the right carrier of its kept grade. -/
theorem chargedCarrier_right (x : Fin (2 * period)) (hx : Charged.IsKept period x)
    (h : chargedShore period x = true) :
    chargedCarrier period S.V S.W x = S.V (Charged.keptGradeOf period x hx).1 := by
  have h0 : (Charged.letterEquiv period x).1 = true := h
  unfold chargedCarrier
  rw [Charged.keptGradeOf_val]
  simp [h0]

/-- **The reader of a left letter of charge `±1` passes the code on its range** (Lemma 15.17; the field
`readerNew` of `CellLetterData`). -/
theorem cellReaderNew
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U)) (K.embR * K.embRᴴ))
    (hpass : ∀ a ha (_ : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false),
      CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (chargedDCarrier period S.V S.W a))
        ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S (keptWord Y U))) (passAc Y Pw a ha))
    (hflip : oldMix S K.codeR (keptWord Y U) K.embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _)) :
    ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = false →
      ∀ (b d : K.codeR.H) (y : S.outer.X (chargedShore period x)),
        passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b d * (S.rd x).proj y =
          ∑ b', ∑ y', passageBlock (oldMix S K.codeR (keptWord Y U) K.embR (chargedShore period x))ᴴ b' d y' y •
            ((S.rd x).proj y' * passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b b') := by
  intro x hx hs b d
  set m := Charged.keptGradeOf period x hx with hmdef
  have ha := Charged.isKeptD_keptDLetter period false m
  have hside : (Charged.letterEquiv period (Charged.chargeOf period (Charged.keptDLetter period false m))).1 = false :=
    by rw [Charged.letterEquiv_keptDLetter]
  have hm : Charged.keptGradeOf period (Charged.chargeOf period (Charged.keptDLetter period false m)) ha = m :=
    Charged.keptGradeOf_keptDLetter period false m ha
  have hW : passWc Y K Pw m = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K.embR)ᴴ * passAc Y Pw _ ha *
      (K.embR ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
    have e := pass_eqc Y K Pw _ ha hside
    rw [hm] at e
    exact e.symm
  have hcar : chargedDCarrier period S.V S.W (Charged.keptDLetter period false m) =
      chargedCarrier period S.V S.W x := by
    rw [chargedDCarrier_left _ ha hside, hm, chargedCarrier_left (S := S) x hx hs]
  have hom := fun a' b' => hpass _ ha hside false a' b'
  simp only [CodeFamily.Carrier.tensor_pass, hcar] at hom
  have hP : K.codeR.P = 1 := rfl
  rw [hP] at hflip
  have col := passageBlock_col_of_flip _ _ hflip
  rw [hW]
  simp only [S.reader x]
  generalize hsh : chargedShore period x = o at hs ⊢
  subst hs
  intro y
  exact reader_of_hom ((chargedCarrier period S.V S.W x).pass false) (oldCable S false (keptWord Y U))
    (passAc Y Pw _ ha) K.embR (outerCopiedPoint S.charts false) K.embR_iso
    ((oldCarrier S (keptWord Y U)).unitary false).2 ((oldCarrier S (keptWord Y U)).unitary false).1 (hE false)
    hom col b d y

/-- **The reader of a right letter of charge `±1`, carried to the left carrier of its grade, passes the code on its
range** (Lemma 15.17; the field `readerNewR` of `CellLetterData`). -/
theorem cellReaderNewR
    (hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U)) (K.embR * K.embRᴴ))
    (hpass : ∀ a ha (_ : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false),
      CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (chargedDCarrier period S.V S.W a))
        ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S (keptWord Y U))) (passAc Y Pw a ha))
    (hflip : oldMix S K.codeR (keptWord Y U) K.embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _)) :
    ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = true →
      ∀ (b d : K.codeR.H) (y : S.outer.X (chargedShore period x)),
        passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b d *
            (srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y *
              (srcMat D (Charged.keptGradeOf period x hx))ᴴ) =
          ∑ b', ∑ y', passageBlock (oldMix S K.codeR (keptWord Y U) K.embR (chargedShore period x))ᴴ b' d y' y •
            ((srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y' *
              (srcMat D (Charged.keptGradeOf period x hx))ᴴ) *
              passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b b') := by
  intro x hx hs b d
  generalize hmg : Charged.keptGradeOf period x hx = m
  have ha := Charged.isKeptD_keptDLetter period false m
  have hside : (Charged.letterEquiv period (Charged.chargeOf period (Charged.keptDLetter period false m))).1 = false :=
    by rw [Charged.letterEquiv_keptDLetter]
  have hm : Charged.keptGradeOf period (Charged.chargeOf period (Charged.keptDLetter period false m)) ha = m :=
    Charged.keptGradeOf_keptDLetter period false m ha
  have hW : passWc Y K Pw m = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ K.embR)ᴴ * passAc Y Pw _ ha *
      (K.embR ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
    have e := pass_eqc Y K Pw _ ha hside
    rw [hm] at e
    exact e.symm
  have hcar : chargedDCarrier period S.V S.W (Charged.keptDLetter period false m) = S.W m.1 := by
    rw [chargedDCarrier_left _ ha hside, hm]
  have hsrc : ∀ j : S.outer.X true, srcMat D m * passageBlock ((S.V m.1).pass true) (outerCopiedPoint S.charts true) j *
      (srcMat D m)ᴴ = passageBlock ((S.W m.1).pass true) (outerCopiedPoint S.charts true) j := by
    intro j
    refine (congrArg (fun M => M * (srcMat D m)ᴴ)
      (srcMat_hom Y.M m true (outerCopiedPoint S.charts true) j).symm).trans ?_
    rw [Matrix.mul_assoc, srcMat_unitary Y.M m, Matrix.mul_one]
  have hom := fun a' b' => hpass _ ha hside true a' b'
  simp only [CodeFamily.Carrier.tensor_pass, hcar] at hom
  have hP : K.codeR.P = 1 := rfl
  rw [hP] at hflip
  have col := passageBlock_col_of_flip _ _ hflip
  have hcarV := chargedCarrier_right (S := S) x hx hs
  rw [hmg] at hcarV
  rw [hW]
  simp only [S.reader x, hcarV]
  generalize hsh : chargedShore period x = o at hs ⊢
  subst hs
  intro y
  have r := reader_of_hom ((S.W m.1).pass true) (oldCable S true (keptWord Y U))
    (passAc Y Pw _ ha) K.embR (outerCopiedPoint S.charts true) K.embR_iso
    ((oldCarrier S (keptWord Y U)).unitary true).2 ((oldCarrier S (keptWord Y U)).unitary true).1 (hE true)
    hom col b d y
  refine (congrArg (HMul.hMul _) (hsrc y)).trans (r.trans (Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun y' _ => ?_))
  exact congrArg (fun M => _ • (M * _)) (hsrc y').symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
