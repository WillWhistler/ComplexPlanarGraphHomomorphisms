module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# A code of the cell given at the left letters (Section 15)

See Section 15.

A code `K` given on a word of the cell (`CellWordCode`) with passages `Pw` of its word through `W` and `Wᵛ`
(`LetterPasses`) is a new code given at the left letters (`cellLeftOpenedCode`): on the range of the code, with the
half-passages `passWc` and `passAc`, their passage laws, the passage equation, the range and the mates at a period above
`2`, and the bank fields of the code; the remaining data (the members of the half-passages, the readers, old
naturality, the algebraic entries of the half-passages and the flips) are the fields of `CellLetterData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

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

/-- **The data of a code of the cell at its opened word beyond its half-passages** (for Lemma 15.17): the
passage of the one-slot algebra past the base word of the code and the merge of two opened words (for the product),
the members of the half-passages, the readers of the charges of charge `±1`, old naturality, the algebraic
entries of the half-passages and the flips of the reference points. -/
structure CellLetterData where
  hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U))
  hmerge : mergeOpened S (keptWord Y U) (keptWord Y U) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U)))
        (shores (openedKeptWord D period (keptWord Y U))))
      (shores (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U)))
        (currents (openedKeptWord D period (keptWord Y U))))
      (currents (openedKeptWord D period (keptWord Y U ++ keptWord Y U)))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
      (openedKeptChart S (keptWord Y U ++ keptWord Y U))
  passMem : ∀ a ha (_ : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false),
    passAc Y Pw a ha ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y U))) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period (keptWord Y U))))
      (Fin.append (currents (openedKeptWord D period (keptWord Y U))) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period (keptWord Y U))))
      (orderedProductChart (openedKeptChart S (keptWord Y U)) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S (keptWord Y U)))
  readerNew : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = false →
    ∀ (b d : K.codeR.H) (y : S.outer.X (chargedShore period x)),
      passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b d * (S.rd x).proj y =
        ∑ b', ∑ y', passageBlock (oldMix S K.codeR (keptWord Y U) K.embR (chargedShore period x))ᴴ b' d y' y •
          ((S.rd x).proj y' * passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b b')
  readerNewR : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = true →
    ∀ (b d : K.codeR.H) (y : S.outer.X (chargedShore period x)),
      passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b d *
          (srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y *
            (srcMat D (Charged.keptGradeOf period x hx))ᴴ) =
        ∑ b', ∑ y', passageBlock (oldMix S K.codeR (keptWord Y U) K.embR (chargedShore period x))ᴴ b' d y' y •
          ((srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y' *
            (srcMat D (Charged.keptGradeOf period x hx))ᴴ) *
            passageBlock (passWc Y K Pw (Charged.keptGradeOf period x hx)) b b')
  oldE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U)) (K.embR * K.embRᴴ)
  oldP : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
    (K.embR * K.codeR.P * K.embRᴴ)
  oldMul : CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (oldCarrier S (keptWord Y U)))
    (oldCarrier S (keptWord Y U)) K.mulW
  oldUnit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S (keptWord Y U)) K.unitW
  oldPass : ∀ a ha (_ : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false),
    CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (chargedDCarrier period S.V S.W a))
      ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S (keptWord Y U))) (passAc Y Pw a ha)
  flipL : oldMix S K.codeR (keptWord Y U) K.embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ K.codeR.P) =
    (K.codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)
  flipR : oldMix S K.codeR (keptWord Y U) K.embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ K.codeR.P) =
    (K.codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)

/-- **The half-passages of the code on its range have algebraic entries** (for Lemma 15.17): the
half-passage at the opened
word through the left letter of the grade is a member, and the isometry of the code on its range has algebraic
entries. -/
theorem passWc_algebraic (Hd : CellLetterData Y K Pw) (m : Charged.KeptGrade period) :
    ∀ p r, IsAlgebraic ℚ (passWc Y K Pw m p r) := by
  have ha := Charged.isKeptD_keptDLetter period false m
  have h := LeftOpenedCode.keptDLetter_false_left m
  have hA := bank_entries_algebraic (Lp)
    (orderedProductChart_isometry _ _ (openedKeptChart_iso S _) (wordPinChart_iso _))
    (orderedProductChart_isometry _ _ (wordPinChart_iso _) (openedKeptChart_iso S _))
    (orderedProductChart_algebraic (openedKeptChart_algebraic S _) (wordPinChart_algebraic _))
    (orderedProductChart_algebraic (wordPinChart_algebraic _) (openedKeptChart_algebraic S _))
    (Hd.passMem _ ha h)
  have e := pass_eqc Y K Pw _ ha h
  rw [Charged.keptGradeOf_keptDLetter] at e
  rw [← e]
  exact AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose (AlgEntries.kronecker AlgEntries.one
    K.embR_algebraic)) hA) (AlgEntries.kronecker K.embR_algebraic AlgEntries.one)

/-- **A code of the cell is a new code given at the left letters** (for Lemma 15.17): on the range of the code,
with the half-passages through `W` and `Wᵛ` compressed to it, for a period above `2`. -/
def cellLeftOpenedCode (hper : 2 < period) (Hd : CellLetterData Y K Pw) : LeftOpenedCode S where
  code := K.codeR
  word := keptWord Y U
  kept := wireKept_kept ((AlphY).rword U)
  emb := K.embR
  embIso := K.embR_iso
  embAlgebraic := K.embR_algebraic
  full := K.full_r
  proj := K.projR
  unitW := K.unitW
  unitMem := K.unitMem
  unitEq := K.unit_eq_r
  mulW := K.mulW
  mulMem := K.mulMem Hd.hmerge
  mulEq := K.mul_eq_r Hd.hpass
  passW := passWc Y K Pw
  passW_laws := passWc_laws Y K Pw
  passA a ha _ := passAc Y Pw a ha
  passMem := Hd.passMem
  passEq a ha h := pass_eqc Y K Pw a ha h
  passRange a ha h := pass_rangec Y K Pw a ha h
  mateW := mateWc Y K Pw hper
  readerNew := Hd.readerNew
  readerNewR := Hd.readerNewR
  oldE := Hd.oldE
  oldP := Hd.oldP
  oldMul := Hd.oldMul
  oldUnit := Hd.oldUnit
  oldPass := Hd.oldPass
  P_algebraic := K.codeR_P_algebraic
  m_algebraic := K.codeR_m_algebraic Hd.hpass Hd.hmerge
  η_algebraic := K.codeR_η_algebraic
  passW_algebraic m := passWc_algebraic Y K Pw Hd m
  flipL := Hd.flipL
  flipR := Hd.flipR

end RNatCell

end SymPlGH.Evaluation.Odd.Record
