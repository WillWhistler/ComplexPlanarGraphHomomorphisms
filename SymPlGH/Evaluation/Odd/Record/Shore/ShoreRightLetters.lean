module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters

/-!
# The base letters of the mirror shore (Section 15, Lemma 15.16 and Theorem 15.11)

Section 15 (the carriers of the two shores), Lemma 15.16 (the mirror shore on
`V_(R,-1)` with `N' = F(A_R)` and the fine carrier `D_R`), Theorem 15.11 (the charged carriers),
Theorem 15.11 (`D_R` in `A_R` through `J_R`).

At the matrices `M` of the shores, the carriers of the mirror shore are base letters: `V_(R,-1) = V 1` and
`V_(R,1) = V (N − 1)` are the right charged carriers of grades `1` and `N − 1` (`mirrorR1`, `mirrorRv`), `A_R = V 0`
(`rightHostAR`), and `D_R` is the fine base letter on the pin of `A_R` through the fine incidence `J_R`, whose identity
at the fine chart is the wire of the right fine strand of the fine family transferred to the local palette
(`rightFine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts)

/-- The right letter `R1` is the grade-one carrier of the true shore. -/
theorem rightR1_eq : M.R1 = S.gradeCarrier true 1 :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.R1_false.trans (S.passV 1).2.symm
    · exact M.R1_true.trans (S.passV 1).1.symm)

/-- The right letter `Rv` is the grade `period - 1` carrier of the true shore. -/
theorem rightRv_eq : M.Rv = S.gradeCarrier true (period - 1) :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.Rv_false.trans (S.passV (period - 1)).2.symm
    · exact M.Rv_true.trans (S.passV (period - 1)).1.symm)

/-- **`V_(R,-1)` as a charged base letter** (Section 15): the right carrier of grade one. -/
def mirrorR1 : ChargedBase S := ⟨true, 1, M.R1, rightR1_eq M⟩

/-- **`V_(R,1)` as a charged base letter** (Section 15): the right carrier of grade `N − 1`. -/
def mirrorRv : ChargedBase S := ⟨true, period - 1, M.Rv, rightRv_eq M⟩

/-- **`A_R` as a charged base letter** (Section 15): the right carrier of grade zero. -/
def rightHostAR : ChargedBase S := ⟨true, 0, M.AR, leftAR_eq M⟩

/-- The currents of the right host word `AR` are zero. -/
theorem rightHostAR_currents :
    currents (rightHostAR M).word = (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
  funext i
  show ((0 : ZMod (FramedCyclicPresentation.localPalette D period).leftOrder),
    -((0 : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)) = 0
  rw [Nat.cast_zero, neg_zero]
  rfl

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)

include xfer in
/-- **The identity of `D_R` at the fine chart is a member** (Theorem 15.11 and Lemma 15.16): the wire of
the fine family at its right label, transferred to the local palette. -/
theorem rightFine_wire :
    (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (rightHostAR M).word) (shores (rightHostAR M).word)
        (currents (rightHostAR M).word) (currents (rightHostAR M).word)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left) := by
  have h := M.family.wire true
  rw [M.family_chartR, M.family_shore] at h
  have h' := fineToLocal_zero xfer h
  rw [rightHostAR_currents M]
  exact h'

variable [Nonempty pair.leftSupport]

/-- **The fine base letter `D_R`** (Theorem 15.11): the right fine carrier on the pin of `A_R`
through the fine incidence
`J_R`. -/
def rightFine : FineBase S where
  Y := pair.leftSupport
  host := rightHostAR M
  car := M.DR
  J := fineIncidence S.charts.left
  iso := fineIncidence_isometry S.charts.left
  wire := rightFine_wire M xfer
  hom := M.fineR_hom

end SymPlGH.Evaluation.Odd.Record
