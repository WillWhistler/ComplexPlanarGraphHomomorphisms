module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreBase
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMatricesTransfer

/-!
# The base letters of the two shores (Section 15 and Theorem 15.11)

Section 15 (the carriers `V = V_(L,1)`, `Vᵛ`, `A_L`, `A_R` and the fine carrier `D_L` of the left
shore; the mirror shore with `D_R`), Theorem 15.11 (the charged carriers; `D_L` in `A_L`
through `J_L`), Lemma 15.16 (the fine palette; the fine family).

At the matrices `M` of the left shore at the charts of the charged inputs `S`, the carriers of the left shore are base
letters: `V = W 1`, `Vᵛ = W (N − 1)`, `A_L = W 0` and `A_R = V 0` are charged base letters, and `D_L` is the fine base
letter on the pin of `A_L` through the fine incidence `J_L`, whose identity at the fine chart is the wire of the fine
family transferred to the local palette (`leftFine`). With two further charged base letters `R1`, `Rv` and a fine base
letter `D_R` of the mirror shore, they form the base letters of the two shores (`shoreCharged`, `shoreFine`). At a
joint old opening and a component passing all of them, the actual class of the opened words in these letters is
`jointAct`; the openings of the letters of the left shore are the opened carriers of `M` (`jointRead_V`, …).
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

/-- **The charged base letters of the two shores**: the wire carrier `V = V_(L,1)`, its dual `Vᵛ`, `A_L`, `A_R`, and
the two charged carriers `R1`, `Rv` of the mirror shore. -/
inductive ShoreCharged
  | V
  | Vd
  | AL
  | AR
  | R1
  | Rv
  deriving DecidableEq

/-- The left letter `L1` is the grade-one carrier of the false shore. -/
theorem leftL1_eq : M.L1 = S.gradeCarrier false 1 :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.L1_false.trans (S.passW 1).2.symm
    · exact M.L1_true.trans (S.passW 1).1.symm)

/-- The left letter `Lv` is the grade `period - 1` carrier of the false shore. -/
theorem leftLv_eq : M.Lv = S.gradeCarrier false (period - 1) :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.Lv_false.trans (S.passW (period - 1)).2.symm
    · exact M.Lv_true.trans (S.passW (period - 1)).1.symm)

/-- The left letter `AL` is the grade-zero carrier of the false shore. -/
theorem leftAL_eq : M.AL = S.gradeCarrier false 0 :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.AL_false.trans (S.passW 0).2.symm
    · exact M.AL_true.trans (S.passW 0).1.symm)

/-- The right letter `AR` is the grade-zero carrier of the true shore. -/
theorem leftAR_eq : M.AR = S.gradeCarrier true 0 :=
  Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.AR_false.trans (S.passV 0).2.symm
    · exact M.AR_true.trans (S.passV 0).1.symm)

/-- **`A_L` as a charged base letter** (Section 15): the left carrier of grade zero. -/
def leftHostAL : ChargedBase S := ⟨false, 0, M.AL, leftAL_eq M⟩

/-- The currents of the left host word `AL` are zero. -/
theorem leftHostAL_currents :
    currents (leftHostAL M).word = (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
  funext i
  show (((0 : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).leftOrder),
    (0 : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)) = 0
  rw [Nat.cast_zero]
  rfl

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)

include xfer in
/-- **The identity of `D_L` at the fine chart is a member** (Theorem 15.11 and Lemma 15.16): the wire of
the fine family at its left label, transferred to the local palette. -/
theorem leftFine_wire :
    (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (leftHostAL M).word) (shores (leftHostAL M).word)
        (currents (leftHostAL M).word) (currents (leftHostAL M).word)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right) := by
  have h := M.family.wire false
  rw [M.family_chart, M.family_shore] at h
  have h' := fineToLocal_zero xfer h
  rw [leftHostAL_currents M]
  exact h'

/-- **The fine base letter `D_L`** (Theorem 15.11): the fine carrier on the pin of `A_L` through the fine incidence
`J_L`. -/
def leftFine : FineBase S where
  Y := pair.rightSupport
  host := leftHostAL M
  car := M.DL
  J := fineIncidence S.charts.right
  iso := haveI := M.nonemptyS; fineIncidence_isometry S.charts.right
  wire := leftFine_wire M xfer
  hom := M.fine_hom

variable (cR1 cRv : ChargedBase S) (fR : FineBase S)

/-- **The charged base letters of the two shores** (Section 15 and Theorem 15.11): `V = W 1`,
`Vᵛ = W (N − 1)`, `A_L = W 0`,
`A_R = V 0` with the carriers of the matrices of the left shore, and the letters `R1`, `Rv` of the mirror shore. -/
def shoreCharged : ShoreCharged → ChargedBase S
  | .V => ⟨false, 1, M.L1, leftL1_eq M⟩
  | .Vd => ⟨false, period - 1, M.Lv, leftLv_eq M⟩
  | .AL => leftHostAL M
  | .AR => ⟨true, 0, M.AR, leftAR_eq M⟩
  | .R1 => cR1
  | .Rv => cRv

/-- **The fine base letters of the two shores** (Theorem 15.11): `D_L` and the letter `D_R` of the mirror shore. -/
def shoreFine : Bool → FineBase S
  | false => leftFine M xfer
  | true => fR

section Opening

variable (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : Fine.CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : Fine.CPass O.res V M.DL) (pAR : Fine.CPass O.res V M.AR) (pL1 : Fine.CPass O.res V M.L1)
  (pLv : Fine.CPass O.res V M.Lv) (pAL : Fine.CPass O.res V M.AL) (pR1 : Fine.CPass O.res V cR1.car)
  (pRv : Fine.CPass O.res V cRv.car) (pDR : Fine.CPass O.res V fR.car)

include pDL pAR pL1 pLv pAL pR1 pRv pDR in
/-- The component passes the base letters of the two shores. -/
theorem jointPass : ∀ x, Fine.CPass O.res V (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR) x)
  | .inl .V => pL1
  | .inl .Vd => pLv
  | .inl .AL => pAL
  | .inl .AR => pAR
  | .inl .R1 => pR1
  | .inl .Rv => pRv
  | .inr false => pDL
  | .inr true => pDR

/-- **The actual class of the opened words in the base letters of the two shores** (Section 15): at the joint old
opening `O` and a component passing every base letter, the opened maps between words in the letters that are
compressions of members of the bank of the outer codes with the letters. -/
abbrev jointAct (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : C.HasFiniteRawType) :=
  baseAct (shoreCharged M cR1 cRv) (shoreFine M xfer fR) xfer C positive conj keep roots O.res hV hp
    (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite

/-- The reading of the base letters of the two shores at the component. -/
abbrev jointRead :=
  Fine.letterRead O.res hV hp (baseCar (shoreCharged M cR1 cRv) (shoreFine M xfer fR))
    (Fine.passesCarrier_word O.res hV hp _ (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR))

end Opening

end SymPlGH.Evaluation.Odd.Record
