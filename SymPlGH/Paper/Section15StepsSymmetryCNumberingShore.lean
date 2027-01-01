module

public import SymPlGH.Paper.Section15StepsSymmetryCNumbering

/-!
# Lemma 15.44(iii): the numberings of the classes adjoined to the strings of fine classes

At the matrices `M` of the shores, the numberings of the classes are the regular reference of a slot resolution `R`
of the code family of the shores (`shoreFamily M`). A letter of a string of fine classes is passed by the code
family as its fine wire: the carrier `M.DL` for `F_L` and `M.DR` for `F_R`, a dual letter as its letter
(`shoreLetterCarrier`). The right action of the numberings of the classes on `𝒩 ⊗ L` is the right multiplication
carried across the letters by the compressed passages of the numbering wire through these carriers
(`shoreNumR`); it is a right action (`shoreNumR_isRAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Frames SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)

/-- **The carrier of a letter for the code family of the shores**: the fine wire of its side, `M.DL` for `F_L` and
`M.DR` for `F_R`; a dual letter is passed as its letter. -/
def shoreLetterCarrier : ∀ l : FineLetter, (shoreFamily M).Carrier (fineWire d l.1)
  | (false, _) => M.DL
  | (true, _) => M.DR

variable {M d} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : (shoreFamily M).SlotResolution sort k)

/-- **The right action of the numberings of the classes on `𝒩 ⊗ L`**: the right multiplication carried across the
letters by the compressed passages of the numbering wire through their carriers. -/
abbrev shoreNumR (L : List FineLetter) (m : Fin k) : Matrix (Fin k × stringWire d L) (Fin k × stringWire d L) ℂ :=
  frameNumR R (shoreLetterCarrier M d) L m

theorem shoreNumR_cons (l : FineLetter) (L : List FineLetter) (m : Fin k) :
    shoreNumR R (l :: L) m =
      carryAcross ((shoreFamily M).compPass (shoreLetterCarrier M d l) sort R.ι) (shoreNumR R L m) := rfl

/-- **The numberings of the classes act from the right on `𝒩 ⊗ L`.** -/
theorem shoreNumR_isRAct (L : List FineLetter) : IsRAct (frameNumAlg R) (shoreNumR (d := d) R L) :=
  frameNumR_isRAct R (shoreLetterCarrier M d) L

end SymPlGH.Paper.Section15Steps
