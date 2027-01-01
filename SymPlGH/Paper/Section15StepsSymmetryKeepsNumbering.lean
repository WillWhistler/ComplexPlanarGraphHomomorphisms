module

public import SymPlGH.Paper.Section15StepsSymmetryKeepsGrade
public import SymPlGH.Paper.Section15StepsSymmetryCNumbering

/-!
# Lemma 15.44(iii): the projection of a string commutes with the right action of the numberings

The right action of the numberings of a slot resolution on `𝒩 ⊗ L` is the right multiplication carried across the
letters (`frameNumR`). It is the conjugate of `1 ⊗ R_n` by the passage of the numbering wire through the string
(`frameNumR_eq_conj`), so it commutes with `1 ⊗ P` for every self-adjoint `P` that the passage of the frame through
the string keeps (`frameNumR_comm_of_keeps`). For the numberings of the grade labels at a component of the fine
opening, (15.keeps) holds for the part of grade zero, and the right action commutes with `1 ⊗ P_X` on all of
`𝒩 ⊗ X` (`cutNumR_gradeZeroProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) (car : ∀ l : FineLetter, F.Carrier (fineWire d l.1))

theorem frameNumR_eq_numCarry (m : Fin k) : ∀ L : List FineLetter,
    frameNumR R car L m = numCarry car R (Rb (frameNumM R) m) L
  | [] => rfl
  | l :: L => by
    show carryAcross (F.compPass (car l) sort R.ι) (frameNumR R car L m) = _
    rw [frameNumR_eq_numCarry m L]
    rfl

/-- **The right action is the conjugate by the passage of the numbering wire through the string.** -/
theorem frameNumR_eq_conj (L : List FineLetter) (m : Fin k) :
    frameNumR R car L m = (F.compPass (strCar car L) sort R.ι)ᴴ *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Rb (frameNumM R) m) * F.compPass (strCar car L) sort R.ι := by
  rw [frameNumR_eq_numCarry, numCarry_eq_conj]

/-- **The right action commutes with a projection kept by the frame**: if the passage of the frame through the
string keeps the self-adjoint `P`, then `1 ⊗ P` commutes with the right action of every numbering. -/
theorem frameNumR_comm_of_keeps (L : List FineLetter) {P : Matrix (stringWire d L) (stringWire d L) ℂ} (hP : Pᴴ = P)
    (h : (P ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage (strCar car L) sort =
      F.framePassage (strCar car L) sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ P)) (m : Fin k) :
    frameNumR R car L m * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) * frameNumR R car L m := by
  rw [frameNumR_eq_numCarry]
  exact numCarry_comm car R _ L hP h

end Frame

variable (c : FineCut d)

/-- **(15.keeps) for the numbering wire of the grade labels** (Lemma 15.44(iii)): the right action of the numberings
of the grade labels, carried across a string, commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X`. -/
theorem cutNumR_gradeZeroProj (L : List FineLetter) (n : Fin c.k) :
    cutNumR c L n * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ gradeZeroProj d L) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ gradeZeroProj d L) * cutNumR c L n :=
  frameNumR_comm_of_keeps c.R (fineLetterCarrier d) L (gradeZeroProj_herm d L) (frame_keeps_gradeZeroProj d c.sort L) n

end SymPlGH.Paper.Section15Steps
