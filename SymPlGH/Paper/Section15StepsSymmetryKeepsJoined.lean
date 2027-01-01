module

public import SymPlGH.Paper.Section15StepsSymmetryKeepsShore
public import SymPlGH.Paper.Section15StepsJoinedFamily

/-!
# Lemma 15.44(iii), (15.keeps) for the numbering of the joined family

The label wires of `𝒜_L` and `𝒜_R` join the family of the coarse classes (Lemma 15.28(iii), `joinedFamily`), and
the numbering of the joined family is adjoined to the strings of fine classes: a letter is passed by the joined
family as its fine wire (`joinedLetterCarrier`), and the right action of the numberings is carried across the
letters (`joinedNumR`).

The passage of the joined frame through a string is the cable of the passages of its codes, the coarse classes and
the label wires of the grades. The part of grade zero `P_X` commutes with every block of each of them, by (15.keeps)
for the numbering wires of the classes and of the grade labels; so it commutes with the blocks of the cable, and
(15.keeps) holds for the joined frame (`joinedFrame_keeps_gradeZeroProj`). Hence the right action of the joined
numbering commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X` (`joinedNumR_gradeZeroProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The carrier of a letter for the joined family**: the fine wire of its side, passed by the coarse classes and
by the label wires of the grades; a dual letter is passed as its letter. -/
def joinedLetterCarrier (l : FineLetter) : (joinedFamily M d).Carrier (fineWire d l.1) :=
  joinedStrand M d l.1

/-- **The right action of the joined numbering on `𝒩 ⊗ L`**: the right multiplication carried across the letters
by the compressed passages of the numbering wire of the joined family through them. -/
abbrev joinedNumR {n : ℕ} {srt : Fin (n + 2) → Bool ⊕ Bool} {k : ℕ} (R : (joinedFamily M d).SlotResolution srt k)
    (L : List FineLetter) (m : Fin k) : Matrix (Fin k × stringWire d L) (Fin k × stringWire d L) ℂ :=
  frameNumR R (joinedLetterCarrier M d) L m

/-- The coarse classes pass a string as in the family of the coarse classes. -/
theorem joinedStrCar_pass_inl (s : Bool) : ∀ L : List FineLetter,
    (strCar (joinedLetterCarrier M d) L).pass (Sum.inl s) = (strCar (shoreLetterCarrier M d) L).pass s
  | [] => rfl
  | l :: L => by
    rw [strCar_cons, strCar_cons, CodeFamily.Carrier.tensor_pass, CodeFamily.Carrier.tensor_pass,
      joinedStrCar_pass_inl s L]
    obtain ⟨b, du⟩ := l
    cases b <;> rfl

/-- The label wires of the grades pass a string as in the fine code family. -/
theorem joinedStrCar_pass_inr (t : Bool) : ∀ L : List FineLetter,
    (strCar (joinedLetterCarrier M d) L).pass (Sum.inr t) = (strCar (fineLetterCarrier d) L).pass t
  | [] => rfl
  | l :: L => by
    rw [strCar_cons, strCar_cons, CodeFamily.Carrier.tensor_pass, CodeFamily.Carrier.tensor_pass,
      joinedStrCar_pass_inr t L, fineLetterCarrier_pass_eq]
    rfl

include xfer conj keep in
/-- **`P_X` commutes with the blocks of the passage of every code of the joined family through a string.** -/
theorem joinedStrCar_blocks_gradeZeroProj (L : List FineLetter) (x : Bool ⊕ Bool) (a c : (joinedFamily M d).X x) :
    gradeZeroProj d L * passageBlock ((strCar (joinedLetterCarrier M d) L).pass x) a c =
      passageBlock ((strCar (joinedLetterCarrier M d) L).pass x) a c * gradeZeroProj d L := by
  cases x with
  | inl s =>
    rw [joinedStrCar_pass_inl]
    exact shoreStrCar_blocks_gradeZeroProj M xfer conj keep d s L a c
  | inr t =>
    rw [joinedStrCar_pass_inr]
    exact strCar_blocks_gradeZeroProj d t L a c

include xfer conj keep in
/-- **(15.keeps) for the passage of the joined frame through a string**: `(P_X ⊗ 1) Φ_L = Φ_L (1 ⊗ P_X)`. -/
theorem joinedFrame_keeps_gradeZeroProj {N : ℕ} (srt : Fin N → Bool ⊕ Bool) (L : List FineLetter) :
    (gradeZeroProj d L ⊗ₖ (1 : Matrix ((joinedFamily M d).Tup srt) ((joinedFamily M d).Tup srt) ℂ)) *
        (joinedFamily M d).framePassage (strCar (joinedLetterCarrier M d) L) srt =
      (joinedFamily M d).framePassage (strCar (joinedLetterCarrier M d) L) srt *
        ((1 : Matrix ((joinedFamily M d).Tup srt) ((joinedFamily M d).Tup srt) ℂ) ⊗ₖ gradeZeroProj d L) :=
  cablePass_keeps _ _ fun i a c => joinedStrCar_blocks_gradeZeroProj M xfer conj keep d L (srt i) a c

include xfer conj keep in
/-- **(15.keeps) for the numbering wire of the joined family** (Lemma 15.44(iii)): the right action of the joined
numbering, carried across a string, commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X`. -/
theorem joinedNumR_gradeZeroProj {n : ℕ} (srt : Fin (n + 2) → Bool ⊕ Bool) {k : ℕ}
    (R : (joinedFamily M d).SlotResolution srt k) (L : List FineLetter) (m : Fin k) :
    joinedNumR M d R L m * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ gradeZeroProj d L) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ gradeZeroProj d L) * joinedNumR M d R L m :=
  frameNumR_comm_of_keeps R (joinedLetterCarrier M d) L (gradeZeroProj_herm d L)
    (joinedFrame_keeps_gradeZeroProj M xfer conj keep d srt L) m

end SymPlGH.Paper.Section15Steps
