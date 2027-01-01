module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompress
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# The new codes realized in opened words pass the old letters and the charged letters by compressions

Section 15 (the crossings with the old codes are the old passage and its inverse; the half-passages through
`V` and `Vᵛ` are realized at the letters by members keeping the range), Lemma 13.19.

For the new codes realized in opened words (`openedNewCodes`), a new code passes an old letter by the compression of
the inverse passage of the old code through its opened word (`openedNew_oldLetter_pass`), and a charged letter of
charge `±1` by the compression of the half-passage of its opened word at the letter (`openedNew_chargedLetter_pass`).
Both passages of the opened word keep the range of the code (`openedNew_oldCable_keepsRange`, from the old naturality
of the range; `passRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **A new code passes an old letter by the compression of the inverse passage of the old code through its opened
word.** -/
theorem openedNew_oldLetter_pass (t : τ) (o : Bool) :
    ((openedNewCodes Dt L).family.codeLetterCarrier (Sum.inl o)).pass (Sum.inr t) =
      compressBase (Dt t).emb (oldCable S o (Dt t).word)ᴴ := by
  show (oldMix S (Dt t).code (Dt t).word (Dt t).emb o)ᴴ = _
  unfold oldMix compressBase
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **The inverse passage of an old code through the opened word keeps the range of the code.** -/
theorem openedNew_oldCable_keepsRange (t : τ) (o : Bool) :
    MatrixPassNatural (oldCable S o (Dt t).word)ᴴ (oldCable S o (Dt t).word)ᴴ ((Dt t).emb * (Dt t).embᴴ) := by
  have h := (matrixCarrierNaturality_iff_block _ _ ((Dt t).emb * (Dt t).embᴴ)).mpr ((Dt t).oldE o)
  have hP : ((Dt t).emb * (Dt t).embᴴ)ᴴ = (Dt t).emb * (Dt t).embᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP] at e
  unfold MatrixPassNatural
  exact e.symm

/-- **A new code passes a charged letter of charge `±1` by the compression of the half-passage of its opened word at
the letter.** -/
theorem openedNew_chargedLetter_pass (t : τ) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' (Charged.chargeOf period a)).pass
        (Sum.inr t) = compressBase (Dt t).emb ((Dt t).passA a ha) := by
  exact (FrobNewCodes.chargedSel_pass_inr (openedNewCodes Dt L) a ha t).trans
    ((openedNewCodes_passSel Dt L a ha t).trans ((Dt t).passEq a ha).symm)

/-- The half-passage of the opened word at a charged letter keeps the range of the code. -/
theorem openedNew_passA_keepsRange (t : τ) (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    MatrixPassNatural ((Dt t).passA a ha) ((Dt t).passA a ha) ((Dt t).emb * (Dt t).embᴴ) :=
  (Dt t).passRange a ha

section OldWord

variable (N : FrobNewCodes S) {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The passages of a larger base through the letters of the family: given ones at the old letters, the literal
exchange at the new letters. -/
def oldLetterPassOf (Q : ∀ o : Bool, Matrix ((N.family.code (Sum.inl o)).H × Ω) (Ω × (N.family.code (Sum.inl o)).H) ℂ) :
    ∀ y : Bool ⊕ N.τ, Matrix ((N.family.code y).H × Ω) (Ω × (N.family.code y).H) ℂ
  | Sum.inl o => Q o
  | Sum.inr _ => coordinateCodeExchange

/-- **A new code passes the old word by a compression** when it passes the old letters by compressions keeping the
range: the successive passage of the larger base through the old letters. -/
theorem newCode_oldWord_pass (t : N.τ) (e : Matrix Ω (N.family.code (Sum.inr t)).H ℂ) (hiso : eᴴ * e = 1)
    (Q : ∀ o : Bool, Matrix ((N.family.code (Sum.inl o)).H × Ω) (Ω × (N.family.code (Sum.inl o)).H) ℂ)
    (hQ : ∀ o, (N.family.codeLetterCarrier (Sum.inl o)).pass (Sum.inr t) = compressBase e (Q o))
    (rQ : ∀ o, MatrixPassNatural (Q o) (Q o) (e * eᴴ)) {n : ℕ} (sort : Fin n → Bool) :
    (N.family.codeWordCarrier (CopyFrame.oldWord N.τ sort)).pass (Sum.inr t) =
        compressBase e (FrobCodeFamily.wordPassOf (oldLetterPassOf N Q) (CopyFrame.oldWord N.τ sort)) ∧
      MatrixPassNatural (FrobCodeFamily.wordPassOf (oldLetterPassOf N Q) (CopyFrame.oldWord N.τ sort))
        (FrobCodeFamily.wordPassOf (oldLetterPassOf N Q) (CopyFrame.oldWord N.τ sort)) (e * eᴴ) :=
  FrobCodeFamily.codeWordCarrier_pass_compress (Sum.inr t) e hiso _ _ fun y hy => by
    obtain ⟨o, rfl⟩ := FrameChain.mem_oldWord sort hy
    exact ⟨hQ o, rQ o⟩

end OldWord

end SymPlGH.Evaluation.Odd.Record
