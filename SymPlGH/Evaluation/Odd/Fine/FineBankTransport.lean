module

public import SymPlGH.Evaluation.Odd.Fine.FineBankClass
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Fine.MergeUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened bank of the fine strand from a bank on the strands and the code lines (Section 15)

Lemma 15.16 (the merges identify the opened code with copies of the
reference), Lemma 15.16.

The letters of the opened fine strand at a component are the strands and the copies of the codes
(`FineCodeData.codeCar`). Replacing each copies letter by the line of its code
(`FineCodeData.lineCar`), the words become words in carriers realized on the palette. The merges of a
code are unitary bimodule matrices from the opening of its line to its copies (`codeMergeMat`), so an
opened bank on the words in the strands and the lines transports to an opened bank on the words in the
strands and the copies (`FineCodeData.bankOfLineBank`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The coordinates of the letters with the lines of the codes: the labels of a strand, the points of a
code. -/
def lineTy : Bool ⊕ Bool → Type
  | .inl b => FineProbeLabel S T b
  | .inr b => Fin (d.s b)

/-- For every `l`, `d.lineTy l` is finite. -/
instance lineTy_fintype : ∀ l, Fintype (d.lineTy l)
  | .inl b => inferInstanceAs (Fintype (FineProbeLabel S T b))
  | .inr b => inferInstanceAs (Fintype (Fin (d.s b)))

/-- For every `l`, equality on `d.lineTy l` is decidable. -/
instance lineTy_decEq : ∀ l, DecidableEq (d.lineTy l)
  | .inl b => inferInstanceAs (DecidableEq (FineProbeLabel S T b))
  | .inr b => inferInstanceAs (DecidableEq (Fin (d.s b)))

/-- **The strands and the lines of the codes** as carriers of the fine code family. -/
def lineCar : ∀ l : Bool ⊕ Bool, d.codeFamily.Carrier (d.lineTy l)
  | .inl b => d.strandCarrier b
  | .inr b => d.codeFamily.lineCarrier b

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ}
  {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

include hV hp pass full in
/-- **The component passes every word in the strands and the lines.** -/
theorem line_word_pass : ∀ w : Word (Bool ⊕ Bool), PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
    (d.codeFamily.compPass (wordCar d.lineCar w) sort R.ι) (V * Vᴴ)
  | .empty => d.passes_unitC R hV
  | .letter (.inl b) => pass b
  | .letter (.inr b) => line_passes R full b hV hp
  | .tensor u v => passesCarrier_tensor R hV hp _ _ (line_word_pass u) (line_word_pass v)

/-- The letter unitaries: the identity on a strand, the adjoint of the merges on the copies of a
code. -/
def letterU : ∀ l : Bool ⊕ Bool, Matrix (Fin k × d.lineTy l) (Fin k × d.codeTy sort l) ℂ
  | .inl b => (1 : Matrix (Fin k × FineProbeLabel S T b) (Fin k × FineProbeLabel S T b) ℂ)
  | .inr b => (codeMergeMat R b)ᴴ

/-- The identity is unitary. -/
theorem one_unitary_aux (A : Type) [Fintype A] [DecidableEq A] :
    (1 : Matrix A A ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix A A ℂ) * 1ᴴ = 1 := by simp

include full in
/-- The letter unitaries of the fine bank are unitary. -/
theorem letterU_unitary : ∀ l, (d.letterU R l)ᴴ * d.letterU R l = 1 ∧ d.letterU R l * (d.letterU R l)ᴴ = 1
  | .inl b => one_unitary_aux (Fin k × FineProbeLabel S T b)
  | .inr b => by
    obtain ⟨h₁, h₂⟩ := codeMergeMat_unitary R full b
    change (codeMergeMat R b)ᴴᴴ * (codeMergeMat R b)ᴴ = 1 ∧ (codeMergeMat R b)ᴴ * (codeMergeMat R b)ᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ⟨h₂, h₁⟩

/-- The letter unitaries of the fine bank are bimodule matrices. -/
theorem letterU_bim : ∀ l, OpenedCarrierData.IsBimMat
    (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter l))
    (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter l)) (d.letterU R l)
  | .inl b => by
    exact OpenedCarrierData.isBimMat_one
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl b)))
  | .inr b => by
    have h : OpenedCarrierData.IsBimMat
        (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr b)))
        (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr b)))
        (codeMergeMat R b) :=
      ⟨fun A hA => codeMergeMat_left R b hA, fun T _ => codeMergeMat_right R b T⟩
    exact h.adjoint

/-- **The opened bank on the strands and the copies from a bank on the strands and the lines**
(Lemma 15.16). -/
def bankOfLineBank (B' : OpenedBank R hV hp d.lineCar (d.line_word_pass R hV hp pass full)) :
    OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) :=
  OpenedBank.transport B' (d.letterU_bim R hV hp pass full) (d.letterU_unitary R full)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
