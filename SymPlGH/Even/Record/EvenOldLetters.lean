module

public import SymPlGH.Even.Record.EvenResolution

/-!
# The even record datum on the old letters

See Lemmas 13.19, 13.23, 14.23 and 14.34 (the opened points). The record of the even datum uses the
old letters themselves (W, its dual and
the bank currents after Section 14): a position is a variable read by the opened reader on
`F(Y) = R ⊗ Y`, not a cut of the letter. The letter family with one piece per old letter
(`EvenLetterFamily.ofOld`: the isometry of each piece is the identity) has no cut hypothesis, and the
passage through a letter is the compressed cable of the code passages (`ofOld_passage`).

`evenLaws_of_slots_old`: the laws of the even datum on the old letters with the opened slot readers,
on a slot resolution; the remaining hypotheses are centrality, self-adjointness and transport of the
slot images, and the laws of the cups, caps, root and reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The family of the old letters** (for Lemma 13.23): one piece per old letter, the whole letter. -/
def EvenLetterFamily.ofOld (letters : ℕ) (oldDim : Fin letters → ℕ)
    (carrier : ∀ x, F.Carrier (Fin (oldDim x))) (dual : Fin letters → Fin letters) : EvenLetterFamily F where
  letters := letters
  oldDim := oldDim
  carrier := carrier
  dim := oldDim
  embed _ := 1
  iso _ := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  cut_commute _ _ _ _ := by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  dual := dual

/-- Compression by the identity is the identity. -/
theorem letterCompress_one {Rg : Type} [Fintype Rg] [DecidableEq Rg] {d : ℕ}
    (c : Matrix (Fin d × Rg) (Rg × Fin d) ℂ) : letterCompress c 1 = c := by
  simp only [letterCompress, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul,
    Matrix.mul_one]

/-- **The passage through an old letter is the compressed cable of the code passages.** -/
theorem ofOld_passage (letters : ℕ) (oldDim : Fin letters → ℕ)
    (carrier : ∀ x, F.Carrier (Fin (oldDim x))) (dual : Fin letters → Fin letters)
    {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) (x : Fin letters) :
    (EvenLetterFamily.ofOld letters oldDim carrier dual).passage sort ι x = F.compPass (carrier x) sort ι :=
  letterCompress_one _

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

end SymPlGH.Even.Record
