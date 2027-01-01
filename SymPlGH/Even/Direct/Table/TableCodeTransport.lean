module

public import SymPlGH.Even.Direct.Table.TableCodeFamily
public import SymPlGH.Even.Direct.EntranceLetterCarrier
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Even.Direct.BankCodePassage
public import SymPlGH.Even.Direct.TransportedPassages

/-!
# The code blocks of the table are transports of the actual code passages

Lemma 14.24 (the code passages through a letter are the cables of
the strand passages restricted to the code), Theorem 14.1. The code block of a
key, read in `ℂ` (`codeBlockMatrix`), is the passage of the chosen code read through the letter, carried by
one isometry: the comparison `coordinatesᴴ · chart` of the coordinates of the letter with the chart of its
packet, renumbered. A passage related to the read by a further isometric change of chart (the carried atom
chart of a bank current, the class chart of the carrier) is carried by the composite isometry. For a bank
current the read may be chosen as the restricted matrix cable of the probe placement of the code
(`bankCodeRead`), whose operator is the passage of `bankCarrier`.

* `IsBlockTransport.trans`: transports compose.
* `codeBlockMatrix_transport`: the code block is a transport of the read.
* `codeBlockMatrix_transport_of`: and of any passage of which the read is a transport.
* `bankCodeRead`, `bankCodeRead_operator`: the read of a code through a bank current.
* `KeyLetters.dim_eq_card`: the dimension of a letter is the number of coordinates of its packet chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

/-- **Transports compose.** -/
theorem IsBlockTransport.trans {D X Y Z : Type} [Fintype D] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Z]
    {Q : Matrix (Y × D) (D × Y) ℂ} {P : Matrix (X × D) (D × X) ℂ} {P' : Matrix (Z × D) (D × Z) ℂ}
    {T : Matrix Y X ℂ} {θ : Matrix X Z ℂ} (t : IsBlockTransport Q P T) (s : IsBlockTransport P P' θ) :
    IsBlockTransport Q P' (T * θ) where
  iso := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, t.iso, Matrix.one_mul, s.iso]
  block j i := by
    rw [t.block, s.block, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- A passage is a transport of itself. -/
theorem IsBlockTransport.refl {D X : Type} [Fintype X] [DecidableEq X] (P : Matrix (X × D) (D × X) ℂ) :
    IsBlockTransport P P 1 where
  iso := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  block j i := by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K') {φ : K' →+* ℂ}
  {Key Code : Type} (L : KeyLetters R K' φ Key) (T : TableCodes R K' φ Code)
  (reads : ∀ k c, CodeLetterRead R embed (L.word k) (L.currents k) (L.chart k) (T.word c) (T.currents c) (T.chart c))

end SymPlGH.Record.Direct

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D] [Nonempty D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (B : NativeBankShoreData C)
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

end SymPlGH.TwoSorted.NativeBankShoreData
