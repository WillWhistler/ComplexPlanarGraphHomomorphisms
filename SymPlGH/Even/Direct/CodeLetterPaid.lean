module

public import SymPlGH.Even.Direct.CodeLetterPassage

/-!
# A code passage as a paid crossing of two cuts

See Section 13. A code passage through a letter
(`CodeLetterRead`) is a paid map from the code cut followed by the letter cut to the letter cut followed by
the code cut, for any cuts with the charts of the code and of the letter: the two gauges cancel in the
multiplier. This is the converse of `CodeLetterRead.ofPaid`.

* `CodeLetterRead.toPaid`: the paid crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Matrix

variable {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **A code passage is a paid crossing of the code cut over the letter cut** (Lemma 14.24): for cuts
`A` of the letter and `Q` of the code with the charts of the passage, the placed crossing is a paid map
`Q ⊗ A → A ⊗ Q` reading the operator of the passage. -/
def CodeLetterRead.toPaid (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (A : NativePacketCut R embed u p X) (Q : NativePacketCut R embed codeWord codeCurrent D)
    (hA : A.chart = chart) (hQ : Q.chart = J) : (Q.tensor A).PaidMap (A.tensor Q) W.operator where
  placed := W.placed
  scale := W.scale
  read := by
    rw [W.read]
    subst hA hQ
    congr 1
    unfold NativePacketCut.multiplier
    change embed (W.scale : P.field.K) =
      embed (W.scale : P.field.K) * (((A.gauge * Q.gauge) / (Q.gauge * A.gauge) : ℂˣ) : ℂ)
    rw [mul_comm A.gauge Q.gauge, div_self', Units.val_one, mul_one]

end SymPlGH.Record.Direct
