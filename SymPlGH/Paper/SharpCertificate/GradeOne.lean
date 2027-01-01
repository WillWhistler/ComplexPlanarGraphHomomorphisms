module

public import SymPlGH.Decision.Even.Exist.SeedData

/-!
# The junctions of grade one at `h` grades

With the half-degrees read modulo `h`, the junction of grade one takes the string of degree one to the strings of
degrees one and `h`: it produces the class vector `h` further times. These are the statements for the stored strings
of both shores: a word packet of the junction word with a paid state whose contraction with the vector of the string of
degree one is a nonzero constant times the vectors of the strings of degrees one and `h`
(`RowGradeOneJunction`, `ColumnGradeOneJunction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- **The junction of grade one of the row strings at `h` grades**: a word packet on the stored string of degree one
followed by the duals of the strings of degrees one and `h`, with a paid state whose contraction with the vector of the
string of degree one is a nonzero constant times the vectors of the strings of degrees one and `h`. -/
def RowGradeOneJunction (h : ℕ) : Prop :=
  ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)),
    (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
    W = rowStringWord D DL DR C divides twoPower 1 ++
      (WordNode.dualWord (rowStringWord D DL DR C divides twoPower 1) ++
        WordNode.dualWord (rowStringWord D DL DR C divides twoPower h)) ∧
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
      Valid E.dim (rowStringWord D DL DR C divides twoPower h) y'' →
      sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
        pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower 1 x y) =
        κ * (E.rowStringVec divides twoPower 1 x w * E.rowStringVec divides twoPower h x y'')

/-- **The junction of grade one of the column strings at `h` grades**: a word packet on the dual of the padded carry of
degree one followed by the padded carries of degrees one and `h`, with a paid state whose contraction with the vector of
the column string of degree one is a nonzero constant times the vectors of the column strings of degrees one and
`h`. -/
def ColumnGradeOneJunction (h : ℕ) : Prop :=
  ∃ (W : Word) (pk : E.WordPacket W) (v : pk.Index → ℂ)
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap pk.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)),
    (∀ a ∈ W, a.1 ∈ E.oldLetters) ∧
    W = WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)) ++
      (WordNode.dualWord (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) ++
        WordNode.dualWord (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower h)))) ∧
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'',
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) w →
      Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower h))) y'' →
      sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) (fun y =>
        pk.stateEntry st (y ++ (w.reverse ++ y''.reverse)) * E.columnVec divides twoPower 1 x y) =
        κ * (E.columnVec divides twoPower 1 x w * E.columnVec divides twoPower h x y'')

end SymPlGH.Decision.Even.Exist
