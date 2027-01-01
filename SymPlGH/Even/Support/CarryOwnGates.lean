module

public import SymPlGH.Even.Support.CarryGates
public import SymPlGH.Even.Support.GateOwn
public import SymPlGH.Even.Support.BankCode

/-!
# The gate squares of the carries for the own codes

See Section 14.

The identity current of a bank is the code `Q_s` on its atom chart; its two charts are isometries with a common range
(`ownCode_charts`), and its own passage is the inverse of the own rectangle `originalOwnCodePassage`. The passage of
`Q_s` through a carry is the restriction of the cable of the passage of `A_s` (`KeyCodeRestricted`), so
`carrier_ownCodeCube` gives the square of the carry for `Q_s` and `A_s`, with the own rectangle at both ends.

* `ownCode_charts`: the chart laws of the identity current.
* `carryGate_right_right`, `carryGate_left_left`: the squares of a carry for `Q_R` and `A_R`, `Q_L` and `A_L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
  FieldReaderCycle SymPlGH.Envelope Matrix
open scoped Matrix Kronecker

section Charts

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}

/-- **The charts of the identity current** (Section 14): on the atom chart of the code of a bank, the right chart is an
isometry, it carries the own passage to the left chart, and the own passage is unitary. -/
theorem ownCode_charts (B : NativeBankShoreData C₀) :
    let J := C₀.codeAtomProbeChart B.root
    let s : ℂ := Real.sqrt (Fintype.card I : ℝ)
    (checkerboardCurrentRightChart s J)ᴴ * checkerboardCurrentRightChart s J = 1 ∧
      checkerboardCurrentRightChart s J * checkerboardCurrentOppositePassage s J = checkerboardCurrentLeftChart s J ∧
      (checkerboardCurrentOppositePassage s J)ᴴ * checkerboardCurrentOppositePassage s J = 1 ∧
      checkerboardCurrentOppositePassage s J * (checkerboardCurrentOppositePassage s J)ᴴ = 1 := by
  intro J s
  have : Nonempty (Fin C₀.split.blockCount) := ⟨B.root⟩
  obtain ⟨M, hM⟩ := B.exists_identityBankPlacement
  have marked : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := C₀.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root marked M
  have laws := C₀.carriedAtomProbeChart_ownPassage_of_components B.root B.finiteSite M.representative M.iso p
    atoms B.classes B.size B.sizeLive B.sizes B.average M.componentPermutation M.components
  dsimp only at laws
  rw [ShoreCode.identity_chart M.representative hM] at laws
  have unit := checkerboardCurrentOppositePassage_unitary s J laws.2.1 laws.1 laws.2.2.1
  exact ⟨laws.1, checkerboardCurrentOppositePassage_chart s J laws.1 laws.2.2.1, unit.1, unit.2⟩

end Charts

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The carry passes `Q_R` through the gate of `A_R`** (Section 14, the case `W`, `P = Q_s`, `A = A_s` at
`s = R`): the own rectangle of `Q_R` at both ends. -/
theorem carryGate_right_right (E : EvenTableLetters D DL DR C) (tag : RightCarryLabel period phasePeriod) :
    successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
          (E.codeReads (.inl (.inl tag)) .right).operator) *
        (DR.originalOwnCodePassage ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ DR.originalOwnCodePassage) *
        successiveCablePassage
          (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
            (E.codeReads (.inl (.inl tag)) .right).operator)
          (C.packetAt DL.control tag).val.right.operator := by
  have hR : MatrixPassNatural
      (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
        (E.codeReads (.inl (.inl tag)) .right).operator)
      (successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (C.packetAt DL.control tag).val.right.operator) (T.codeAtomProbeChart DR.root) :=
    E.codeRestricted (.inl (.inl tag)) .right
  obtain ⟨rightIso, chart, ownIso, ownCoiso⟩ := ownCode_charts DR
  exact carrier_ownCodeCube _ (C.packetAt DL.control tag).val.right.blocks _ _ hR _ rightIso chart ownIso ownCoiso

/-- **The carry passes `Q_L` through the gate of `A_L`** (Section 14, the case `W`, `P = Q_s`, `A = A_s` at
`s = L`): the own rectangle of `Q_L` at both ends. -/
theorem carryGate_left_left (E : EvenTableLetters D DL DR C) (tag : RightCarryLabel period phasePeriod) :
    successiveCablePassage (C.packetAt DL.control tag).val.left.operator
        (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
          (E.codeReads (.inl (.inl tag)) .left).operator) *
        (DL.originalOwnCodePassage ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ DL.originalOwnCodePassage) *
        successiveCablePassage
          (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
            (E.codeReads (.inl (.inl tag)) .left).operator)
          (C.packetAt DL.control tag).val.left.operator := by
  have hL : MatrixPassNatural
      (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
        (E.codeReads (.inl (.inl tag)) .left).operator)
      (successiveCablePassage (C.packetAt DL.control tag).val.left.operator
        (C.packetAt DL.control tag).val.left.operator) (L.codeAtomProbeChart DL.root) :=
    E.codeRestricted (.inl (.inl tag)) .left
  obtain ⟨rightIso, chart, ownIso, ownCoiso⟩ := ownCode_charts DL
  exact carrier_ownCodeCube _ (C.packetAt DL.control tag).val.left.blocks _ _ hL _ rightIso chart ownIso ownCoiso

end SymPlGH.Even.Support
