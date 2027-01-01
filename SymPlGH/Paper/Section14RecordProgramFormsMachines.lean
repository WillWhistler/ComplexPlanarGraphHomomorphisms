module

public import SymPlGH.Paper.Section14RecordProgramEntrance
public import SymPlGH.Paper.Section14RecordEntranceForms

/-!
# The machines of the entrance with forms (Lemma 14.21, proof of Lemma 14.23)

The record of `D₀` with the base-vector forms of its contents reads, beyond the codes of the entrance
(`EntranceMachines`), the bank wires and labels of the boxes (`EntranceBoxData`), the operations of the kit on forms
(`KitFormOps`: the wires carried by a rotation and its scalar, the gathered wires of a juxtaposition, its label and
its scalar) and the letter of a bank wire in the kit. `EntranceFormMachines` lists machines for all of them; a
gathered wire is at most a fixed number, or at most one of the four wires plus that number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open

/-- The encoding of an optional number. -/
abbrev optNB : BitEncoding (Option ℕ) := optionBitEncoding NB

/-- The encoding of a word: its letters with their orientations. -/
abbrev wordBits : BitEncoding Word := listBitEncoding (prodBitEncoding NB BB)

/-- The encoding of four optional numbers. -/
abbrev quadBits : BitEncoding (Option ℕ × Option ℕ × Option ℕ × Option ℕ) :=
  prodBitEncoding optNB (prodBitEncoding optNB (prodBitEncoding optNB optNB))

/-- The encoding of a shore and two numbers. -/
abbrev bnnBits : BitEncoding (Bool × ℕ × ℕ) := prodBitEncoding BB (prodBitEncoding NB NB)

/-- **Machines for the entrance with forms**: the machines of the codes of the entrance; the bank wires and labels
of the boxes `w_f` and `split_j`; the wire carried by a rotation across a word and the index of its scalar; the
gathered wires of a juxtaposition, its label and the index of its scalar; the letter of a bank wire; and a slack
`c`: a gathered wire is at most `c`, or at most `c` more than one of the four wires. -/
structure EntranceFormMachines (C : EntranceCodes) (w : Bool → List ℕ → ℕ → ℕ) (K : RecordKit) {Kt : OpenKit}
    {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (B : EntranceBoxData) extends EntranceMachines C w where
  wR : Program ℕ (Option ℕ) NB optNB
  wL : Program ℕ (Option ℕ) NB optNB
  wTag : Program ℕ ℕ NB NB
  sR : Program (Bool × ℕ × ℕ) (Option ℕ) bnnBits optNB
  sL : Program (Bool × ℕ × ℕ) (Option ℕ) bnnBits optNB
  sTag : Program (Bool × ℕ × ℕ) ℕ bnnBits NB
  rotWire : Program (Bool × Word × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding wordBits NB)) NB
  rotConst : Program (Option ℕ × Option ℕ × Word) ℕ (prodBitEncoding optNB (prodBitEncoding optNB wordBits)) NB
  gatherR : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB
  gatherL : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (Option ℕ) quadBits optNB
  gatherTag : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB
  gatherConst : Program (Option ℕ × Option ℕ × Option ℕ × Option ℕ) ℕ quadBits NB
  wire : Program ℕ (ℕ × Bool) NB (prodBitEncoding NB BB)
  wR_run : ∀ k, wR.run k = B.wR k
  wL_run : ∀ k, wL.run k = B.wL k
  wTag_run : ∀ k, wTag.run k = B.wTag k
  sR_run : ∀ s m j, sR.run (s, m, j) = B.sR s m j
  sL_run : ∀ s m j, sL.run (s, m, j) = B.sL s m j
  sTag_run : ∀ s m j, sTag.run (s, m, j) = B.sTag s m j
  rotWire_run : ∀ s Q b, rotWire.run (s, Q, b) = ops.rotWire s Q b
  rotConst_run : ∀ R L Q, rotConst.run (R, L, Q) = ops.rotConst R L Q
  gatherR_run : ∀ R₁ L₁ R₂ L₂, gatherR.run (R₁, L₁, R₂, L₂) = ops.gatherR R₁ L₁ R₂ L₂
  gatherL_run : ∀ R₁ L₁ R₂ L₂, gatherL.run (R₁, L₁, R₂, L₂) = ops.gatherL R₁ L₁ R₂ L₂
  gatherTag_run : ∀ R₁ L₁ R₂ L₂, gatherTag.run (R₁, L₁, R₂, L₂) = ops.gatherTag R₁ L₁ R₂ L₂
  gatherConst_run : ∀ R₁ L₁ R₂ L₂, gatherConst.run (R₁, L₁, R₂, L₂) = ops.gatherConst R₁ L₁ R₂ L₂
  wire_run : ∀ b, wire.run b = K.wire b
  gatherSlack : ℕ
  gatherR_le : ∀ R₁ L₁ R₂ L₂ x, gatherR.run (R₁, L₁, R₂, L₂) = some x → x ≤ gatherSlack ∨
    ∃ y, (R₁ = some y ∨ L₁ = some y ∨ R₂ = some y ∨ L₂ = some y) ∧ x ≤ y + gatherSlack
  gatherL_le : ∀ R₁ L₁ R₂ L₂ x, gatherL.run (R₁, L₁, R₂, L₂) = some x → x ≤ gatherSlack ∨
    ∃ y, (R₁ = some y ∨ L₁ = some y ∨ R₂ = some y ∨ L₂ = some y) ∧ x ≤ y + gatherSlack

end SymPlGH.Paper.Section14Record
