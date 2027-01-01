module

public import SymPlGH.Even.Direct.RowLetterReading

/-!
# The carry part of a row decoder

See Lemmas 14.13 and 14.20.
The decoder `k' : Z_in → A_L` of a row vertex reads its carry as `g` letters `W` of power one on the consecutive paths
`s → s - 2 → … → s - 2g` from the source `s`, followed by the letter of its field current, without pads (the decoders
keep `E = I`, Lemma 14.20). It is the product reading `μ_L(Λ ⊗ … ⊗ Λ ⊗ κ)`: each letter is read at the colour `x` of
`A_L` by the row `x` of `Λ := H^(∘2) J`, the current by the reading `κ` of the field.

* `EvenTableLetters.rowDecoderWord`, `rowDecoderChain`, `rowDecoderRows`: the input word, its packet and the reading.
* `EvenTableLetters.rowDecoderRows_own`, `rowDecoderRows_slide`: the squares of the whole reading from those of `κ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

variable (D DL DR) in
/-- **The input word of a row decoder** (Section 14): `g` letters `W` of power one from the source `s`, then the
letter `x` of the field current at the reached source. -/
def rowDecoderWord (x : NativeSourceUnit period phasePeriod → Letter) :
    ℕ → NativeSourceUnit period phasePeriod → Word
  | 0, s => [x s]
  | g + 1, s => (tableLetterIndex D DL DR (carryKey D DL DR (carryFrom divides twoPower s 1)), false) ::
      rowDecoderWord x g (carryFrom divides twoPower s 1).finish

/-- **The packet of the input word of a row decoder** (Section 14), from the chains `last u` of the field current
at every source `u`. -/
def rowDecoderChain (x : NativeSourceUnit period phasePeriod → Letter) (last : ∀ u, E.WordChain [x u] u) :
    (g : ℕ) → (s : NativeSourceUnit period phasePeriod) → E.WordChain (rowDecoderWord D DL DR divides twoPower x g s) s
  | 0, s => last s
  | g + 1, s => E.consChain (carryKey D DL DR (carryFrom divides twoPower s 1)) false
      (rowDecoderChain x last g (carryFrom divides twoPower s 1).finish)

/-- **The reading of the input word of a row decoder** (Section 14): the product of the readings `Λ` of the letters
and the reading `κ u` of the field current. -/
def rowDecoderRows (x : NativeSourceUnit period phasePeriod → Letter) (last : ∀ u, E.WordChain [x u] u)
    (κ : ∀ u, Matrix (Fin q) (last u).Index ℂ) :
    (g : ℕ) → (s : NativeSourceUnit period phasePeriod) →
      Matrix (Fin q) (E.rowDecoderChain divides twoPower x last g s).Index ℂ
  | 0, s => κ s
  | g + 1, s => productReading (rowReading C) (rowDecoderRows x last κ g (carryFrom divides twoPower s 1).finish)

/-- The source reached after `g` letters `W` of power one from the source `s`. -/
def rowFinalUnit : ℕ → NativeSourceUnit period phasePeriod → NativeSourceUnit period phasePeriod
  | 0, s => s
  | g + 1, s => rowFinalUnit g (carryFrom divides twoPower s 1).finish

/-- **The own square of the reading of a row decoder input** (Section 14): from the own square of the reading `κ u` of
the field current at the reached source, the product reading has the own square of the passage of `A_L`. -/
theorem rowDecoderRows_own (x : NativeSourceUnit period phasePeriod → Letter) (last : ∀ u, E.WordChain [x u] u)
    (κ : ∀ u, Matrix (Fin q) (last u).Index ℂ) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
      (∀ j i : Fin q, κ (rowFinalUnit divides twoPower g s) j ᵥ*
          passageBlock (packetPassage (last (rowFinalUnit divides twoPower g s)).packet false).operator j i =
        if i = j then κ (rowFinalUnit divides twoPower g s) i else 0) →
      ∀ j i : Fin q,
      E.rowDecoderRows divides twoPower x last κ g s j ᵥ*
          passageBlock (packetPassage (E.rowDecoderChain divides twoPower x last g s).packet false).operator j i =
        if i = j then E.rowDecoderRows divides twoPower x last κ g s i else 0
  | 0, s, κOwn, j, i => κOwn j i
  | g + 1, s, κOwn, j, i => by
      change productReading (rowReading C) _ j ᵥ* passageBlock (packetPassage ((orientedSegment D DL DR C
        (carryKey D DL DR (carryFrom divides twoPower s 1)) false).packet.successive DL.control DR.control
          (E.rowDecoderChain divides twoPower x last g (carryFrom divides twoPower s 1).finish).packet) false).operator
            j i = _
      rw [packetPassage_successive]
      exact productReading_own _ _ _ _ (fun j i => rowLetter_own C divides twoPower s j i)
        (fun j i => rowDecoderRows_own x last κ g _ κOwn j i) j i

/-- **The slide of the reading of a row decoder input** (Lemmas 14.13 and 14.20): from the slide of the
reading `κ u` of the field current along the mirror rectangle of its path `u → 1` at the reached source `u`, the
product reading from the source `s` slides along the mirror rectangle of `s → 1`. -/
theorem rowDecoderRows_slide (x : NativeSourceUnit period phasePeriod → Letter) (last : ∀ u, E.WordChain [x u] u)
    (κ : ∀ u, Matrix (Fin q) (last u).Index ℂ) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
      (∀ v y : Fin q, rightRatioBlock (leftPowerSourceMatrix embed (rowFinalUnit divides twoPower g s).val.val)
          (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val) v y *
            κ (rowFinalUnit divides twoPower g s) =
        κ (rowFinalUnit divides twoPower g s) *
          passageBlock (packetPassage (last (rowFinalUnit divides twoPower g s)).packet true).operator v y) →
      ∀ v y : Fin q,
      rightRatioBlock (leftPowerSourceMatrix embed s.val.val)
          (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val) v y *
          E.rowDecoderRows divides twoPower x last κ g s =
        E.rowDecoderRows divides twoPower x last κ g s *
          passageBlock (packetPassage (E.rowDecoderChain divides twoPower x last g s).packet true).operator v y
  | 0, s, κSlide, v, y => κSlide v y
  | g + 1, s, κSlide, v, y => by
      have hp : (packetPassage (E.rowDecoderChain divides twoPower x last (g + 1) s).packet true).operator =
          successiveCarrierPassage (packetPassage (orientedSegment D DL DR C
            (carryKey D DL DR (carryFrom divides twoPower s 1)) false).packet true).operator
            (packetPassage (E.rowDecoderChain divides twoPower x last g
              (carryFrom divides twoPower s 1).finish).packet true).operator :=
        packetPassage_successive _ _ true
      rw [hp]
      exact productReading_slide _ _ _ (unitPower_hadamard C (carryFrom divides twoPower s 1).finish) _ _ _ _
        (fun v y => rowLetter_slide C divides twoPower s v y)
        (fun v y => rowDecoderRows_slide x last κ g _ κSlide v y) v y

end EvenTableLetters

end SymPlGH.Record.Direct
