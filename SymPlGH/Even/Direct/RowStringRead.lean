module

public import SymPlGH.Even.Direct.RowLetterReading

/-!
# The string read of the row strings

Lemmas 14.13 and 14.21. On the stored
row string of degree `k` the string read at the colour `x` of `A_L` is the costate of the vacuum of each pad of `Bank_R`
and, at each letter `W`, the row `x` of its reading `Λ`. The caps of the vacua are paid maps to the empty cut.

* `NativeEndpointVacuum.capPaid`, `NativePacketCut.PaidMap.ofCutEq`: the paid cap of a vacuum, a paid identity.
* `EvenTableLetters.rowStringRead`: the string read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- **The cap of an endpoint vacuum, paid** (Section 14): the placed cap reads the costate of the vacuum. -/
def NativeEndpointVacuum.capPaid {a b : U} {A : NativeMarkedSourcePacket source a b u p X}
    (v : NativeEndpointVacuum A) : A.cut.PaidMap (NativePacketCut.empty R embed) v.vacuumᴴ where
  placed := v.cap
  scale := v.capScale
  read := by
    rw [v.capRead]
    have g : ((NativePacketCut.empty R embed).gauge / A.cut.gauge : ℂˣ) = A.cut.gauge⁻¹ := by
      change (1 / A.cut.gauge : ℂˣ) = _
      rw [one_div]
    simp only [NativePacketCut.multiplier, g]
    rfl

/-- A paid identity between two equal cuts. -/
def NativePacketCut.PaidMap.ofCutEq {A B : NativePacketCut R embed u p X} (h : A = B) :
    A.PaidMap B (1 : Matrix X X ℂ) := by
  subst h
  exact NativePacketCut.PaidMap.identity A

end SymPlGH.TwoSorted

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
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The string read of a row vertex** (Lemmas 14.13 and 14.21): on the stored row string of degree `g`, the
costates of
the vacua of its pads and, at each letter `W`, the row `x` of its reading `Λ`. -/
def rowStringRead (x : Fin q) : (g : ℕ) → (E.rowStringChain divides twoPower g).Index → ℂ
  | 0 => fun a => star ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum a ())
  | g + 1 => fun a => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
      (rowReading C x a.2.1 * rowStringRead x g a.2.2)

end EvenTableLetters

end SymPlGH.Record.Direct
