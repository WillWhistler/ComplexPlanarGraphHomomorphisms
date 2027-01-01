module

public import SymPlGH.Problem.NativeField.NativeFieldDecoderAlignedCurrents

/-!
# Retain the original signed cuts of a placed fringe

A fringe decoder has one neutral physical output. Its old
input word keeps every port current, with zero total current.
The saved passage square uses the same numbered cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X U : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {side : Bool}

/-- A placed decoder uses its original source-one packet and
the literal fielded output cut. -/
structure NativeFringePlacement (packet : NativeMarkedSourcePacket source one one u p X)
    (host : CheckerboardEncoderControl R side (if side then rc else lc) embed) where
  balanced : ∑ i, p i = 0
  decoder : Matrix I X ℂ
  paid : packet.cut.PaidMap host.hostPacketCut decoder
  square :
    (if side then (checkerboardSourceCrossing (source one).matrix)ᴴ
      else checkerboardSourceCrossing (source one).matrix) * ((1 : Matrix I I ℂ) ⊗ₖ decoder) =
      (decoder ⊗ₖ (1 : Matrix I I ℂ)) *
        (if side then packet.left.operator else packet.right.operator)

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker BigOperators

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {U X Y : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p t : Fin 1 → R.PortCurrent}

local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed
local notation "H" => physicalPinChart (controlEmbedding q q)

end SymPlGH.TwoSorted.FieldReaderCycle
