module

public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Problem.Native.NativePaidFieldPacketDecoder
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.Checkerboard.CheckerboardHostFringeInterchange
public import SymPlGH.Core.PoweredRatioRestriction

/-!
# Read the right-field decoder through its actual source packet

The carrier first goes from source one to the field source. The
field range returns to source one. The original projected gather
then transports the left probe past the whole decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : Fin 1 → R.PortCurrent}
  {source : U → PlacedCheckerboardSource (P := P) (I := Fin q) R false true
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q) embed}
  {one a : U}

local notation "H" => physicalPinChart (controlEmbedding q q)
local notation "IdHost" => (1 : Matrix (Fin q) (Fin q) ℂ)
local notation "count" => (q : ℂ)

variable (L : CheckerboardEncoderControl R false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) embed)
  (C : CheckerboardEncoderControl R true
    (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q) embed)
  (F : NativeMarkedSourcePacket source one a rightControl p X)
  (G : NativeMarkedSourcePacket source a one rightControl (-p) Y)
  (J : Matrix (Fin q) X ℂ) (K : Matrix (Fin q) Y ℂ)

private theorem occupied_iso {Z : Type} [Fintype Z] [DecidableEq Z]
    {j : Fin 1 → R.PortCurrent} (A : NativePacketCut R embed rightControl j Z)
    (V : Matrix (Fin q) Z ℂ) (named : A.chart = H * V) : Vᴴ * V = 1 := by
  have square := A.isometry
  rw [named, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ H,
    physicalPinChart_isometry, Matrix.one_mul] at square
  exact square

end SymPlGH.TwoSorted.FieldReaderCycle
