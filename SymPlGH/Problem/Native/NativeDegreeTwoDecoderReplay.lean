module

public import SymPlGH.Problem.Native.NativeDegreeTwoPassageRead
public import SymPlGH.Problem.Degree.DegreeTwoDecoderLedger
public import SymPlGH.Problem.FramedCheckerboardHostCorners

/-!
# Replay a paid original field decoder

Read the decoder and its passages from their literal marked
tables on the same old cut. The old input is indexed by the
physical assignments used in the surrounding diagram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side probe : Bool} {output input : I ↪ Fin l ⊕ Fin r}
  {word : Fin n → Bool} {charge : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed word charge X}
  {B : NativePacketCut R embed (fun _ : Fin 1 => side) 0 I}

local notation "Id" => (1 : Matrix I I ℂ)

end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH SymPlGH.CopyPartition SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)
  {S : ResiduePalette D.presentation}
  {G Site X : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  [Fintype X] [DecidableEq X]

local notation "K" => D.presentation.field.K
local notation "read" => D.presentation.field.complexEmbedding
local notation "H" =>
    (Matrix.of (fun i j => read (D.presentation.block i j)) : Matrix (Fin q) (Fin q) ℂ)
local notation "Id" => (1 : Matrix (Fin q) (Fin q) ℂ)
local notation "E" => ScalarLedger G k

end SymPlGH.Record
