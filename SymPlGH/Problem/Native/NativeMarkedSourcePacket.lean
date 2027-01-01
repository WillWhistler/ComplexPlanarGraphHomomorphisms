module

public import SymPlGH.Problem.Native.NativeBankCarrier
public import SymPlGH.Problem.Marked.MarkedCheckerboardEnclosingPassage
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct

/-!
# Source packets on their original marked cuts

A packet keeps its original boundary currents as well as the source
crossing at each end. The mark coefficients and the coordinate
lengths are kept separately when multiplying exact tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n m k : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site[" side "]" => (fun _ : Fin 1 => side)

/-- An occupied chart in the original order and with the original
currents on its boundary. -/
structure NativePacketCut (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (word : Fin n → Bool) (currents : Fin n → R.PortCurrent)
    (X : Type) [Fintype X] [DecidableEq X] where
  chart : Matrix (Fin n → Colour) X ℂ
  isometry : chartᴴ * chart = 1
  gauge : ℂˣ
  projector : MarkedRectangularOperator R word word currents currents
  projectorScale : P.field.Kˣ
  projectorRead : projector.table.map embed = embed (projectorScale : P.field.K) • (chart * chartᴴ)

namespace NativePacketCut

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {u : Fin n → Bool} {v : Fin m → Bool} {w : Fin k → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent} {t : Fin k → R.PortCurrent}

/-- Ordered juxtaposition places both occupied projectors. -/
def tensor (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v q Y) :
    NativePacketCut R embed (Fin.append u v) (Fin.append p q) (X × Y) where
  chart := orderedProductChart A.chart B.chart
  isometry := orderedProductChart_isometry _ _ A.isometry B.isometry
  gauge := A.gauge * B.gauge
  projector := A.projector.parallel B.projector
  projectorScale := A.projectorScale * B.projectorScale
  projectorRead := table_map_parallel_projection _ _ embed _ _ _ _ A.projectorRead B.projectorRead

/-- The exact scalar of a placed map, with its output to input chart length. -/
def multiplier (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v q Y)
    (s : P.field.Kˣ) : ℂ :=
  embed (s : P.field.K) * ((B.gauge / A.gauge : ℂˣ) : ℂ)

/-- A placed map preserves the actual cut currents. Its field factor
records the measured coefficients on both physical cuts. -/
structure PaidMap (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v q Y)
    (f : Matrix Y X ℂ) where
  placed : MarkedRectangularOperator R u v p q
  scale : P.field.Kˣ
  read : placed.table.map embed = A.multiplier B scale • (B.chart * f * A.chartᴴ)

namespace PaidMap

/-- The occupied identity is the original projector. -/
def identity (A : NativePacketCut R embed u p X) : A.PaidMap A (1 : Matrix X X ℂ) where
  placed := A.projector
  scale := A.projectorScale
  read := by simp [projectorRead, multiplier]

/-- At a shared cut the chart lengths cancel and the original marks are sewn. -/
def series {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
    {C : NativePacketCut R embed w t Z} {f : Matrix Y X ℂ} {g : Matrix Z Y ℂ}
    (F : A.PaidMap B f) (G : B.PaidMap C g) : A.PaidMap C (g*f) where
  placed := F.placed.series G.placed
  scale := G.scale * F.scale
  read := by
    rw [table_map_series, F.read, G.read, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · simp only [multiplier, Units.val_mul, map_mul]
      rw [mul_mul_mul_comm, ← Units.val_mul, div_mul_div_cancel]
    · symm
      calc
        _ = C.chart * (g * ((B.chartᴴ * B.chart) * (f * A.chartᴴ))) := by
          rw [B.isometry, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]

end PaidMap
end NativePacketCut

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- The passage of one physical shore on the original packet. -/
structure NativePacketPassage (A : NativePacketCut R embed u p X)
    (side : Bool) (colour : I ↪ Colour) where
  operator : Matrix (X × I) (I × X) ℂ
  blocks : CheckerboardBlockProjections operator
  placed : MarkedRectangularOperator R (Fin.append site[side] u) (Fin.append u site[side])
    (Fin.append 0 p) (Fin.append p 0)
  scale : P.field.Kˣ
  read : let H := physicalPinChart (singleHostNumbering colour)
    placed.table.map embed = embed (scale : P.field.K) •
      (orderedProductChart A.chart H * operator * (orderedProductChart H A.chart)ᴴ)

/-- The two inverse laws of a physical packet passage. -/
theorem NativePacketPassage.unitary {A : NativePacketCut R embed u p X}
    {side : Bool} {colour : I ↪ Colour} (W : NativePacketPassage A side colour) :
    W.operatorᴴ * W.operator = 1 ∧ W.operator * W.operatorᴴ = 1 :=
  W.blocks.unitary

variable {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)}

/-- The two ordered sides of the same source-crossing cube. -/
def NativeSourceCube {D : Type} [Fintype D] [DecidableEq D]
    (S T : Matrix (I × I) (I × I) ℂ)
    (L W : Matrix (D × I) (I × D) ℂ) : Prop :=
  successiveCablePassage L W * (S ⊗ₖ (1 : Matrix D D ℂ)) =
    ((1 : Matrix D D ℂ) ⊗ₖ T) * successiveCablePassage W L

/-- The two marked passages on the same occupied cut, ending at
    the prescribed global source crossings. -/
structure NativeMarkedSourcePacket {U : Type}
    (sources : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed)
    (a b : U) (word : Fin n → Bool) (currents : Fin n → R.PortCurrent)
    (D : Type) [Fintype D] [DecidableEq D] where
  cut : NativePacketCut R embed word currents D
  left : NativePacketPassage cut false leftColour
  right : NativePacketPassage cut true rightColour
  cube : NativeSourceCube (checkerboardSourceCrossing (sources a).matrix)
    (checkerboardSourceCrossing (sources b).matrix) left.operator right.operator


end SymPlGH.TwoSorted
