module

public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Pass the original left label through its powered source range

The inverse bundle first moves the carrier to its negative right
current. The left label crosses the actual four-cycle there.
The original positive source bundle brings the carrier back.
Both occupied projectors use the powered left chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker Classical

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "site" => one[false]
local notation "sites" => Fin.append site site
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "H" => physicalPinChart (leftColourEmbedding l r)
local notation "K" => physicalPinChart (controlEmbedding l r)

variable
  (wire : MarkedRectangularOperator R site site p[0] p[0])
  (copies : ℕ) (mirror : MarkedMirrorPlacement R)
  (a b : Fin period) (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (grade : (-(copies : R.PortCurrent)).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))

variable (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

end SymPlGH.TwoSorted.FieldReaderCycle
