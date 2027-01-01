module

public import SymPlGH.Problem.Marked.MarkedSuccessiveCarrierChart
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedCutProjection

/-!
# Place the sequential passage through an enclosing word

The packet word consists of the left, middle and right
occupied codes. The original supported identities fix the
spectators and restrict the input to that same product chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Kronecker Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {u : Fin b → Bool} {v : Fin c → Bool} {w : Fin d → Bool}
  {h : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent}
  {q : Fin c → R.PortCurrent} {s : Fin d → R.PortCurrent}
  {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

local notation "Colour" => Fin l ⊕ Fin r
local notation "packet" => Fin.append u (Fin.append v w)
local notation "currents" => Fin.append p (Fin.append q s)

variable (hostWire : MarkedRectangularOperator R host host h h)
  (leftWire : MarkedRectangularOperator R u u p p)
  (middleWire : MarkedRectangularOperator R v v q q)
  (rightWire : MarkedRectangularOperator R w w s s)
  (leftPass : MarkedRectangularOperator R (Fin.append host u) (Fin.append u host)
    (Fin.append h p) (Fin.append p h))
  (middlePass : MarkedRectangularOperator R (Fin.append host v) (Fin.append v host)
    (Fin.append h q) (Fin.append q h))
  (rightPass : MarkedRectangularOperator R (Fin.append host w) (Fin.append w host)
    (Fin.append h s) (Fin.append s h))

/-- The physical strand crosses the three packets in their order. -/
def checkerboardEnclosingPassage :
    MarkedRectangularOperator R (Fin.append host packet) (Fin.append packet host)
      (Fin.append h currents) (Fin.append currents h) :=
  (hostWire.parallel (leftWire.parallel (middleWire.parallel rightWire))).series
    (placedLabelThroughTwoCarriers leftWire (middleWire.parallel rightWire) leftPass
      (placedLabelThroughTwoCarriers middleWire rightWire middlePass rightPass))

/-- The whole marked table has the successive analytic passage
on the same product chart. Every spectator and the placed input
projection contribute their exact field multipliers. -/
theorem table_map_checkerboardEnclosingPassage
    (embed : P.field.K →+* ℂ)
    (H : Matrix (Fin a → Colour) I ℂ) (A : Matrix (Fin b → Colour) X ℂ)
    (B : Matrix (Fin c → Colour) Y ℂ) (C : Matrix (Fin d → Colour) Z ℂ)
    (aIso : Aᴴ * A = 1) (bIso : Bᴴ * B = 1) (cIso : Cᴴ * C = 1)
    (L : Matrix (X × I) (I × X) ℂ) (M : Matrix (Y × I) (I × Y) ℂ)
    (N : Matrix (Z × I) (I × Z) ℂ)
    (e x y z f g k : P.field.K)
    (readHost : hostWire.table.map embed = embed e • (H * Hᴴ))
    (readLeft : leftWire.table.map embed = embed x • (A * Aᴴ))
    (readMiddle : middleWire.table.map embed = embed y • (B * Bᴴ))
    (readRight : rightWire.table.map embed = embed z • (C * Cᴴ))
    (readL : leftPass.table.map embed * orderedProductChart H A =
      embed f • (orderedProductChart A H * L))
    (readM : middlePass.table.map embed * orderedProductChart H B =
      embed g • (orderedProductChart B H * M))
    (readN : rightPass.table.map embed * orderedProductChart H C =
      embed k • (orderedProductChart C H * N)) :
    let J := orderedProductChart A (orderedProductChart B C)
    (checkerboardEnclosingPassage hostWire leftWire middleWire rightWire leftPass middlePass rightPass).table.map embed =
      embed ((e * (x * (y * z))) * ((x * ((y * k) * (g * z))) * (f * (y * z)))) •
        (orderedProductChart J H * successiveCarrierPassage L (successiveCarrierPassage M N) *
          (orderedProductChart H J)ᴴ) := by
  intro J
  let Q := middleWire.parallel rightWire
  let K := orderedProductChart B C
  have rightProj : Q.table.map embed = embed (y * z) • (K * Kᴴ) :=
    table_map_parallel_projection middleWire rightWire embed B C y z readMiddle readRight
  have inputProj : (hostWire.parallel (leftWire.parallel Q)).table.map embed =
      embed (e * (x * (y * z))) • (orderedProductChart H J * (orderedProductChart H J)ᴴ) :=
    table_map_parallel_projection hostWire (leftWire.parallel Q) embed H J e (x * (y * z)) readHost
      (table_map_parallel_projection leftWire Q embed A K x (y * z) readLeft rightProj)
  have action {n : ℕ} {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
      {U : Type} [Fintype U] [DecidableEq U] (wire : MarkedRectangularOperator R word word current current)
      (D : Matrix (Fin n → Colour) U ℂ) (iso : Dᴴ * D = 1) (t : P.field.K)
      (read : wire.table.map embed = embed t • (D * Dᴴ)) :
      wire.table.map embed * D = embed t • (D * (1 : Matrix U U ℂ)) :=
    table_map_onChart_of_supported wire embed D D 1 t iso (by simpa only [Matrix.mul_one] using read)
  have tailRead := table_map_placedLabelThroughTwoCarriers_onChart middleWire rightWire middlePass rightPass
    embed H B C M N y z g k (action middleWire B bIso y readMiddle)
    (action rightWire C cIso z readRight) readM readN
  have rawRead := table_map_placedLabelThroughTwoCarriers_onChart leftWire Q leftPass
    (placedLabelThroughTwoCarriers middleWire rightWire middlePass rightPass)
    embed H A K L (successiveCarrierPassage M N) x (y * z) f _ (action leftWire A aIso x readLeft)
    (action Q K (orderedProductChart_isometry B C bIso cIso) (y * z) rightProj) readL tailRead
  exact table_map_inputProjection _ _ embed _ _ _ _ _ inputProj rawRead

end SymPlGH.TwoSorted.MarkedRectangularOperator
