module

public import SymPlGH.Problem.Marked.MarkedSuccessiveCarrierChart
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedCutProjection

/-!
# A placed code through two equal carrier grades

The same charged passage crosses each carrier in order. The
initial projections read its whole table on the original code
chart and on the two physical carrier charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Classical Matrix

variable {l r n a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {code : Fin n → Bool} {host : Fin a → Bool}
  {c : Fin n → R.PortCurrent} {d : Fin a → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

variable (codeWire : MarkedRectangularOperator R code code c c)
  (wire : MarkedRectangularOperator R host host d d)
  (passage : MarkedRectangularOperator R (Fin.append code host) (Fin.append host code)
    (Fin.append c d) (Fin.append d c))

/-- Place the original code through two carriers of the same
grade, at the two consecutive cuts of the passage. -/
def placedRepeatedCarrier :
    MarkedRectangularOperator R (Fin.append code (Fin.append host host))
      (Fin.append (Fin.append host host) code) (Fin.append c (Fin.append d d))
      (Fin.append (Fin.append d d) c) :=
  (codeWire.parallel (wire.parallel wire)).series
    (placedLabelThroughTwoCarriers wire wire passage passage)

/-- The whole supported table reads the twice-cabled passage at
one fixed field multiplier, with the original order of the ports. -/
theorem table_map_placedRepeatedCarrier {D X : Type} [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X]
    (embed : P.field.K →+* ℂ) (J : Matrix (Fin n → Colour) D ℂ)
    (K : Matrix (Fin a → Colour) X ℂ) (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (T : Matrix (X × D) (D × X) ℂ) (s w p : P.field.K)
    (readCode : codeWire.table.map embed = embed s • (J * Jᴴ))
    (readWire : wire.table.map embed = embed w • (K * Kᴴ))
    (readPassage : passage.table.map embed = embed p •
      (orderedProductChart K J * T * (orderedProductChart J K)ᴴ)) :
    (placedRepeatedCarrier codeWire wire passage).table.map embed =
      embed ((s*(w*w))*((w*p)*(p*w))) •
        (orderedProductChart (orderedProductChart K K) J * successiveCarrierPassage T T *
          (orderedProductChart J (orderedProductChart K K))ᴴ) := by
  have placedWire := table_map_onChart_of_supported wire embed K K (1 : Matrix X X ℂ) w kIso
    (by simpa only [Matrix.mul_one] using readWire)
  have placedPassage := table_map_onChart_of_supported passage embed (orderedProductChart J K)
    (orderedProductChart K J) T p (orderedProductChart_isometry J K jIso kIso) readPassage
  have base := table_map_parallel_projection wire wire embed K K w w readWire readWire
  have support := table_map_parallel_projection codeWire (wire.parallel wire) embed J
    (orderedProductChart K K) s (w*w) readCode base
  have middle := table_map_placedLabelThroughTwoCarriers_onChart wire wire passage passage embed J K K
    T T w w p p placedWire placedWire placedPassage placedPassage
  exact table_map_inputProjection _ _ embed _ _ _ (s*(w*w)) ((w*p)*(p*w)) support middle

end SymPlGH.TwoSorted.MarkedRectangularOperator
