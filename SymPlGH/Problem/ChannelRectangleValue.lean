module

public import SymPlGH.Problem.ChannelRectangle
public import SymPlGH.Problem.ChannelPairReadouts

/-!
# Channel composition by a planar two-wire join

The two junctions are private, with unit vertex weights. Summing their
colours yields ordinary matrix multiplication of the Choi operators.
All original edge labels remain present in the composite.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.TwoTerminal
open SymPlGH
open scoped Classical Matrix

variable {V W E F C : Type} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [Fintype C]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] in
private theorem colour_seriesLeft (a b b' a' c c' : C) (u : V → C) (v : W → C)
    (z : Fin 4 ⊕ V) :
    Sum.elim ![a,b,b',a'] (Sum.elim (fun s => cond s c' c) (Sum.elim u v))
      (channelSeriesLeft z) = Sum.elim ![a,c,c',a'] u z := by
  rcases z with i | w
  · fin_cases i <;> rfl
  · rfl

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] in
private theorem colour_seriesRight (a b b' a' c c' : C) (u : V → C) (v : W → C)
    (z : Fin 4 ⊕ W) :
    Sum.elim ![a,b,b',a'] (Sum.elim (fun s => cond s c' c) (Sum.elim u v))
      (channelSeriesRight z) = Sum.elim ![c,b,b',c'] v z := by
  rcases z with i | w
  · fin_cases i <;> rfl
  · rfl

/-- Composition contracts the two glued indices with one copy of
each private colouring sum. -/
theorem boundaryGraphValue_channelSeriesGraph
    (G : MultiGraph (Fin 4 ⊕ V) E) (H : MultiGraph (Fin 4 ⊕ W) F)
    (A : E → Matrix C C ℂ) (B : F → Matrix C C ℂ)
    (a b b' a' : C) :
    boundaryGraphValue (channelSeriesGraph G H) (Sum.elim A B) (fun _ => 1)
      ![a,b,b',a'] =
      ∑ c, ∑ c',
        boundaryGraphValue G A (fun _ => 1) ![a,c,c',a'] *
          boundaryGraphValue H B (fun _ => 1) ![c,b,b',c'] := by
  simp only [boundaryGraphValue, Finset.prod_const_one, one_mul]
  rw [sum_colorings_sum, sum_colorings_bool]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [sum_colorings_sum]
  simp only [Fintype.prod_sum_type, channelSeriesGraph, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, colour_seriesLeft, colour_seriesRight,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Physical two-wire composition implements the channel product
in its declared matrix-unit order. -/
theorem fourTerminalChoiOperator_series
    (G : MultiGraph (Fin 4 ⊕ V) E) (H : MultiGraph (Fin 4 ⊕ W) F)
    (A : E → Matrix C C ℂ) (B : F → Matrix C C ℂ) :
    fourTerminalChoiOperator (channelSeriesGraph G H) (Sum.elim A B) (fun _ => 1) =
      fourTerminalChoiOperator H B (fun _ => 1) * fourTerminalChoiOperator G A (fun _ => 1) := by
  ext y x
  simp only [fourTerminalChoiOperator, adjacentChoiOperator, Matrix.of_apply,
    boundaryGraphValue_channelSeriesGraph, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

end SymPlGH
