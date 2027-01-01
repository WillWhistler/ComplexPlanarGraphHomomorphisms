module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossoverMatchgate

/-! The six vertex points and seven straight edges stay in the same rectangle. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph PlanarHom.RadialPottsAssemblyGeometry
open unitInterval

/-- The exact fixed cell has horizontal half-width three fifths and
vertical half-height four fifths. -/
theorem caiGorensteinCrossoverPoint_bounds (vertex : Fin 4 ⊕ Fin 2) :
    |(caiGorensteinCrossoverPoint vertex).1| ≤ (3 : ℝ) / 5 ∧
      |(caiGorensteinCrossoverPoint vertex).2| ≤ (4 : ℝ) / 5 := by
  cases vertex with
  | inl port =>
    fin_cases port <;> norm_num [caiGorensteinCrossoverPoint, Matrix.cons_val_two, Matrix.cons_val_three]
  | inr inner =>
    fin_cases inner <;> norm_num [caiGorensteinCrossoverPoint]

/-- The segment between two points in the same centred interval stays in that interval. -/
theorem abs_interpolate_le (a b radius : ℝ) (time : I)
    (first : |a| ≤ radius) (second : |b| ≤ radius) :
    |(1 - (time : ℝ)) * a + (time : ℝ) * b| ≤ radius := by
  have leftWeight : 0 ≤ 1 - (time : ℝ) := sub_nonneg.mpr time.property.2
  have rightWeight : 0 ≤ (time : ℝ) := time.property.1
  obtain ⟨alo, ahi⟩ := abs_le.mp first
  obtain ⟨blo, bhi⟩ := abs_le.mp second
  apply abs_le.mpr
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left alo leftWeight, mul_le_mul_of_nonneg_left blo rightWeight],
    by nlinarith [mul_le_mul_of_nonneg_left ahi leftWeight, mul_le_mul_of_nonneg_left bhi rightWeight]⟩

theorem caiGorensteinCrossoverGraph_diskDrawing_point_bounds (K : Type) [Field K]
    (vertex : Fin 4 ⊕ Fin 2) :
    |((caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.point vertex).1| ≤ (3 : ℝ) / 5 ∧
      |((caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.point vertex).2| ≤ (4 : ℝ) / 5 := by
  rw [caiGorensteinCrossoverGraph_diskDrawing_point]
  exact caiGorensteinCrossoverPoint_bounds vertex

theorem caiGorensteinCrossoverGraph_diskDrawing_curve_bounds (K : Type) [Field K]
    (edge : Fin 7) (time : I) :
    |((caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.curve edge time).1| ≤ (3 : ℝ) / 5 ∧
      |((caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.curve edge time).2| ≤ (4 : ℝ) / 5 := by
  rw [caiGorensteinCrossoverGraph_diskDrawing_curve]
  have source := caiGorensteinCrossoverPoint_bounds ((caiGorensteinCrossoverGraph K).source edge)
  have target := caiGorensteinCrossoverPoint_bounds ((caiGorensteinCrossoverGraph K).target edge)
  exact ⟨abs_interpolate_le _ _ _ time source.1 target.1,
    abs_interpolate_le _ _ _ time source.2 target.2⟩

end SymPlGH.Bridge
