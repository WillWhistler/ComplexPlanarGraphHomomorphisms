module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateDisk
public import PlanarHom.IntegerStraightDrawing
public import PlanarHom.PlaneDrawingAffineBall

/-!
# The signed matching crossover of Cai–Gorenstein

Figure 6 of *Matchgates Revisited* uses two internal vertices and
seven edges. The central edge has weight minus one. All seven edges
are retained below, and the four removal bits follow the disk order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph PlanarHom.IntegerStraightDrawing
open PlanarHom.RadialPottsAssemblyGeometry
open unitInterval

def crossoverSource : Fin 7 → Fin 4 ⊕ Fin 2 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 0, .inl 1]

def crossoverTarget : Fin 7 → Fin 4 ⊕ Fin 2 :=
  ![.inr 0, .inr 0, .inr 1, .inr 1, .inr 1, .inl 3, .inl 2]

/-- The four terminals run around the disk as top left, bottom left,
bottom right, and top right. -/
def caiGorensteinCrossoverGraph (K : Type) [Field K] : OrderedOpenWeightedGraph K 4 2 7 where
  source := crossoverSource
  target := crossoverTarget
  distinct := by decide
  weight edge := if edge = 4 then -1 else 1

def crossoverVertexActive (word : Fin 4 → Fin 2) : Fin 4 ⊕ Fin 2 → Prop
  | .inl port => word port = 0
  | .inr _ => True

instance (word : Fin 4 → Fin 2) (vertex : Fin 4 ⊕ Fin 2) :
    Decidable (crossoverVertexActive word vertex) := by
  cases vertex <;> unfold crossoverVertexActive <;> infer_instance

private def crossoverMatching (word : Fin 4 → Fin 2) (selected : Finset (Fin 7)) : Prop :=
  (∀ edge ∈ selected,
    crossoverVertexActive word (crossoverSource edge) ∧
      crossoverVertexActive word (crossoverTarget edge)) ∧
  ∀ vertex, crossoverVertexActive word vertex →
    (selected.filter (fun edge => crossoverSource edge = vertex ∨ crossoverTarget edge = vertex)).card = 1

private def crossoverMatchings (word : Fin 4 → Fin 2) : Finset (Finset (Fin 7)) :=
  if word = ![0, 0, 0, 0] then {{4, 5, 6}, {0, 3, 6}, {1, 2, 5}}
  else if word = ![0, 0, 1, 1] then ∅
  else if word = ![0, 1, 0, 1] then {{0, 2}}
  else if word = ![0, 1, 1, 0] then {{0, 3}, {4, 5}}
  else if word = ![1, 0, 0, 1] then {{1, 2}, {4, 6}}
  else if word = ![1, 0, 1, 0] then {{1, 3}}
  else if word = ![1, 1, 1, 1] then {{4}}
  else ∅

private theorem crossoverWord_eq_vector (word : Fin 4 → Fin 2) :
    word = ![word 0, word 1, word 2, word 3] := by
  funext port
  fin_cases port <;> rfl

set_option maxRecDepth 16000 in
private theorem crossoverMatching_iff (word : Fin 4 → Fin 2) (selected : Finset (Fin 7)) :
    crossoverMatching word selected ↔ selected ∈ crossoverMatchings word := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 2, word = ![a, b, c, d] :=
    ⟨word 0, word 1, word 2, word 3, crossoverWord_eq_vector word⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    unfold crossoverMatching <;> decide +revert

private theorem crossoverMatching_of_graph (K : Type) [Field K]
    (word : Fin 4 → Fin 2) (selected : Finset (Fin 7)) :
    (caiGorensteinCrossoverGraph K).IsPerfectMatching word selected ↔ crossoverMatching word selected := by
  classical
  let graph := caiGorensteinCrossoverGraph K
  have active (vertex : Fin 4 ⊕ Fin 2) :
      graph.active word vertex ↔ crossoverVertexActive word vertex := by
    cases vertex <;> rfl
  have filters (vertex : Fin 4 ⊕ Fin 2) :
      (selected.filter (fun e => graph.source e = vertex ∨ graph.target e = vertex)) =
        selected.filter (fun e => crossoverSource e = vertex ∨ crossoverTarget e = vertex) := by
    ext e
    simp [graph, caiGorensteinCrossoverGraph]
  change graph.IsPerfectMatching word selected ↔ _
  simp only [OrderedOpenWeightedGraph.IsPerfectMatching, crossoverMatching, active, filters]
  rfl

set_option maxRecDepth 16000 in
private theorem crossoverMatchingSum_int (word : Fin 4 → Fin 2) :
    (∑ selected ∈ crossoverMatchings word, ∏ edge ∈ selected, if edge = 4 then (-1 : ℤ) else 1) =
      (if word 0 = word 2 ∧ word 1 = word 3 then
        if word 0 = 1 ∧ word 1 = 1 then -1 else 1 else 0) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 2, word = ![a, b, c, d] :=
    ⟨word 0, word 1, word 2, word 3, crossoverWord_eq_vector word⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- The deletion table transmits each diagonal bit. A simultaneous
selection of both passages contributes one minus sign. -/
theorem caiGorensteinCrossoverGraph_signature
    (K : Type) [Field K] (word : Fin 4 → Fin 2) :
    (caiGorensteinCrossoverGraph K).signature word =
      if word 0 = word 2 ∧ word 1 = word 3 then
        if word 0 = 1 ∧ word 1 = 1 then -1 else 1
      else 0 := by
  classical
  have enumeration : Finset.univ.filter ((caiGorensteinCrossoverGraph K).IsPerfectMatching word) =
      crossoverMatchings word := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (crossoverMatching_of_graph K word selected).trans (crossoverMatching_iff word selected)
  rw [OrderedOpenWeightedGraph.signature, enumeration]
  have cast := congrArg (fun value : ℤ => (value : K)) (crossoverMatchingSum_int word)
  simpa only [caiGorensteinCrossoverGraph, Int.cast_sum, Int.cast_prod, apply_ite,
    Int.cast_neg, Int.cast_one, Int.cast_zero] using cast

def crossoverPoint : Fin 4 ⊕ Fin 2 → Point :=
  Sum.elim (![(-6, 8), (-6, -8), (6, -8), (6, 8)]) (![(-3, 0), (3, 0)])

def crossoverIncidence : MultiGraph (Fin 4 ⊕ Fin 2) (Fin 7) where
  src := crossoverSource
  dst := crossoverTarget

theorem crossoverIntegerCertificate : Certificate crossoverIncidence crossoverPoint where
  injective := by decide
  nondegenerate := by decide
  separated := by decide
  avoids := by decide

noncomputable def crossoverDrawing (K : Type) [Field K] :
    PlaneDrawing (caiGorensteinCrossoverGraph K).toMultiGraph :=
  (IntegerStraightDrawing.drawing crossoverIntegerCertificate).placeInBall (0, 0)
    (by norm_num : (0 : ℝ) < 1 / 10)

theorem crossoverDrawing_point (K : Type) [Field K] (v : Fin 4 ⊕ Fin 2) :
    (crossoverDrawing K).point v = (((crossoverPoint v).1 : ℝ) / 10, ((crossoverPoint v).2 : ℝ) / 10) := by
  simp [crossoverDrawing, PlaneDrawing.placeInBall, MultiGraph.placeInBall,
    IntegerStraightDrawing.drawing, toPlane, div_eq_mul_inv, mul_comm]

theorem crossoverDrawing_strictInterior (K : Type) [Field K]
    (e : Fin 7) (t : I) (inside : Inside t) :
    ((crossoverDrawing K).curve e t).1 ^ 2 + ((crossoverDrawing K).curve e t).2 ^ 2 < 1 := by
  have product : (0 : ℝ) < (t : ℝ) * (1 - (t : ℝ)) :=
    mul_pos inside.1 (sub_pos.mpr inside.2)
  fin_cases e <;> norm_num [crossoverDrawing, PlaneDrawing.placeInBall, MultiGraph.placeInBall,
    IntegerStraightDrawing.drawing, IntegerStraightDrawing.curve, affine, toPlane,
    crossoverIncidence, crossoverPoint,
    crossoverSource, crossoverTarget, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    try nlinarith [inside.1, inside.2, sq_nonneg (t : ℝ)]
  have horizontal : |-((1 - (t : ℝ)) * 3) + (t : ℝ) * 3| < 10 :=
    abs_lt.mpr ⟨by linarith [inside.1], by linarith [inside.2]⟩
  linarith

/-- The named signed crossover has a disk drawing witnessing its
cyclic order, with the cut at the north pole. -/
noncomputable def caiGorensteinCrossoverGraph_diskDrawing (K : Type) [Field K] :
    (caiGorensteinCrossoverGraph K).OrderedDiskDrawing where
  disk := CircleCutDiskDrawing.ofStrictEdgeInterior (crossoverDrawing K) (0, 1)
    (by norm_num [rayLength])
    (by
      intro vertex
      rw [crossoverDrawing_point]
      cases vertex with
      | inl port => fin_cases port <;> norm_num [crossoverPoint, Matrix.cons_val_two, Matrix.cons_val_three]
      | inr inner => fin_cases inner <;> norm_num [crossoverPoint])
    (by
      intro vertex
      rw [crossoverDrawing_point]
      cases vertex with
      | inl port => fin_cases port <;> norm_num [crossoverPoint, Matrix.cons_val_two, Matrix.cons_val_three]
      | inr inner => fin_cases inner <;> norm_num [crossoverPoint])
    (crossoverDrawing_strictInterior K)
  portCircle := by
    intro port
    change rayLength ((crossoverDrawing K).point (.inl port)) = 1
    rw [crossoverDrawing_point]
    fin_cases port <;> norm_num [rayLength, crossoverPoint, Matrix.cons_val_two, Matrix.cons_val_three]
  portOrder := by
    intro first second ordered
    change CirclePoleChart.height (0, 1) ((crossoverDrawing K).point (.inl first)) <
      CirclePoleChart.height (0, 1) ((crossoverDrawing K).point (.inl second))
    rw [crossoverDrawing_point, crossoverDrawing_point]
    fin_cases first <;> fin_cases second <;>
      norm_num [CirclePoleChart.height, CirclePoleChart.rotate, halfPlaneMap, inverseDen,
        crossoverPoint, Matrix.cons_val_two, Matrix.cons_val_three] at *

/-- The source coordinates of the signed cell, in the order used
when placing it at a crossing of two straight passages. -/
noncomputable def caiGorensteinCrossoverPoint : Fin 4 ⊕ Fin 2 → Plane :=
  Sum.elim ![(-3 / 5, 4 / 5), (-3 / 5, -4 / 5), (3 / 5, -4 / 5), (3 / 5, 4 / 5)]
    ![(-3 / 10, 0), (3 / 10, 0)]

/-- The disk witness uses exactly the six stated coordinates. -/
theorem caiGorensteinCrossoverGraph_diskDrawing_point (K : Type) [Field K]
    (v : Fin 4 ⊕ Fin 2) :
    (caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.point v = caiGorensteinCrossoverPoint v := by
  change (crossoverDrawing K).point v = _
  rw [crossoverDrawing_point]
  cases v with
  | inl port => fin_cases port <;> norm_num [crossoverPoint, caiGorensteinCrossoverPoint,
      Matrix.cons_val_two, Matrix.cons_val_three]
  | inr inside => fin_cases inside <;> norm_num [crossoverPoint, caiGorensteinCrossoverPoint]

/-- The disk witness draws each of the seven actual edges as a
straight segment between its stated coordinates. -/
theorem caiGorensteinCrossoverGraph_diskDrawing_curve (K : Type) [Field K]
    (edge : Fin 7) (time : I) :
    (caiGorensteinCrossoverGraph_diskDrawing K).disk.drawing.curve edge time =
      affine (caiGorensteinCrossoverPoint ((caiGorensteinCrossoverGraph K).source edge))
        (caiGorensteinCrossoverPoint ((caiGorensteinCrossoverGraph K).target edge)) time := by
  rw [← caiGorensteinCrossoverGraph_diskDrawing_point K, ← caiGorensteinCrossoverGraph_diskDrawing_point K]
  change (crossoverDrawing K).curve edge time =
    affine ((crossoverDrawing K).point (crossoverSource edge))
      ((crossoverDrawing K).point (crossoverTarget edge)) time
  apply Prod.ext <;>
    simp only [crossoverDrawing, PlaneDrawing.placeInBall, MultiGraph.placeInBall, IntegerStraightDrawing.drawing,
      IntegerStraightDrawing.curve, ContinuousMap.coe_mk, crossoverIncidence, Function.comp_apply, affine] <;> ring

end SymPlGH.Bridge
