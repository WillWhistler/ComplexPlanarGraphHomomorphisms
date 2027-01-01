module

public import SymPlGH.Problem.Ising.IsingAmbientProbePlanar

/-!
# Ordinary degrees in a labelled column probe

Only occurrences of label zero contribute to the old degree. A probe
attachment prints one label-one bridge and shifts the entire probe
by the old vertex count. The original degrees are unchanged on both
sides of the bridge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open SymPlGH.IsingAmbient
open scoped Classical

/-- A raw edge: a label and two endpoints. -/
abbrev RawEdge := ℕ × (ℕ × ℕ)

/-- Shift the endpoints of an edge. -/
def shiftEdge (offset : ℕ) (edge : RawEdge) : RawEdge :=
  (offset + edge.1, offset + edge.2.1, edge.2.2)

/-- Read the two ordinary incidences as independent contributions. -/
def crossIncidence (v : ℕ) (edge : RawEdge) : ℕ :=
  if edge.2.2 = 0 then (if edge.1 = v then 1 else 0) + (if edge.2.1 = v then 1 else 0)
  else 0

/-- The number of cross incidences at a vertex. -/
def crossDegree (g : MixedCode) (v : ℕ) : ℕ :=
  (g.edges.map (crossIncidence v)).sum

/-- The literal attachment word retains every old occurrence and adds
one fresh copy of every probe occurrence. -/
theorem attachProbe_edges {b : ℕ} (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (bridge : Fin b) (input : ℕ × MixedCode) :
    (attachProbe probe probeRoot bridge input).edges =
      input.2.edges ++ (input.1, input.2.vertices + probeRoot.val, bridge.val) ::
        probe.edges.map (shiftEdge input.2.vertices) := by
  unfold attachProbe attachTemplate
  simp only [probeTemplate, List.map_cons, List.map_map, Function.comp_def]
  congr 1
  simp [shiftEdge, remapEdge, remapVertex]

private theorem shiftIncidence_old {offset v : ℕ} (old : v < offset) (edge : RawEdge) :
    crossIncidence v (shiftEdge offset edge) = 0 := by
  have src : offset + edge.1 ≠ v := by omega
  have dst : offset + edge.2.1 ≠ v := by omega
  simp [crossIncidence, shiftEdge, src, dst]

private theorem shiftIncidence_copy (offset v : ℕ) (edge : RawEdge) :
    crossIncidence (offset + v) (shiftEdge offset edge) = crossIncidence v edge := by
  simp [crossIncidence, shiftEdge]

/-- Attaching a probe through a coupon leaves the old cross degree
unchanged at every host vertex, including the host root. -/
theorem crossDegree_attachProbe_old (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (input : ℕ × MixedCode) (v : ℕ) (old : v < input.2.vertices) :
    crossDegree (attachProbe probe probeRoot (1 : Fin 2) input) v = crossDegree input.2 v := by
  simp only [crossDegree, attachProbe_edges, List.map_append, List.map_cons, List.map_map,
    List.sum_append, List.sum_cons, Function.comp_def, shiftIncidence_old old]
  have bridge : crossIncidence v (input.1, input.2.vertices + probeRoot.val, (1 : Fin 2).val) = 0 := rfl
  rw [bridge]
  simp

/-- In the copied probe, the old cross degrees are read without any
increase at the rooted attachment point. -/
theorem crossDegree_attachProbe_copy (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (input : ℕ × MixedCode) (valid : input.2.Valid 2 0) (v : ℕ) :
    crossDegree (attachProbe probe probeRoot (1 : Fin 2) input) (input.2.vertices + v) =
      crossDegree probe v := by
  have old : input.2.edges.map (crossIncidence (input.2.vertices + v)) =
      input.2.edges.map (fun _ => 0) := by
    apply List.map_congr_left
    intro edge mem
    obtain ⟨left, right, _⟩ := valid.1 edge mem
    have src : edge.1 ≠ input.2.vertices + v := by omega
    have dst : edge.2.1 ≠ input.2.vertices + v := by omega
    simp [crossIncidence, src, dst]
  have bridge : crossIncidence (input.2.vertices + v) (input.1, input.2.vertices + probeRoot.val, 1) = 0 := rfl
  simp [crossDegree, attachProbe_edges, old, bridge, shiftIncidence_copy, List.map_map, Function.comp_def]

end SymPlGH.TwoSorted.NativeColumnCoupon
