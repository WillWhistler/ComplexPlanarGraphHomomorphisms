module

public import SymPlGH.Problem.ThetaOccurrencePaths

/-!
# Read the measured heights on the original directed occurrences

For unit germs, the height of a dart uses its own vertex's pole.
The two theta triples can be read directly from the initial and
reversed final occurrences without changing their addresses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization CirclePoleChart RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)

/-- The initial and reversed final occurrence triples have opposite
measured cyclic orders in the given original drawing. -/
theorem theta_cyclicHeights_of_numberedPaths {x y : V} (apart : x ≠ y)
    (length : Fin 3 → ℕ) (arm : ∀ i : Fin 3, NumberedOccurrencePath G (length i+1))
    (starts : ∀ i, (arm i).vertex 0 = x)
    (ends : ∀ i, (arm i).vertex (Fin.last (length i+1)) = y)
    (separateEdges : ∀ i j, i ≠ j → ∀ a b, ((arm i).step a).1 ≠ ((arm j).step b).1)
    (sharedVertices : ∀ i j, i ≠ j → ∀ a b, (arm i).vertex a = (arm j).vertex b →
      (arm i).vertex a = x ∨ (arm i).vertex a = y)
    (ray : Dart E → Plane) (unit : ∀ a, rayLength (ray a) = 1)
    (germs : ∀ a, StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (ray a))
    (pole : V → Plane) (poleCircle : ∀ v, rayLength (pole v) = 1)
    (away : ∀ a, ray a ≠ pole (G.dartPair a).1) :
    let h (a : Dart E) := height (pole (G.dartPair a).1) (ray a)
    let first (i : Fin 3) := (arm i).step 0
    let last (i : Fin 3) := let final := (arm i).step (Fin.last (length i)); (final.1,!final.2)
    CyclicHeightOrder (h (first 0)) (h (first 1)) (h (first 2)) ↔
      CyclicHeightOrder (h (last 0)) (h (last 2)) (h (last 1)) := by
  let first (i : Fin 3) := (arm i).step 0
  let last (i : Fin 3) := let final := (arm i).step (Fin.last (length i)); (final.1,!final.2)
  have firstHost (i : Fin 3) : (G.dartPair (first i)).1 = x :=
    (congrArg Prod.fst ((arm i).endpoints 0)).trans (starts i)
  have lastHost (i : Fin 3) : (G.dartPair (last i)).1 = y := by
    let final := (arm i).step (Fin.last (length i))
    have atTarget : (G.dartPair final).2 = y :=
      (congrArg Prod.snd ((arm i).endpoints (Fin.last (length i)))).trans (ends i)
    have turn : (G.dartPair (final.1,!final.2)).1 = (G.dartPair final).2 := by
      rcases final with ⟨e,b⟩
      cases b <;> rfl
    exact turn.trans atTarget
  have normalized (a : Dart E) : circleRay (ray a) = ray a := by
    apply Prod.ext <;> simp [circleRay,unit a]
  have nonzero (a : Dart E) : ray a ≠ 0 := by
    intro zero
    have norm := unit a
    rw [zero] at norm
    norm_num [rayLength] at norm
  have pAway (i : Fin 3) : circleRay (ray (first i)) ≠ pole x := by
    rw [normalized,← firstHost i]
    exact away (first i)
  have qAway (i : Fin 3) : circleRay (ray (last i)) ≠ pole y := by
    rw [normalized,← lastHost i]
    exact away (last i)
  have actual := D.theta_cyclicRayOrder_of_numberedPaths apart length arm starts ends separateEdges sharedVertices
    ray nonzero germs (pole x) (pole y) (poleCircle x) (poleCircle y) pAway qAway
  change CyclicHeightOrder (height (pole (G.dartPair (first 0)).1) (ray (first 0)))
    (height (pole (G.dartPair (first 1)).1) (ray (first 1)))
    (height (pole (G.dartPair (first 2)).1) (ray (first 2))) ↔
    CyclicHeightOrder (height (pole (G.dartPair (last 0)).1) (ray (last 0)))
      (height (pole (G.dartPair (last 2)).1) (ray (last 2)))
      (height (pole (G.dartPair (last 1)).1) (ray (last 1)))
  simp only [firstHost,lastHost]
  simpa only [normalized] using actual

end PlanarHom.MultiGraph.PlaneDrawing
