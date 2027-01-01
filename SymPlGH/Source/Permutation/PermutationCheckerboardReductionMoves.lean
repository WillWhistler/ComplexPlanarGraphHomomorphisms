module

public import SymPlGH.Source.Permutation.PermutationRootedEvenDegree
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity

/-!
# The two-edge moves of an even bipartite checkerboard map

The root dart marks the outside face. Each move records its original
dart and uses orbit tests for the two opposite ends. In the leaf case
the two-edge disk is a face at the stated corner.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*} (S : PermutationSystem D)

/-- Shore colours are constant at vertices and face colours are
constant along face walks. Both change across an edge. -/
structure CheckerboardColouring where
  shore : D → Bool
  faceColour : D → Bool
  pairInvolutive : Function.Involutive S.right
  shoreAtVertex : ∀ d, shore (S.left d) = shore d
  shoreAcrossEdge : ∀ d, shore (S.right d) = !(shore d)
  colourAtFace : ∀ d, faceColour ((S.left * S.right) d) = faceColour d
  colourAcrossEdge : ∀ d, faceColour (S.right d) = !(faceColour d)

/-- Suppress the two-edge path at a vertex with two distinct
neighbours. The root vertex remains available. -/
def DegreeTwoMove (root d : D) : Prop :=
  TwoDartCycle S.left d ∧ ¬S.left.SameCycle d root ∧
    ¬S.left.SameCycle (S.right d) (S.right (S.left d))

/-- Delete the two edges of a bounded two-dart face with distinct
opposite faces. -/
def BigonMove (root d : D) : Prop :=
  let face := S.left * S.right
  TwoDartCycle face d ∧ ¬face.SameCycle d root ∧
    ¬face.SameCycle (S.right d) (S.right (face d))

/-- Remove the leaf vertex and its pair of parallel edges. The
displayed face is the empty bounded disk between the two edges. -/
def LeafMove (root d : D) : Prop :=
  TwoDartCycle S.left d ∧ ¬S.left.SameCycle d root ∧
    S.left (S.right d) = S.right (S.left d) ∧
    ¬(S.left * S.right).SameCycle d root

namespace CheckerboardColouring

variable {S}

/-- In a checkerboard colouring, the face colour at `S.left d` is the opposite of that at `d`. -/
theorem colour_at_next_vertex (C : S.CheckerboardColouring) (d : D) :
    C.faceColour (S.left d) = !(C.faceColour d) := by
  have read := C.colourAtFace (S.right d)
  change C.faceColour (S.left (S.right (S.right d))) = C.faceColour (S.right d) at read
  simpa only [C.pairInvolutive d, C.colourAcrossEdge] using read

/-- In a checkerboard colouring, the shore at `(S.left * S.right) d` is the opposite of that at
    `d`. -/
theorem shore_at_next_face (C : S.CheckerboardColouring) (d : D) :
    C.shore ((S.left * S.right) d) = !(C.shore d) := by
  rw [Equiv.Perm.mul_apply, C.shoreAtVertex, C.shoreAcrossEdge]

/-- The pairing of a checkerboard-coloured system has no fixed points. -/
theorem pair_fixed_point_free (C : S.CheckerboardColouring) (d : D) : S.right d ≠ d :=
  not_fixed_of_colour_flip C.shore C.shoreAcrossEdge d

private theorem eq_of_sameCycle [Finite D] (p : Perm D) (colour : D → Bool)
    (fixed : ∀ d, colour (p d) = colour d) {x y : D} (same : p.SameCycle x y) :
    colour y = colour x := by
  obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, fixed, ih]

/-- Darts at the same vertex have the same shore. -/
theorem sameShore_of_sameVertex [Finite D] (C : S.CheckerboardColouring) {x y : D}
    (same : S.left.SameCycle x y) : C.shore y = C.shore x :=
  eq_of_sameCycle S.left C.shore C.shoreAtVertex same

/-- Darts on the same face have the same colour. -/
theorem sameColour_of_sameFace [Finite D] (C : S.CheckerboardColouring) {x y : D}
    (same : (S.left * S.right).SameCycle x y) : C.faceColour y = C.faceColour x :=
  eq_of_sameCycle (S.left * S.right) C.faceColour C.colourAtFace same

/-- A dart and its mate lie at different vertices. -/
theorem mate_at_differentVertex [Finite D] (C : S.CheckerboardColouring) (d : D) :
    ¬S.left.SameCycle d (S.right d) := by
  intro same
  have read := C.sameShore_of_sameVertex same
  rw [C.shoreAcrossEdge] at read
  cases bit : C.shore d <;> simp [bit] at read

/-- In a checkerboard coloured system, a dart and its vertex successor lie on different faces. -/
theorem next_at_differentFace [Finite D] (C : S.CheckerboardColouring) (d : D) :
    ¬(S.left * S.right).SameCycle d (S.left d) := by
  intro same
  have read := C.sameColour_of_sameFace same
  rw [C.colour_at_next_vertex] at read
  cases bit : C.faceColour d <;> simp [bit] at read

/-- A leaf move has a two-dart face. -/
theorem leaf_twoDartFace (C : S.CheckerboardColouring) {root d : D}
    (leaf : S.LeafMove root d) : TwoDartCycle (S.left * S.right) d := by
  refine ⟨(not_fixed_of_colour_flip C.shore C.shore_at_next_face d).symm, rfl, ?_⟩
  change S.left (S.right (S.left (S.right d))) = d
  rw [leaf.2.2.1, C.pairInvolutive (S.left d), leaf.1.second_to_first]

/-- A connected planar checkerboard coloured system has a two-dart vertex or face cycle away from
    the root. -/
theorem exists_twoDartCycle_away [Fintype D] [DecidableEq D]
    (C : S.CheckerboardColouring) (root : D) (connected : S.componentCount = 1)
    (plane : S.planarEulerMeasure = 0) :
    (∃ d, TwoDartCycle S.left d ∧ ¬S.left.SameCycle d root) ∨
      (∃ d, TwoDartCycle (S.left * S.right) d ∧ ¬(S.left * S.right).SameCycle d root) := by
  apply exists_twoDartCycle_away_of_planar_counts S.left (S.left * S.right) root C.faceColour C.shore
    C.colour_at_next_vertex C.shore_at_next_face
  unfold planarEulerMeasure eulerPotential at plane
  rw [connected] at plane
  omega

end CheckerboardColouring

end SymPlGH.Source.PermutationSystem
