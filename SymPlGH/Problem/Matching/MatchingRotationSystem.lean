module

public import SymPlGH.Problem.Matching.MatchingIncidence
public import SymPlGH.Source.GeneratedComponents
public import SymPlGH.Source.BipartiteDegreeTwoCompression

/-!
# Rotation system of the graph encoded by a matching Holant code

The left row ports are the darts of the underlying graph. Each right row
pairs its two flags into one graph edge. This pairing is a fixed-point-free
involution even when the edge is a loop; parallel edges keep their
distinct right-row indices. The left row cyclic order is the vertex
rotation. Planarity transport from the bipartite subdivision remains a
separate theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Source
open scoped Classical

noncomputable section

/-- Exchange the two flags of each right edge row. -/
def edgeFlagFlip (code : RawCode) :
    Equiv.Perm (Fin code.right.length × Fin 2) :=
  Equiv.prodCongr (Equiv.refl (Fin code.right.length))
    (Equiv.swap 0 1)

/-- Flipping an edge flag keeps the row and swaps the two endpoint flags. -/
@[simp] theorem edgeFlagFlip_apply (code : RawCode)
    (row : Fin code.right.length) (flag : Fin 2) :
    edgeFlagFlip code (row, flag) =
      (row, Equiv.swap 0 1 flag) := rfl

/-- Flipping edge flags is an involution. -/
theorem edgeFlagFlip_involutive (code : RawCode) :
    Function.Involutive (edgeFlagFlip code) := by
  rintro ⟨row, flag⟩
  simp [edgeFlagFlip, Equiv.swap_apply_self]

/-- Flipping edge flags has no fixed points. -/
theorem edgeFlagFlip_fixedPointFree (code : RawCode)
    (position : Fin code.right.length × Fin 2) :
    edgeFlagFlip code position ≠ position := by
  rcases position with ⟨row, flag⟩
  intro hfixed
  have hflag : Equiv.swap 0 1 flag = flag :=
    congrArg Prod.snd hfixed
  fin_cases flag <;> simp at hflag

/-- Pair left darts through the two flags of their common right edge
row. The incidence equivalence transfers the elementary flag swap. -/
def graphEdgePairing {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Equiv.Perm (RowPort code.left) :=
  ((leftPortFlagEquiv degrees weights code hcode).trans
    (edgeFlagFlip code)).trans
      (leftPortFlagEquiv degrees weights code hcode).symm

/-- The edge pairing sends the left port with flag `flag` of a right row to the port of the same
    row with the other flag. -/
theorem graphEdgePairing_flag {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (leftPortFlagEquiv degrees weights code hcode)
      (graphEdgePairing degrees weights code hcode
        ((leftPortFlagEquiv degrees weights code hcode).symm
          (row, flag))) =
      (row, Equiv.swap 0 1 flag) := by
  simp [graphEdgePairing]

/-- The edge pairing is an involution. -/
theorem graphEdgePairing_involutive {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Function.Involutive
      (graphEdgePairing degrees weights code hcode) := by
  intro position
  let flag := leftPortFlagEquiv degrees weights code hcode position
  have hflip := edgeFlagFlip_involutive code flag
  change (leftPortFlagEquiv degrees weights code hcode).symm
    (edgeFlagFlip code
      ((leftPortFlagEquiv degrees weights code hcode)
        ((leftPortFlagEquiv degrees weights code hcode).symm
          (edgeFlagFlip code flag)))) = position
  rw [Equiv.apply_symm_apply, hflip]
  exact Equiv.symm_apply_apply _ _

/-- The edge pairing has no fixed points. -/
theorem graphEdgePairing_fixedPointFree {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.left) :
    graphEdgePairing degrees weights code hcode position ≠ position := by
  intro hfixed
  have hflag := congrArg
    (leftPortFlagEquiv degrees weights code hcode) hfixed
  have hbad : edgeFlagFlip code
      (leftPortFlagEquiv degrees weights code hcode position) =
        leftPortFlagEquiv degrees weights code hcode position := by
    simpa [graphEdgePairing] using hflag
  exact edgeFlagFlip_fixedPointFree code _ hbad

/-- The underlying graph's rotation and edge pairing as a finite
permutation system on left darts. -/
def graphRotationSystem {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem (RowPort code.left) where
  left := rotateRowPorts code.left
  right := graphEdgePairing degrees weights code hcode

/-- There are exactly two graph darts per right edge row. -/
theorem card_graphDarts {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Fintype.card (RowPort code.left) = 2 * code.right.length := by
  calc
    Fintype.card (RowPort code.left) =
        Fintype.card (Fin code.right.length × Fin 2) :=
      Fintype.card_congr (leftPortFlagEquiv degrees weights code hcode)
    _ = 2 * code.right.length := by simp [mul_comm]

/-- The two port positions of each right row are exchanged by its
cyclic rotation. This is the local combinatorial reason that suppressing
the right vertices turns them into graph edges. -/
theorem rightFlagPortEquiv_rotate {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    rotateRowPorts code.right
      (rightFlagPortEquiv degrees weights code hcode (row, flag)) =
    rightFlagPortEquiv degrees weights code hcode
      (row, Equiv.swap 0 1 flag) := by
  have hlen := rightRow_arity_two degrees weights code hcode row
  simp only [List.get_eq_getElem] at hlen
  fin_cases flag
  · simp [rightFlagPortEquiv, Equiv.sigmaEquivProdOfEquiv,
      Equiv.sigmaCongrRight, rotateRowPorts, finRotate_apply,
      Equiv.swap_apply_left, Fin.add_def, hlen]
    apply Fin.ext
    rfl
  · simp [rightFlagPortEquiv, Equiv.sigmaEquivProdOfEquiv,
      Equiv.sigmaCongrRight, rotateRowPorts, finRotate_apply,
      Equiv.swap_apply_right, Fin.add_def, hlen]
    apply Fin.ext
    rfl

/-- Crossing one bipartite incidence edge takes a left port to the
uniquely corresponding right port. -/
def portCross {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    RowPort code.left ≃ RowPort code.right :=
  (sidePortEquiv code.left hcode.2.2.1).trans
    (sidePortEquiv code.right hcode.2.2.2).symm

/-- The port crossing sends the left port of a row and flag to the right port of the same row and
    flag. -/
theorem portCross_flag {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    portCross degrees weights code hcode
      ((leftPortFlagEquiv degrees weights code hcode).symm
        (row, flag)) =
      rightFlagPortEquiv degrees weights code hcode
        (row, flag) := by
  simp [portCross, leftPortFlagEquiv]

/-- The graph edge involution is precisely the two-step trip from a
left port to its right degree-two vertex, around that vertex, and back. -/
theorem graphEdgePairing_eq_cross_rotate_cross {K : Type}
    [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.left) :
    graphEdgePairing degrees weights code hcode position =
      (portCross degrees weights code hcode).symm
        (rotateRowPorts code.right
          (portCross degrees weights code hcode position)) := by
  obtain ⟨⟨row, flag⟩, rfl⟩ :=
    (leftPortFlagEquiv degrees weights code hcode).symm.surjective position
  apply (portCross degrees weights code hcode).injective
  rw [portCross_flag, rightFlagPortEquiv_rotate,
    ← portCross_flag]
  simp [graphEdgePairing]

/-- The port presentation of the original bipartite map. -/
def bipartitePortSystem {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem (RowPort code.left ⊕ RowPort code.right) :=
  BipartiteDegreeTwo.system
    (portCross degrees weights code hcode)
    (rotateRowPorts code.left)
    (rotateRowPorts code.right)

/-- Suppressing the degree-two right rows gives the exact underlying
graph rotation and pairing, without an extra graph isomorphism. -/
theorem graphRotationSystem_eq_compressedSystem
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    graphRotationSystem degrees weights code hcode =
      BipartiteDegreeTwo.compressedSystem
        (portCross degrees weights code hcode)
        (rotateRowPorts code.left)
        (rotateRowPorts code.right) := by
  refine PermutationSystem.ext ?_ ?_
  · rfl
  apply Equiv.ext
  intro position
  exact graphEdgePairing_eq_cross_rotate_cross
    degrees weights code hcode position

/-- The bipartite subdivision and the underlying graph have the same
number of face cycles, including in disconnected or looped inputs. -/
theorem bipartiteFaceOrbitCount_eq_graph
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Permutation.orbitCount
        ((bipartitePortSystem degrees weights code hcode).left *
          (bipartitePortSystem degrees weights code hcode).right) =
      Permutation.orbitCount
        ((graphRotationSystem degrees weights code hcode).left *
          (graphRotationSystem degrees weights code hcode).right) := by
  rw [graphRotationSystem_eq_compressedSystem]
  exact BipartiteDegreeTwo.faceOrbitCount_eq
    (portCross degrees weights code hcode)
    (rotateRowPorts code.left)
    (rotateRowPorts code.right)

/-- Each weighted-edge row contributes one rotation orbit on the
right side of the bipartite subdivision. -/
theorem rightRowOrbitCount_eq_edgeRows
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Permutation.orbitCount (rotateRowPorts code.right) =
      code.right.length := by
  rw [orbitCount_rotateRowPorts]
  congr 1
  apply List.filter_eq_self.mpr
  intro row hmem
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hmem
  have hlen := rightRow_arity_two degrees weights code hcode index
  cases hports : (code.right.get index).ports with
  | nil =>
      simp only [List.get_eq_getElem] at hports
      simp [hports] at hlen
  | cons _ _ => simp

/-- The bipartite code has two incidence edges for every graph-edge
row, even when that graph edge is a loop. -/
theorem codeEdgeCount_eq_two_mul_edgeRows
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    code.edgeCount = 2 * code.right.length := by
  calc
    code.edgeCount = Fintype.card (RowPort code.left) := by
      simpa using
        (Fintype.card_congr
          (sidePortEquiv code.left hcode.2.2.1)).symm
    _ = 2 * code.right.length :=
      card_graphDarts degrees weights code hcode

/-- Subdivision and suppression have the same edge-containing
components. -/
theorem bipartiteComponentCount_eq_graph
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (bipartitePortSystem degrees weights code hcode).componentCount =
      (graphRotationSystem degrees weights code hcode).componentCount := by
  rw [graphRotationSystem_eq_compressedSystem]
  exact BipartiteDegreeTwo.componentCount_eq
    (portCross degrees weights code hcode)
    (rotateRowPorts code.left)
    (rotateRowPorts code.right)

/-- The full componentwise Euler equation survives suppression of all
degree-two right rows. This remains valid for disconnected codes,
isolated zero-port left rows, loops, and parallel edges. -/
theorem bipartiteEuler_iff_graphEuler
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (Permutation.orbitCount
          (bipartitePortSystem degrees weights code hcode).left : ℤ) -
        (code.edgeCount : ℤ) +
        (Permutation.orbitCount
          ((bipartitePortSystem degrees weights code hcode).left *
            (bipartitePortSystem degrees weights code hcode).right) : ℤ) =
      2 * ((bipartitePortSystem degrees weights code hcode).componentCount : ℤ)
      ↔
    (Permutation.orbitCount
          (graphRotationSystem degrees weights code hcode).left : ℤ) -
        (code.right.length : ℤ) +
        (Permutation.orbitCount
          ((graphRotationSystem degrees weights code hcode).left *
            (graphRotationSystem degrees weights code hcode).right) : ℤ) =
      2 * ((graphRotationSystem degrees weights code hcode).componentCount : ℤ) := by
  have hvertex :
      Permutation.orbitCount
          (bipartitePortSystem degrees weights code hcode).left =
        Permutation.orbitCount
          (graphRotationSystem degrees weights code hcode).left +
          code.right.length := by
    change Permutation.orbitCount
        (Equiv.Perm.sumCongr
          (rotateRowPorts code.left) (rotateRowPorts code.right)) = _
    rw [Permutation.orbitCount_sumCongr,
      rightRowOrbitCount_eq_edgeRows degrees weights code hcode]
    rfl
  have hedgeInt : (code.edgeCount : ℤ) =
      2 * (code.right.length : ℤ) := by
    exact_mod_cast
      codeEdgeCount_eq_two_mul_edgeRows degrees weights code hcode
  rw [hvertex, hedgeInt,
    bipartiteFaceOrbitCount_eq_graph degrees weights code hcode,
    bipartiteComponentCount_eq_graph degrees weights code hcode]
  push_cast
  constructor <;> intro h <;> omega

end
end SymPlGH.Problem.Matching
