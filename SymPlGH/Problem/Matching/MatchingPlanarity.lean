module

public import SymPlGH.Problem.Matching.MatchingRotationSystem
public import SymPlGH.Source.Map.MapGeneratedComponents

/-!
# Planarity of the graph underlying a matching Holant input

The port permutation system of the bipartite matching code is the same
finite combinatorial map as the statement's canonical input map, after
renumbering darts. Combined with degree-two suppression, this transports
the actual `RawCode.IsPlane` certificate to the underlying graph rotation
system. Isolated zero-port vertices are omitted from both Euler equations.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Source
open scoped Classical

noncomputable section

/-- The same edge label is carried by a left port and its corresponding
right port. -/
theorem edgeAt_portCross {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.left) :
    edgeAt code.right
      (portCross degrees weights code hcode position) =
    edgeAt code.left position := by
  have h := (sidePortEquiv code.right hcode.2.2.2).apply_symm_apply
    ((sidePortEquiv code.left hcode.2.2.1) position)
  exact h

/-- The port crossing identifies each right port with the left port carrying the same edge label. -/
theorem edgeAt_portCross_symm {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.right) :
    edgeAt code.left
      ((portCross degrees weights code hcode).symm position) =
    edgeAt code.right position := by
  have h := edgeAt_portCross degrees weights code hcode
    ((portCross degrees weights code hcode).symm position)
  simpa using h.symm

/-- Relabel the left/right port table by the statement's numbered
darts. -/
def portDartFinEquiv {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (RowPort code.left ⊕ RowPort code.right) ≃
      Fin (code.edgeCount * 2) :=
  (portsDartEquiv code hcode.2.2.1 hcode.2.2.2).trans
    (dartEquiv code)

/-- Incidence crossing on the port table is the statement's dart flip. -/
theorem portDartFinEquiv_pairing
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.left ⊕ RowPort code.right) :
    portDartFinEquiv degrees weights code hcode
      ((bipartitePortSystem degrees weights code hcode).right position) =
    (toMapCode code
      (canonicalRotation code hcode.2.2.1 hcode.2.2.2)).pairing
      (portDartFinEquiv degrees weights code hcode position) := by
  cases position with
  | inl position =>
      simp [portDartFinEquiv, bipartitePortSystem,
        BipartiteDegreeTwo.system,
        BipartiteDegreeTwo.crossPairing,
        edgeAt_portCross degrees weights code hcode position,
        flipDart]
  | inr position =>
      simp [portDartFinEquiv, bipartitePortSystem,
        BipartiteDegreeTwo.system,
        BipartiteDegreeTwo.crossPairing,
        edgeAt_portCross_symm degrees weights code hcode position,
        flipDart]

/-- Simultaneous relabelling identifies the bipartite port system with
the canonical statement map's rotation and pairing. -/
def bipartitePortMapIsomorphism
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem.Isomorphism
      (bipartitePortSystem degrees weights code hcode)
      (MapCode.componentPermutationSystem
        (toMapCode code
          (canonicalRotation code hcode.2.2.1 hcode.2.2.2))
        (toMapCode_wellFormed code
          (canonicalRotation code hcode.2.2.1 hcode.2.2.2))) where
  pointEquiv := portDartFinEquiv degrees weights code hcode
  left_commutes := by
    intro position
    have hrotation := portsDartEquiv_intertwines code
      (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
      (canonicalRotation_matches code hcode.2.2.1 hcode.2.2.2)
      hcode.2.2.1 hcode.2.2.2 position
    change dartEquiv code
        (portsDartEquiv code hcode.2.2.1 hcode.2.2.2
          (Equiv.Perm.sumCongr (rotateRowPorts code.left)
            (rotateRowPorts code.right) position)) =
      (toMapCode code
        (canonicalRotation code hcode.2.2.1 hcode.2.2.2)).rotation
        (dartEquiv code
          (portsDartEquiv code hcode.2.2.1 hcode.2.2.2 position))
    rw [toMapCode_rotation_dart]
    exact congrArg (dartEquiv code) hrotation
  right_commutes :=
    portDartFinEquiv_pairing degrees weights code hcode

/-- The canonical statement map and port map have the same vertex
orbit count. -/
theorem canonicalMap_vertexCount_eq_portOrbitCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (toMapCode code
      (canonicalRotation code hcode.2.2.1 hcode.2.2.2)).vertexCount =
      Permutation.orbitCount
        (bipartitePortSystem degrees weights code hcode).left := by
  let map := toMapCode code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let hmap := toMapCode_wellFormed code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let iso := bipartitePortMapIsomorphism
    degrees weights code hcode
  rw [MapCode.vertexCount_eq_orbitCount map hmap]
  exact (Permutation.orbitCount_conj_equiv
    iso.pointEquiv iso.left_commutes).symm

/-- The canonical statement map and port map have the same face
orbit count. -/
theorem canonicalMap_faceCount_eq_portOrbitCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (toMapCode code
      (canonicalRotation code hcode.2.2.1 hcode.2.2.2)).faceCount =
      Permutation.orbitCount
        ((bipartitePortSystem degrees weights code hcode).left *
          (bipartitePortSystem degrees weights code hcode).right) := by
  let map := toMapCode code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let hmap := toMapCode_wellFormed code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let iso := bipartitePortMapIsomorphism
    degrees weights code hcode
  have hface (position : RowPort code.left ⊕ RowPort code.right) :
      iso.pointEquiv
        (((bipartitePortSystem degrees weights code hcode).left *
          (bipartitePortSystem degrees weights code hcode).right)
            position) =
        map.facePermutation hmap (iso.pointEquiv position) := by
    change iso.pointEquiv
        ((bipartitePortSystem degrees weights code hcode).left
          ((bipartitePortSystem degrees weights code hcode).right
            position)) =
      (map.componentPermutationSystem hmap).left
        ((map.componentPermutationSystem hmap).right
          (iso.pointEquiv position))
    rw [iso.left_commutes, iso.right_commutes]
  rw [MapCode.faceCount_eq_orbitCount map hmap]
  exact (Permutation.orbitCount_conj_equiv
    iso.pointEquiv hface).symm

/-- The canonical statement map and port map have the same
edge-containing component count. -/
theorem canonicalMap_componentCount_eq_portComponentCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (toMapCode code
      (canonicalRotation code hcode.2.2.1 hcode.2.2.2)).componentCount =
      (bipartitePortSystem degrees weights code hcode).componentCount := by
  let map := toMapCode code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let hmap := toMapCode_wellFormed code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  let iso := bipartitePortMapIsomorphism
    degrees weights code hcode
  exact (iso.componentCount_eq.trans
    (map.componentPermutationSystem_componentCount hmap)).symm

/-- The actual statement's plane certificate is equivalent to the
componentwise Euler equation of the underlying graph rotation system.
This is the planar input of a Kasteleyn orientation
construction. -/
theorem isPlane_iff_graphEuler
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    code.IsPlane ↔
      (Permutation.orbitCount
          (graphRotationSystem degrees weights code hcode).left : ℤ) -
        (code.right.length : ℤ) +
        (Permutation.orbitCount
          ((graphRotationSystem degrees weights code hcode).left *
            (graphRotationSystem degrees weights code hcode).right) : ℤ) =
      2 * ((graphRotationSystem degrees weights code hcode).componentCount : ℤ) := by
  let map := toMapCode code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  have hvertex := canonicalMap_vertexCount_eq_portOrbitCount
    degrees weights code hcode
  have hface := canonicalMap_faceCount_eq_portOrbitCount
    degrees weights code hcode
  have hcomponent := canonicalMap_componentCount_eq_portComponentCount
    degrees weights code hcode
  have hedge := toMapCode_edgeCount code
    (canonicalRotation code hcode.2.2.1 hcode.2.2.2)
  rw [isPlane_iff_canonicalMapIsPlanar_of_wellFormed
    (palette degrees weights) code hcode]
  have hmap : map.IsPlanar ↔
      (Permutation.orbitCount
          (bipartitePortSystem degrees weights code hcode).left : ℤ) -
        (code.edgeCount : ℤ) +
        (Permutation.orbitCount
          ((bipartitePortSystem degrees weights code hcode).left *
            (bipartitePortSystem degrees weights code hcode).right) : ℤ) =
      2 * ((bipartitePortSystem degrees weights code hcode).componentCount : ℤ) := by
    constructor
    · intro hplane
      change map.WellFormed ∧
        map.eulerCharacteristic =
          2 * (map.componentCount : ℤ) - 2 * (0 : ℤ) at hplane
      rcases hplane with ⟨_, heuler⟩
      unfold MapCode.eulerCharacteristic at heuler
      rw [hvertex, hface, hcomponent, hedge] at heuler
      omega
    · intro heuler
      change map.WellFormed ∧
        map.eulerCharacteristic =
          2 * (map.componentCount : ℤ) - 2 * (0 : ℤ)
      refine ⟨toMapCode_wellFormed code
        (canonicalRotation code hcode.2.2.1 hcode.2.2.2), ?_⟩
      unfold MapCode.eulerCharacteristic
      rw [hvertex, hface, hcomponent, hedge]
      omega
  exact hmap.trans
    (bipartiteEuler_iff_graphEuler degrees weights code hcode)

/-- Number the two darts of graph edge row `i` by `(i, 0)` and `(i, 1)`.
The left port equivalence supplies their incident vertices and local
rotation positions. -/
def graphDartFinEquiv
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    RowPort code.left ≃ Fin (code.right.length * 2) :=
  (leftPortFlagEquiv degrees weights code hcode).trans
    finProdFinEquiv

/-- A numbered combinatorial map of the graph whose weighted edges are
the right rows of the matching Holant input. -/
def graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    MapCode where
  dartCount := code.right.length * 2
  rotation := transportPerm
    (graphDartFinEquiv degrees weights code hcode)
    (graphRotationSystem degrees weights code hcode).left
  pairing := transportPerm
    (graphDartFinEquiv degrees weights code hcode)
    (graphRotationSystem degrees weights code hcode).right

/-- Its numeric edge count is exactly the number of weighted-edge
rows. -/
theorem graphMap_edgeCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (graphMap degrees weights code hcode).edgeCount =
      code.right.length := by
  simp [graphMap, MapCode.edgeCount]

/-- The graph map pairs exactly the two numbered darts of each right
weighted-edge row. -/
theorem graphMap_pairing_flag
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (graphMap degrees weights code hcode).pairing
      (finProdFinEquiv (row, flag)) =
    finProdFinEquiv (row, Equiv.swap 0 1 flag) := by
  simp [graphMap, graphDartFinEquiv, transportPerm,
    graphRotationSystem, graphEdgePairing]

/-- The graph pairing remains a fixed-point-free involution after
numbering. In particular, loop edges still pair two distinct darts. -/
theorem graphMap_wellFormed
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (graphMap degrees weights code hcode).WellFormed := by
  let E := graphDartFinEquiv degrees weights code hcode
  let R := graphEdgePairing degrees weights code hcode
  refine ⟨(transportPerm E
    (graphRotationSystem degrees weights code hcode).left).bijective,
    ?_, ?_⟩
  · intro dart
    change E (R (E.symm (E (R (E.symm dart))))) = dart
    rw [E.symm_apply_apply,
      graphEdgePairing_involutive degrees weights code hcode]
    exact E.apply_symm_apply dart
  · intro dart hfixed
    have h : R (E.symm dart) = E.symm dart := by
      apply E.injective
      change E (R (E.symm dart)) = dart at hfixed
      exact hfixed.trans (E.apply_symm_apply dart).symm
    exact graphEdgePairing_fixedPointFree
      degrees weights code hcode _ h

/-- Renumbering gives an isomorphism from the port graph to its
executable `MapCode` representation. -/
def graphMapIsomorphism
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem.Isomorphism
      (graphRotationSystem degrees weights code hcode)
      ((graphMap degrees weights code hcode).componentPermutationSystem
        (graphMap_wellFormed degrees weights code hcode)) where
  pointEquiv := graphDartFinEquiv degrees weights code hcode
  left_commutes := by
    intro position
    let E := graphDartFinEquiv degrees weights code hcode
    change E ((graphRotationSystem degrees weights code hcode).left position) =
      E ((graphRotationSystem degrees weights code hcode).left
        (E.symm (E position)))
    rw [E.symm_apply_apply]
  right_commutes := by
    intro position
    let E := graphDartFinEquiv degrees weights code hcode
    change E ((graphRotationSystem degrees weights code hcode).right position) =
      E ((graphRotationSystem degrees weights code hcode).right
        (E.symm (E position)))
    rw [E.symm_apply_apply]

/-- The vertices of the graph map are the orbits of the left permutation of the rotation system. -/
theorem graphMap_vertexCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (graphMap degrees weights code hcode).vertexCount =
      Permutation.orbitCount
        (graphRotationSystem degrees weights code hcode).left := by
  let map := graphMap degrees weights code hcode
  let hmap := graphMap_wellFormed degrees weights code hcode
  let iso := graphMapIsomorphism degrees weights code hcode
  rw [MapCode.vertexCount_eq_orbitCount map hmap]
  exact (Permutation.orbitCount_conj_equiv
    iso.pointEquiv iso.left_commutes).symm

/-- The faces of the graph map are the orbits of the product of the left and right permutations of
    the rotation system. -/
theorem graphMap_faceCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (graphMap degrees weights code hcode).faceCount =
      Permutation.orbitCount
        ((graphRotationSystem degrees weights code hcode).left *
          (graphRotationSystem degrees weights code hcode).right) := by
  let map := graphMap degrees weights code hcode
  let hmap := graphMap_wellFormed degrees weights code hcode
  let iso := graphMapIsomorphism degrees weights code hcode
  have hface (position : RowPort code.left) :
      iso.pointEquiv
        (((graphRotationSystem degrees weights code hcode).left *
          (graphRotationSystem degrees weights code hcode).right)
            position) =
        map.facePermutation hmap (iso.pointEquiv position) := by
    change iso.pointEquiv
        ((graphRotationSystem degrees weights code hcode).left
          ((graphRotationSystem degrees weights code hcode).right
            position)) =
      (map.componentPermutationSystem hmap).left
        ((map.componentPermutationSystem hmap).right
          (iso.pointEquiv position))
    rw [iso.left_commutes, iso.right_commutes]
  rw [MapCode.faceCount_eq_orbitCount map hmap]
  exact (Permutation.orbitCount_conj_equiv
    iso.pointEquiv hface).symm

/-- The graph map has as many components as the graph rotation system. -/
theorem graphMap_componentCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (graphMap degrees weights code hcode).componentCount =
      (graphRotationSystem degrees weights code hcode).componentCount := by
  let map := graphMap degrees weights code hcode
  let hmap := graphMap_wellFormed degrees weights code hcode
  let iso := graphMapIsomorphism degrees weights code hcode
  exact (iso.componentCount_eq.trans
    (map.componentPermutationSystem_componentCount hmap)).symm

/-- The numbered graph map is componentwise planar exactly when the
original matching Holant code carries the statement's planarity
certificate. Its dart numbers are grouped by right edge row, so it is
ready for an orientation algorithm indexed by graph edges. -/
theorem isPlane_iff_graphMapIsPlanar
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    code.IsPlane ↔
      (graphMap degrees weights code hcode).IsPlanar := by
  let map := graphMap degrees weights code hcode
  rw [isPlane_iff_graphEuler degrees weights code hcode]
  have hvertex := graphMap_vertexCount degrees weights code hcode
  have hface := graphMap_faceCount degrees weights code hcode
  have hcomponent := graphMap_componentCount degrees weights code hcode
  have hedge := graphMap_edgeCount degrees weights code hcode
  constructor
  · intro heuler
    change map.WellFormed ∧
      map.eulerCharacteristic =
        2 * (map.componentCount : ℤ) - 2 * (0 : ℤ)
    refine ⟨graphMap_wellFormed degrees weights code hcode, ?_⟩
    unfold MapCode.eulerCharacteristic
    rw [hvertex, hface, hcomponent, hedge]
    omega
  · intro hplane
    change map.WellFormed ∧
      map.eulerCharacteristic =
        2 * (map.componentCount : ℤ) - 2 * (0 : ℤ) at hplane
    rcases hplane with ⟨_, heuler⟩
    unfold MapCode.eulerCharacteristic at heuler
    rw [hvertex, hface, hcomponent, hedge] at heuler
    omega

end
end SymPlGH.Problem.Matching
