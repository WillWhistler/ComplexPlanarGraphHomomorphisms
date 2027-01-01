module

public import SymPlGH.Source.BipartiteDegreeTwoCompression
public import SymPlGH.Source.Map.MapModTwoEdgeDimension
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import Mathlib.Tactic

/-!
# Euler transport for binary incidence subdivision

Each dart of a well-formed source map becomes one incidence edge. The
original vertex rotation sits on the left, and the source edge involution
becomes a two-port vertex rotation on the right. This module proves the
all-component Euler equation of that binary subdivision, including loops,
parallel edges, and the empty map. Its concrete LR row numbering is supplied
by the signed-NAND incidence compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Statement

noncomputable section

/-- The finite bipartite rotation system obtained by subdividing each edge
of a well-formed source map at a binary right vertex. -/
def binaryLRSubdivisionSystem
    (code : MapCode) (hwell : code.WellFormed) :
    PermutationSystem
      (Fin code.dartCount ⊕ Fin code.dartCount) :=
  BipartiteDegreeTwo.system
    (Equiv.refl (Fin code.dartCount))
    (code.rotationPermutation hwell)
    (code.pairingPermutation hwell)

/-- Suppression of the binary right vertices recovers the source map's
two permutation generators exactly. -/
theorem binaryLRSubdivisionSystem_compressed
    (code : MapCode) (hwell : code.WellFormed) :
    BipartiteDegreeTwo.compressedSystem
      (Equiv.refl (Fin code.dartCount))
      (code.rotationPermutation hwell)
      (code.pairingPermutation hwell) =
        code.componentPermutationSystem hwell := by
  rfl

/-- Binary subdivision preserves the number of edge-containing components. -/
theorem binaryLRSubdivisionSystem_componentCount
    (code : MapCode) (hwell : code.WellFormed) :
    (binaryLRSubdivisionSystem code hwell).componentCount =
      code.componentCount := by
  rw [binaryLRSubdivisionSystem,
    BipartiteDegreeTwo.componentCount_eq,
    binaryLRSubdivisionSystem_compressed,
    code.componentPermutationSystem_componentCount hwell]

/-- Binary subdivision preserves the face-orbit count. -/
theorem binaryLRSubdivisionSystem_faceCount
    (code : MapCode) (hwell : code.WellFormed) :
    orbitCount
        ((binaryLRSubdivisionSystem code hwell).left *
          (binaryLRSubdivisionSystem code hwell).right) =
      code.faceCount := by
  rw [binaryLRSubdivisionSystem,
    BipartiteDegreeTwo.faceOrbitCount_eq,
    binaryLRSubdivisionSystem_compressed,
    code.faceCount_eq_orbitCount hwell]
  rfl

/-- Its vertex orbits are the source's nonempty vertices plus one new
two-port vertex per source edge. -/
theorem binaryLRSubdivisionSystem_vertexCount
    (code : MapCode) (hwell : code.WellFormed) :
    orbitCount (binaryLRSubdivisionSystem code hwell).left =
      code.vertexCount + code.edgeCount := by
  rw [binaryLRSubdivisionSystem, BipartiteDegreeTwo.system,
    orbitCount_sumCongr,
    ← code.vertexCount_eq_orbitCount hwell]
  have hpairs := code.two_mul_pairingOrbitCount_eq_dartCount hwell
  have hedge : orbitCount (code.pairingPermutation hwell) =
      code.edgeCount := by
    change orbitCount (code.pairingPermutation hwell) =
      code.dartCount / 2
    omega
  rw [hedge]

/-- There is one bipartite incidence edge for every source dart. -/
theorem binaryLRSubdivisionSystem_incidenceEdgeCount
    (code : MapCode) (hwell : code.WellFormed) :
    Fintype.card (Fin code.dartCount) =
      2 * code.edgeCount := by
  have hpairs := code.two_mul_pairingOrbitCount_eq_dartCount hwell
  have hedge : orbitCount (code.pairingPermutation hwell) =
      code.edgeCount := by
    change orbitCount (code.pairingPermutation hwell) =
      code.dartCount / 2
    omega
  rw [Fintype.card_fin, ← hedge]
  omega

/-- The binary incidence subdivision satisfies the all-component planar
Euler equation whenever the compressed source map is planar. Isolated source
vertices are absent from both maps and cause no correction. -/
theorem binaryLRSubdivisionSystem_planarEuler
    (code : MapCode) (hplane : code.IsPlanar) :
    (orbitCount (binaryLRSubdivisionSystem code hplane.1).left : ℤ) -
      (Fintype.card (Fin code.dartCount) : ℤ) +
      (orbitCount
        ((binaryLRSubdivisionSystem code hplane.1).left *
          (binaryLRSubdivisionSystem code hplane.1).right) : ℤ) =
        2 * ((binaryLRSubdivisionSystem code hplane.1).componentCount : ℤ) := by
  have hvertex := binaryLRSubdivisionSystem_vertexCount code hplane.1
  have hface := binaryLRSubdivisionSystem_faceCount code hplane.1
  have hcomponent := binaryLRSubdivisionSystem_componentCount code hplane.1
  have hincidence := binaryLRSubdivisionSystem_incidenceEdgeCount code hplane.1
  have heuler := hplane.2
  change code.eulerCharacteristic =
    2 * (code.componentCount : ℤ) at heuler
  unfold MapCode.eulerCharacteristic at heuler
  omega

/-- A numbered bipartite RawCode whose rotation and pairing are exactly
the binary subdivision system inherits planar componentwise Euler. This
adapter isolates the remaining concrete LR row-port identification. -/
theorem rawCode_isPlanar_of_binaryLRSubdivisionIsomorphism
    (raw : RawCode) (rotation : Equiv.Perm (Dart raw))
    (source : MapCode) (hsource : source.IsPlanar)
    (hiso : PermutationSystem.Isomorphism
      (rawPermutationSystem raw rotation)
      (binaryLRSubdivisionSystem source hsource.1))
    (hedges : raw.edgeCount = source.dartCount) :
    (toMapCode raw rotation).IsPlanar := by
  let target := toMapCode raw rotation
  have hwell : target.WellFormed := toMapCode_wellFormed raw rotation
  have hrawIso := rawSystemMapIsomorphism raw rotation
  have hvertex : target.vertexCount =
      orbitCount (rawPermutationSystem raw rotation).left := by
    rw [target.vertexCount_eq_orbitCount hwell]
    exact (orbitCount_conj_equiv hrawIso.pointEquiv
      hrawIso.left_commutes).symm
  have hface : target.faceCount =
      orbitCount ((rawPermutationSystem raw rotation).left *
        (rawPermutationSystem raw rotation).right) := by
    rw [target.faceCount_eq_orbitCount hwell]
    exact (orbitCount_conj_equiv hrawIso.pointEquiv
      hrawIso.product_commutes).symm
  have hcomponent : target.componentCount =
      (rawPermutationSystem raw rotation).componentCount := by
    exact (hrawIso.componentCount_eq.trans
      (target.componentPermutationSystem_componentCount hwell)).symm
  have hvertex' := orbitCount_conj_equiv hiso.pointEquiv
    hiso.left_commutes
  have hface' := orbitCount_conj_equiv hiso.pointEquiv
    hiso.product_commutes
  have hcomponent' := hiso.componentCount_eq
  have hbase := binaryLRSubdivisionSystem_planarEuler source hsource
  simp only [Fintype.card_fin] at hbase
  have hedgeCount : target.edgeCount = source.dartCount := by
    rw [toMapCode_edgeCount]
    exact hedges
  refine ⟨hwell, ?_⟩
  change target.eulerCharacteristic =
    2 * (target.componentCount : ℤ)
  unfold MapCode.eulerCharacteristic
  omega

/-- A carrier for the numbered incidence map. Its rows are deliberately
empty: only the dart count is used here. The complete ordered rows are
identified with this map by the signed-NAND compiler. -/
def binaryLRSubdivisionCarrier (source : MapCode) : RawCode where
  edgeCount := source.dartCount
  left := []
  right := []

/-- An incidence dart records the source dart and which shore it occupies. -/
def binaryLRSubdivisionDartEquiv (source : MapCode) :
    Dart (binaryLRSubdivisionCarrier source) ≃
      (Fin source.dartCount ⊕ Fin source.dartCount) where
  toFun
    | (edge, false) => .inl edge
    | (edge, true) => .inr edge
  invFun
    | .inl edge => (edge, false)
    | .inr edge => (edge, true)
  left_inv := by rintro ⟨edge, side⟩; cases side <;> rfl
  right_inv := by rintro (edge | edge) <;> rfl

/-- The exact binary incidence rotation: source vertex rotation on
false-side darts and the source edge flip on true-side darts. -/
noncomputable def binaryLRSubdivisionRotation
    (source : MapCode) (hwell : source.WellFormed) :
    Equiv.Perm (Dart (binaryLRSubdivisionCarrier source)) :=
  transportPerm (binaryLRSubdivisionDartEquiv source).symm
    (binaryLRSubdivisionSystem source hwell).left

/-- A numbered map with even darts at source-vertex ports and odd darts at
binary right ports. This is the numeric table the exact LR RawCode must
produce after its rows are identified. -/
noncomputable def binaryLRSubdivisionNumericMap
    (source : MapCode) (hwell : source.WellFormed) : MapCode :=
  toMapCode (binaryLRSubdivisionCarrier source)
    (binaryLRSubdivisionRotation source hwell)

private noncomputable def binaryLRSubdivisionCarrierIso
    (source : MapCode) (hwell : source.WellFormed) :
    PermutationSystem.Isomorphism
      (rawPermutationSystem (binaryLRSubdivisionCarrier source)
        (binaryLRSubdivisionRotation source hwell))
      (binaryLRSubdivisionSystem source hwell) where
  pointEquiv := binaryLRSubdivisionDartEquiv source
  left_commutes := by
    intro point
    simp [rawPermutationSystem, binaryLRSubdivisionRotation,
      transportPerm]
  right_commutes := by
    rintro ⟨edge, side⟩
    cases side <;>
      simp [rawPermutationSystem, flipPerm, flipDart,
        binaryLRSubdivisionSystem, BipartiteDegreeTwo.system,
        BipartiteDegreeTwo.crossPairing,
        binaryLRSubdivisionDartEquiv, Sum.swap] <;>
      rfl

/-- The direct numbered binary incidence map is planar whenever the
underlying source rotation map is planar. -/
theorem binaryLRSubdivisionNumericMap_isPlanar
    (source : MapCode) (hplane : source.IsPlanar) :
    (binaryLRSubdivisionNumericMap source hplane.1).IsPlanar := by
  exact rawCode_isPlanar_of_binaryLRSubdivisionIsomorphism
    (binaryLRSubdivisionCarrier source)
    (binaryLRSubdivisionRotation source hplane.1)
    source hplane
    (binaryLRSubdivisionCarrierIso source hplane.1)
    rfl

/-- Exact left-shore successor, written with the source dart index. -/
theorem binaryLRSubdivisionNumericMap_leftSuccessor
    (source : MapCode) (hwell : source.WellFormed)
    (edge : Fin source.dartCount) :
    (binaryLRSubdivisionNumericMap source hwell).rotation
        (dartEquiv (binaryLRSubdivisionCarrier source) (edge, false)) =
      dartEquiv (binaryLRSubdivisionCarrier source)
        (source.rotationPermutation hwell edge, false) := by
  simp [binaryLRSubdivisionNumericMap,
    binaryLRSubdivisionRotation, transportPerm,
    binaryLRSubdivisionSystem,
    BipartiteDegreeTwo.system,
    binaryLRSubdivisionDartEquiv]

/-- Exact right-shore successor: the two binary constraint ports swap. -/
theorem binaryLRSubdivisionNumericMap_rightSuccessor
    (source : MapCode) (hwell : source.WellFormed)
    (edge : Fin source.dartCount) :
    (binaryLRSubdivisionNumericMap source hwell).rotation
        (dartEquiv (binaryLRSubdivisionCarrier source) (edge, true)) =
      dartEquiv (binaryLRSubdivisionCarrier source)
        (source.pairingPermutation hwell edge, true) := by
  simp [binaryLRSubdivisionNumericMap,
    binaryLRSubdivisionRotation, transportPerm,
    binaryLRSubdivisionSystem,
    BipartiteDegreeTwo.system,
    binaryLRSubdivisionDartEquiv]

/-- Even numbered darts are the original variable-side binary scope
ports. -/
def binaryLRSubdivisionEvenDart
    (source : MapCode) (edge : Fin source.dartCount) :
    Fin (source.dartCount * 2) :=
  dartEquiv (binaryLRSubdivisionCarrier source) (edge, false)

/-- Odd numbered darts are the corresponding binary constraint ports. -/
def binaryLRSubdivisionOddDart
    (source : MapCode) (edge : Fin source.dartCount) :
    Fin (source.dartCount * 2) :=
  dartEquiv (binaryLRSubdivisionCarrier source) (edge, true)

/-- The even dart of edge `e` in the subdivision has index `2 e`. -/
@[simp] theorem binaryLRSubdivisionEvenDart_val
    (source : MapCode) (edge : Fin source.dartCount) :
    (binaryLRSubdivisionEvenDart source edge).val = 2 * edge.val := by
  simp [binaryLRSubdivisionEvenDart, dartEquiv_rank, dartRank]

/-- The odd dart of edge `e` in the subdivision has index `2 e + 1`. -/
@[simp] theorem binaryLRSubdivisionOddDart_val
    (source : MapCode) (edge : Fin source.dartCount) :
    (binaryLRSubdivisionOddDart source edge).val = 2 * edge.val + 1 := by
  simp [binaryLRSubdivisionOddDart, dartEquiv_rank, dartRank]

/-- The numbered left successor is the source LR vertex successor. -/
theorem binaryLRSubdivisionNumericMap_evenRotation
    (source : MapCode) (hwell : source.WellFormed)
    (edge : Fin source.dartCount) :
    (binaryLRSubdivisionNumericMap source hwell).rotation
      (binaryLRSubdivisionEvenDart source edge) =
        binaryLRSubdivisionEvenDart source
          (source.rotationPermutation hwell edge) :=
  binaryLRSubdivisionNumericMap_leftSuccessor source hwell edge

/-- The numbered right successor pairs the two ports of each original
edge occurrence. -/
theorem binaryLRSubdivisionNumericMap_oddRotation
    (source : MapCode) (hwell : source.WellFormed)
    (edge : Fin source.dartCount) :
    (binaryLRSubdivisionNumericMap source hwell).rotation
      (binaryLRSubdivisionOddDart source edge) =
        binaryLRSubdivisionOddDart source
          (source.pairingPermutation hwell edge) :=
  binaryLRSubdivisionNumericMap_rightSuccessor source hwell edge

end
end SymPlGH.Bridge
