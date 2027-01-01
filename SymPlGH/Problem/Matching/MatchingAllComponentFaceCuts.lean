module

public import SymPlGH.Problem.Matching.MatchingOddFaceOrientation
public import SymPlGH.Algorithm.Pfaffian.FaceCutRegion
public import SymPlGH.Algorithm.Pfaffian.PerfectSelectionCycleParity
public import SymPlGH.Algorithm.Pfaffian.FaceCutComponentRegion

/-!
# Face cuts for arbitrary planar matching inputs

The extracted row/flag map is componentwise planar whenever the
original matching Holant code is planar. The disconnected cycle-cut
theorem then produces a face region for every even-incidence set of
labelled rows, without a root row or a connectedness assumption.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- The exact componentwise Euler equation of the actual row/flag
system, including an empty graph. -/
theorem rowGraphSystem_componentEuler_of_planar
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hplanar : code.IsPlane) :
    Fintype.card
        (OrbitQuotient (rowGraphSystem degrees weights code hcode).left) +
      Fintype.card (FaceOrbit (rowGraphSystem degrees weights code hcode)) =
        Fintype.card (Fin code.right.length) +
          2 * Fintype.card
            (rowGraphSystem degrees weights code hcode).ComponentQuotient := by
  let rows := rowGraphSystem degrees weights code hcode
  let graph := graphRotationSystem degrees weights code hcode
  let iso := rowGraphSystemIsomorphism degrees weights code hcode
  let map := graphMap degrees weights code hcode
  have hvertex : Fintype.card (OrbitQuotient rows.left) =
      map.vertexCount := by
    calc
      Fintype.card (OrbitQuotient rows.left) =
          Nat.card (OrbitQuotient rows.left) :=
        Nat.card_eq_fintype_card.symm
      _ = orbitCount rows.left := card_orbitQuotient _
      _ = orbitCount graph.left :=
        (orbitCount_conj_equiv iso.pointEquiv iso.left_commutes).symm
      _ = map.vertexCount :=
        (graphMap_vertexCount degrees weights code hcode).symm
  have hface : Fintype.card (FaceOrbit rows) = map.faceCount :=
    rowGraphSystem_faceCount degrees weights code hcode
  have hcomponent :
      Fintype.card rows.ComponentQuotient = map.componentCount := by
    calc
      Fintype.card rows.ComponentQuotient =
          Nat.card rows.ComponentQuotient :=
        Nat.card_eq_fintype_card.symm
      _ = rows.componentCount := rfl
      _ = graph.componentCount := iso.componentCount_eq.symm
      _ = map.componentCount :=
        (graphMap_componentCount degrees weights code hcode).symm
  have hedge : map.edgeCount = code.right.length :=
    graphMap_edgeCount degrees weights code hcode
  have heuler : (map.vertexCount : ℤ) +
      (map.faceCount : ℤ) - (map.edgeCount : ℤ) =
        2 * (map.componentCount : ℤ) := by
    have hmapPlanar :=
      (isPlane_iff_graphMapIsPlanar degrees weights code hcode).mp hplanar
    change map.IsPlanar at hmapPlanar
    rcases hmapPlanar with ⟨_, hEuler⟩
    unfold MapCode.eulerCharacteristic at hEuler
    change (map.vertexCount : ℤ) + (map.faceCount : ℤ) -
      (map.edgeCount : ℤ) =
        2 * (map.componentCount : ℤ) - 2 * (0 : ℤ) at hEuler
    omega
  simp only [Fintype.card_fin]
  dsimp only [rows, map] at hvertex hface hcomponent hedge heuler
  omega

/-- Every even-incidence labelled row set in an arbitrary planar
matching input is the boundary of a finite face region. -/
theorem matching_exists_faceRegion_with_boundaryRows_allComponents
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hplanar : code.IsPlane)
    (cycleRows : Finset (Fin code.right.length))
    (hcycle : edgeParityMap
      (rowVertexSource (rowGraphSystem degrees weights code hcode))
      (rowVertexTarget (rowGraphSystem degrees weights code hcode))
        (rowSetBits cycleRows) = 0) :
    ∃ region : Finset
      (FaceOrbit (rowGraphSystem degrees weights code hcode)),
      faceRegionBoundaryRows
        (rowGraphSystem degrees weights code hcode) region = cycleRows := by
  exact exists_faceRegion_with_boundaryRows_of_componentEuler
    (rowGraphSystem degrees weights code hcode)
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    (rowGraphSystem_componentEuler_of_planar
      degrees weights code hcode hplanar)
    cycleRows hcycle

end
end SymPlGH.Problem.Matching
