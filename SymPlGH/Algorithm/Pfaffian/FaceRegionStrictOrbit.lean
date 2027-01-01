module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionPartialMap

/-!
# Strict interior orbits of a partial face-region map

At a vertex free of boundary rows, every incident dart lies on the
same side of a face region. The partial map therefore follows the
original vertex rotation throughout that vertex. This module
identifies those rotation orbits with the strict interior vertices;
the separate boundary-orbit count is the remaining geometric step.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Every dart at a strict interior vertex sees a selected face. -/
theorem faceRegionStrictInteriorDart_source_inside
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : E × Fin 2)
    (hstrict : vertexOrbitOfDart system dart ∈
      faceRegionStrictInteriorVertices system region) :
    faceSource system dart ∈ region := by
  obtain ⟨_, hfree, ⟨witness, hwitnessVertex, hwitnessSide⟩⟩ :=
    Finset.mem_filter.mp hstrict
  exact (faceSource_mem_iff_of_boundaryFree system hflag region
    (vertexOrbitOfDart system dart) hfree witness dart
    hwitnessVertex rfl).mp hwitnessSide

/-- Darts of the partial map based at strict interior vertices. -/
abbrev FaceRegionStrictDart
    (region : Finset (FaceOrbit system)) :=
  {dart : FaceRegionDart system region //
    vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region}

/-- The same darts viewed as a subset of the original dart type. -/
abbrev OriginalStrictDart
    (region : Finset (FaceOrbit system)) :=
  {dart : E × Fin 2 //
    vertexOrbitOfDart system dart ∈
      faceRegionStrictInteriorVertices system region}

/-- Forgetting the region-dart wrapper is an equivalence on strict
interior darts. -/
def faceRegionStrictDartEquiv
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    FaceRegionStrictDart system region ≃
      OriginalStrictDart system region where
  toFun dart := ⟨dart.val.val, dart.property⟩
  invFun dart :=
    ⟨⟨dart.val,
      faceRegionStrictInteriorDart_source_inside system hflag region
        dart.val dart.property⟩, dart.property⟩
  left_inv := by
    intro dart
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro dart
    apply Subtype.ext
    rfl

/-- Strict interior membership is invariant under partial rotation. -/
theorem faceRegionStrictDart_invariant
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    ∀ dart : FaceRegionDart system region,
      (vertexOrbitOfDart system
          (faceRegionRotation system
            (rowPairing_involutive system hflag) region dart).val ∈
        faceRegionStrictInteriorVertices system region) ↔
      (vertexOrbitOfDart system dart.val ∈
        faceRegionStrictInteriorVertices system region) := by
  apply permutation_predicate_invariant_of_forward
    (faceRegionRotation system
      (rowPairing_involutive system hflag) region)
    (fun dart => vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region)
  intro dart hstrict
  rw [faceRegionRotation_strictInterior_vertex
    system hflag region dart hstrict]
  exact hstrict

/-- Strict interior membership is invariant under the original
vertex rotation. -/
theorem originalStrictDart_invariant
    (region : Finset (FaceOrbit system)) :
    ∀ dart : E × Fin 2,
      (vertexOrbitOfDart system (system.left dart) ∈
        faceRegionStrictInteriorVertices system region) ↔
      (vertexOrbitOfDart system dart ∈
        faceRegionStrictInteriorVertices system region) := by
  intro dart
  have horbit : vertexOrbitOfDart system (system.left dart) =
      vertexOrbitOfDart system dart := by
    apply Quotient.sound
    exact (show system.left.SameCycle
      dart (system.left dart) from ⟨1, by simp⟩).symm
  rw [horbit]

/-- On strict interior darts, the partial rotation is conjugate to
the original vertex rotation. -/
theorem faceRegionStrictDart_intertwines
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionStrictDart system region) :
    faceRegionStrictDartEquiv system hflag region
      ((faceRegionRotation system
        (rowPairing_involutive system hflag) region).subtypePerm
          (faceRegionStrictDart_invariant system hflag region) dart) =
      (system.left.subtypePerm
        (originalStrictDart_invariant system region))
          (faceRegionStrictDartEquiv system hflag region dart) := by
  apply Subtype.ext
  exact faceRegionRotation_apply_strictInterior system hflag region
    dart.val dart.property

/-- The original rotation has one selected orbit for each strict
interior vertex. -/
theorem originalStrictDart_orbitCount
    (region : Finset (FaceOrbit system)) :
    orbitCount (system.left.subtypePerm
      (originalStrictDart_invariant system region) :
        Equiv.Perm (OriginalStrictDart system region)) =
        (faceRegionStrictInteriorVertices system region).card := by
  classical
  let strict := faceRegionStrictInteriorVertices system region
  let selected : E × Fin 2 → Prop := fun dart =>
    vertexOrbitOfDart system dart ∈ strict
  have hconstant (first second : E × Fin 2)
      (hsame : system.left.SameCycle first second) :
      selected first ↔ selected second := by
    have heq : vertexOrbitOfDart system first =
        vertexOrbitOfDart system second := Quotient.sound hsame
    dsimp only [selected]
    rw [heq]
  have hproperty (vertex : OrbitQuotient system.left) :
      OrbitProperty system.left selected hconstant vertex ↔
        vertex ∈ strict := by
    refine Quotient.inductionOn vertex ?_
    intro dart
    rfl
  let firstEquiv := orbitRestrictionEquiv system.left selected
    (originalStrictDart_invariant system region) hconstant
  let secondEquiv :
      {vertex : OrbitQuotient system.left //
        OrbitProperty system.left selected hconstant vertex} ≃
      strict := {
    toFun vertex := ⟨vertex.val, (hproperty vertex.val).mp vertex.property⟩
    invFun vertex := ⟨vertex.val, (hproperty vertex.val).mpr vertex.property⟩
    left_inv := by intro vertex; exact Subtype.ext rfl
    right_inv := by intro vertex; exact Subtype.ext rfl
  }
  have hcard : Nat.card (OrbitQuotient
      (system.left.subtypePerm
        (originalStrictDart_invariant system region) :
          Equiv.Perm (OriginalStrictDart system region))) = strict.card := by
    rw [Nat.card_congr (firstEquiv.trans secondEquiv),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (card_orbitQuotient _).symm.trans hcard

/-- The partial rotation has exactly one strict-dart orbit per strict
interior vertex. -/
theorem faceRegionStrictDart_orbitCount
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    orbitCount (((faceRegionRotation system
      (rowPairing_involutive system hflag) region).subtypePerm
        (faceRegionStrictDart_invariant system hflag region)) :
          Equiv.Perm (FaceRegionStrictDart system region)) =
      (faceRegionStrictInteriorVertices system region).card := by
  classical
  calc
    orbitCount (((faceRegionRotation system
        (rowPairing_involutive system hflag) region).subtypePerm
          (faceRegionStrictDart_invariant system hflag region)) :
            Equiv.Perm (FaceRegionStrictDart system region)) =
      orbitCount (system.left.subtypePerm
        (originalStrictDart_invariant system region) :
          Equiv.Perm (OriginalStrictDart system region)) :=
      orbitCount_conj_equiv
        (faceRegionStrictDartEquiv system hflag region)
        (faceRegionStrictDart_intertwines system hflag region)
    _ = (faceRegionStrictInteriorVertices system region).card :=
      originalStrictDart_orbitCount system region

/-- Darts of the partial map whose rotation orbit meets the region
boundary. For a region bounded by one vertex-simple cycle, these
darts should form one partial-rotation orbit. -/
abbrev FaceRegionBoundarySectorDart
    (region : Finset (FaceOrbit system)) :=
  {dart : FaceRegionDart system region //
    vertexOrbitOfDart system dart.val ∉
      faceRegionStrictInteriorVertices system region}

/-- Every partial rotation orbit is either a strict interior vertex
orbit or a boundary-sector orbit. -/
theorem faceRegionRotation_orbitCount_partition
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    orbitCount (faceRegionRotation system
      (rowPairing_involutive system hflag) region) =
        (faceRegionStrictInteriorVertices system region).card +
          orbitCount ((faceRegionRotation system
            (rowPairing_involutive system hflag) region).subtypePerm
              (fun dart => not_congr
                (faceRegionStrictDart_invariant system hflag region dart)) :
              Equiv.Perm (FaceRegionBoundarySectorDart system region)) := by
  classical
  let rotation := faceRegionRotation system
    (rowPairing_involutive system hflag) region
  have hinvariant := faceRegionStrictDart_invariant system hflag region
  have hconstant := permutation_predicate_constant_on_orbit
    rotation (fun dart : FaceRegionDart system region =>
      vertexOrbitOfDart system dart.val ∈
        faceRegionStrictInteriorVertices system region) hinvariant
  have hpartition := orbitQuotient_card_partition
    rotation (fun dart : FaceRegionDart system region =>
      vertexOrbitOfDart system dart.val ∈
        faceRegionStrictInteriorVertices system region)
      hinvariant hconstant
  have hstrict := faceRegionStrictDart_orbitCount system hflag region
  have hstrictNat : Nat.card (OrbitQuotient
      ((faceRegionRotation system
        (rowPairing_involutive system hflag) region).subtypePerm
          (faceRegionStrictDart_invariant system hflag region) :
            Equiv.Perm (FaceRegionStrictDart system region))) =
      (faceRegionStrictInteriorVertices system region).card :=
    (card_orbitQuotient _).trans hstrict
  calc
    orbitCount rotation = Nat.card (OrbitQuotient rotation) :=
      (card_orbitQuotient rotation).symm
    _ = Nat.card (OrbitQuotient (rotation.subtypePerm hinvariant)) +
        Nat.card (OrbitQuotient (rotation.subtypePerm
          (fun dart => not_congr (hinvariant dart)) :
            Equiv.Perm (FaceRegionBoundarySectorDart system region))) :=
      hpartition
    _ = (faceRegionStrictInteriorVertices system region).card +
        Nat.card (OrbitQuotient (rotation.subtypePerm
          (fun dart => not_congr (hinvariant dart)) :
            Equiv.Perm (FaceRegionBoundarySectorDart system region))) := by
      rw [hstrictNat]
    _ = (faceRegionStrictInteriorVertices system region).card +
        orbitCount (rotation.subtypePerm
          (fun dart => not_congr (hinvariant dart)) :
            Equiv.Perm (FaceRegionBoundarySectorDart system region)) := by
      rw [card_orbitQuotient]

/-- One boundary-sector orbit supplies the odd Euler parity required
by the planar Pfaffian sign calculation. -/
theorem faceRegionOddEuler_of_oneBoundarySectorOrbit
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (hone : orbitCount ((faceRegionRotation system
      (rowPairing_involutive system hflag) region).subtypePerm
        (fun dart => not_congr
          (faceRegionStrictDart_invariant system hflag region dart)) :
            Equiv.Perm (FaceRegionBoundarySectorDart system region)) = 1) :
    FaceRegionOddEuler system region := by
  apply faceRegionOddEuler_of_singleBoundaryOrbit system hflag region
  rw [faceRegionRotation_orbitCount_partition system hflag region,
    hone]

end
end SymPlGH.Algorithm.Pfaffian
