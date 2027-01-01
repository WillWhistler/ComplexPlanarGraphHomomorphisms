module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionDiskEulerParity
public import SymPlGH.Source.Permutation.PermutationOrbitRestriction
public import SymPlGH.Source.Permutation.PermutationEulerParity

/-!
# The partial permutation map of a face region

Restrict a row-labelled rotation system to the darts of a chosen set of
faces. Its face permutation preserves these darts. The edge pairing is
retained on internal rows and fixes the one selected dart of every
boundary row. This gives a finite permutation map whose Euler expression
is even. No planar embedding or topological separation theorem is used.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Darts incident with a face in the chosen region. -/
abbrev FaceRegionDart (region : Finset (FaceOrbit system)) :=
  {dart : E × Fin 2 // faceSource system dart ∈ region}

omit [Fintype E] in
/-- The face permutation stays on the same face orbit. -/
theorem faceSource_facePermutation (dart : E × Fin 2) :
    faceSource system ((system.left * system.right) dart) =
      faceSource system dart := by
  exact (Quotient.sound (show (system.left * system.right).SameCycle
    dart ((system.left * system.right) dart) from ⟨1, by simp⟩)).symm

/-- The face permutation restricted to the selected face darts. -/
def faceRegionFacePermutation
    (region : Finset (FaceOrbit system)) :
    Equiv.Perm (FaceRegionDart system region) :=
  (system.left * system.right).subtypePerm (by
    intro dart
    rw [faceSource_facePermutation])

/-- Face orbits of the partial map are exactly the faces selected by
the region, including in disconnected maps. -/
theorem face_region_face_orbit_count
    (region : Finset (FaceOrbit system)) :
    orbitCount (faceRegionFacePermutation system region) = region.card := by
  classical
  letI : DecidablePred (fun dart : E × Fin 2 =>
      faceSource system dart ∈ region) := Classical.decPred _
  let facePerm := system.left * system.right
  have hinvariant (dart : E × Fin 2) :
      (faceSource system (facePerm dart) ∈ region) ↔
        faceSource system dart ∈ region := by
    dsimp only [facePerm]
    rw [faceSource_facePermutation]
  have hconstant (first second : E × Fin 2)
      (hsame : facePerm.SameCycle first second) :
      (faceSource system first ∈ region) ↔
        faceSource system second ∈ region := by
    have heq : faceSource system first = faceSource system second :=
      Quotient.sound hsame
    rw [heq]
  have hproperty (face : FaceOrbit system) :
      OrbitProperty facePerm
        (fun dart => faceSource system dart ∈ region)
        hconstant face ↔ face ∈ region := by
    refine Quotient.inductionOn face ?_
    intro dart
    rfl
  have hrestricted := orbitCount_subtypePerm_eq_card_selectedOrbits
    facePerm (fun dart => faceSource system dart ∈ region)
      hinvariant hconstant
  let hequiv :
      {orbit : FaceOrbit system //
        OrbitProperty facePerm
          (fun dart => faceSource system dart ∈ region)
          hconstant orbit} ≃
      {face : FaceOrbit system // face ∈ region} := {
    toFun orbit := ⟨orbit.val, (hproperty orbit.val).mp orbit.property⟩
    invFun face := ⟨face.val, (hproperty face.val).mpr face.property⟩
    left_inv := by intro orbit; exact Subtype.ext rfl
    right_inv := by intro face; exact Subtype.ext rfl
  }
  have hcount : Nat.card (OrbitQuotient
      (facePerm.subtypePerm hinvariant)) = region.card :=
    (card_orbitQuotient (facePerm.subtypePerm hinvariant)).trans
      (hrestricted.trans ((Fintype.card_congr hequiv).trans
        (Fintype.card_coe region)))
  letI : DecidablePred (fun dart : E × Fin 2 =>
      faceSource system dart ∈ region) :=
    fun dart => Finset.decidableMem (faceSource system dart) region
  calc
    orbitCount (faceRegionFacePermutation system region) =
        Nat.card (OrbitQuotient
          (faceRegionFacePermutation system region)) :=
      (card_orbitQuotient _).symm
    _ = Nat.card (OrbitQuotient
          (facePerm.subtypePerm hinvariant)) := rfl
    _ = region.card := hcount

/-- Pair the two darts of an internal row; a boundary dart is fixed. -/
def faceRegionPairingFunction
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region) :
    FaceRegionDart system region :=
  if h : faceSource system (system.right dart.val) ∈ region then
    ⟨system.right dart.val, h⟩
  else dart

omit [Fintype E] in
/-- The clipped pairing is still an involution. -/
theorem faceRegionPairingFunction_involutive
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system)) :
    Function.Involutive (faceRegionPairingFunction system region) := by
  intro dart
  by_cases htarget : faceSource system (system.right dart.val) ∈ region
  · apply Subtype.ext
    simp [faceRegionPairingFunction, htarget, hpair dart.val, dart.property]
  · simp [faceRegionPairingFunction, htarget]

/-- The finite edge pairing of the partial map. -/
def faceRegionPairing
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system)) :
    Equiv.Perm (FaceRegionDart system region) :=
  (faceRegionPairingFunction_involutive system hpair region).toPerm
    (faceRegionPairingFunction system region)

omit [Fintype E] in
/-- The face region pairing acts on a dart by the underlying pairing function. -/
@[simp] theorem faceRegionPairing_apply
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region) :
    faceRegionPairing system hpair region dart =
      faceRegionPairingFunction system region dart := rfl

omit [Fintype E] in
/-- An internal dart is paired across its original row. -/
theorem faceRegionPairing_apply_internal
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (htarget : faceSource system (system.right dart.val) ∈ region) :
    (faceRegionPairing system hpair region dart).val =
      system.right dart.val := by
  simp [faceRegionPairing, faceRegionPairingFunction, htarget]

omit [Fintype E] in
/-- A boundary dart is fixed by the partial pairing. -/
theorem faceRegionPairing_apply_boundary
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (htarget : faceSource system (system.right dart.val) ∉ region) :
    faceRegionPairing system hpair region dart = dart := by
  simp [faceRegionPairing, faceRegionPairingFunction, htarget]

omit [Fintype E] in
/-- The original flag pairing has no fixed darts. -/
theorem rowPairing_ne_self
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (dart : E × Fin 2) : system.right dart ≠ dart := by
  obtain ⟨row, flag⟩ := dart
  rw [hflag]
  intro hfixed
  have hflagFixed := congrArg Prod.snd hfixed
  fin_cases flag <;> simp at hflagFixed

/-- A dart moves under the partial pairing precisely when its paired
dart also lies on the chosen face side. -/
theorem faceRegionPairing_mem_support_iff
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region) :
    dart ∈ (faceRegionPairing system
      (rowPairing_involutive system hflag) region).supportFinset ↔
        faceSource system (system.right dart.val) ∈ region := by
  rw [Equiv.Perm.mem_supportFinset_iff]
  constructor
  · intro hmoved
    by_contra htarget
    exact hmoved (faceRegionPairing_apply_boundary system
      (rowPairing_involutive system hflag) region dart htarget)
  · intro htarget hfixed
    apply rowPairing_ne_self system hflag dart.val
    have hvalue := congrArg Subtype.val hfixed
    rw [faceRegionPairing_apply_internal system
      (rowPairing_involutive system hflag) region dart htarget] at hvalue
    exact hvalue

/-- Both dart sides lie in a face region exactly for an internal row. -/
theorem faceRegionDart_pair_iff_internal
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (row : E) (flag : Fin 2) :
    (faceSource system (row, flag) ∈ region ∧
      faceSource system (system.right (row, flag)) ∈ region) ↔
        row ∈ faceRegionInternalRows system region := by
  fin_cases flag
  · simp only [faceRegionInternalRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  · change (faceSource system (row, 1) ∈ region ∧
        faceTarget system (row, 1) ∈ region) ↔
        row ∈ faceRegionInternalRows system region
    rw [faceSource_flag_one system hflag,
      faceTarget_flag_one system hflag]
    simp only [faceRegionInternalRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact and_comm

/-- Moved darts of the partial edge pairing are precisely the two
flags of each internal row. -/
def faceRegionPairingSupportEquiv
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    {dart : FaceRegionDart system region //
      dart ∈ (faceRegionPairing system
        (rowPairing_involutive system hflag) region).supportFinset} ≃
      (faceRegionInternalRows system region) × Fin 2 where
  toFun dart :=
    (⟨dart.val.val.1,
      (faceRegionDart_pair_iff_internal system hflag region
        dart.val.val.1 dart.val.val.2).mp
        ⟨dart.val.property,
          (faceRegionPairing_mem_support_iff system hflag region
            dart.val).mp dart.property⟩⟩,
      dart.val.val.2)
  invFun point := by
    obtain ⟨row, flag⟩ := point
    have hboth := (faceRegionDart_pair_iff_internal system
      hflag region row.val flag).mpr row.property
    let dart : FaceRegionDart system region :=
      ⟨(row.val, flag), hboth.1⟩
    exact ⟨dart,
      (faceRegionPairing_mem_support_iff system hflag region
        dart).mpr hboth.2⟩
  left_inv := by
    intro dart
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl rfl
  right_inv := by
    intro point
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

/-- The partial pairing contains exactly one transposition per
internal row. -/
theorem faceRegionPairing_support_half_card
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    (faceRegionPairing system
      (rowPairing_involutive system hflag) region).supportFinset.card / 2 =
        (faceRegionInternalRows system region).card := by
  classical
  let pairing := faceRegionPairing system
    (rowPairing_involutive system hflag) region
  have hcard : pairing.supportFinset.card =
      2 * (faceRegionInternalRows system region).card := by
    calc
      pairing.supportFinset.card =
          Fintype.card {dart : FaceRegionDart system region //
            dart ∈ pairing.supportFinset} := (Fintype.card_coe _).symm
      _ = Fintype.card
          ((faceRegionInternalRows system region) × Fin 2) :=
        Fintype.card_congr
          (faceRegionPairingSupportEquiv system hflag region)
      _ = 2 * (faceRegionInternalRows system region).card := by
        simp [Fintype.card_prod, Nat.mul_comm]
  change pairing.supportFinset.card / 2 = _
  omega

/-- The rotation of the partial map is determined by its face and
edge permutations. Its orbits record the interior vertex sectors and
the boundary walks of the chosen region. -/
def faceRegionRotation
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system)) :
    Equiv.Perm (FaceRegionDart system region) :=
  faceRegionFacePermutation system region *
    faceRegionPairing system hpair region

omit [Fintype E] in
/-- On an internal row, the partial rotation agrees with the original
vertex rotation. -/
theorem faceRegionRotation_apply_internal
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (htarget : faceSource system (system.right dart.val) ∈ region) :
    (faceRegionRotation system hpair region dart).val =
      system.left dart.val := by
  have hpaired := faceRegionPairing_apply_internal system
    hpair region dart htarget
  change (system.left * system.right)
    (faceRegionPairing system hpair region dart).val =
      system.left dart.val
  rw [hpaired]
  simp [Equiv.Perm.mul_apply, hpair dart.val]

omit [Fintype E] in
/-- On a boundary dart, the partial rotation follows one full face
step, skipping the excluded opposite dart. -/
theorem faceRegionRotation_apply_boundary
    (hpair : Function.Involutive system.right)
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (htarget : faceSource system (system.right dart.val) ∉ region) :
    (faceRegionRotation system hpair region dart).val =
      (system.left * system.right) dart.val := by
  have hfixed := faceRegionPairing_apply_boundary system
    hpair region dart htarget
  change (system.left * system.right)
    (faceRegionPairing system hpair region dart).val =
      (system.left * system.right) dart.val
  rw [hfixed]

/-- A row crosses the face-region boundary exactly when its two darts
see opposite region sides. -/
theorem faceRegionBoundaryRows_iff_pairSideChange
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : E × Fin 2) :
    dart.1 ∈ faceRegionBoundaryRows system region ↔
      (faceSource system dart ∈ region) ≠
        (faceSource system (system.right dart) ∈ region) := by
  obtain ⟨row, flag⟩ := dart
  fin_cases flag
  · simp only [faceRegionBoundaryRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  · change row ∈ faceRegionBoundaryRows system region ↔
      (faceSource system (row, 1) ∈ region) ≠
        (faceTarget system (row, 1) ∈ region)
    rw [faceSource_flag_one system hflag,
      faceTarget_flag_one system hflag]
    simp only [faceRegionBoundaryRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ne_comm

/-- At a strict interior vertex, every dart of the partial map has
its opposite dart in the region as well. -/
theorem faceRegionStrictInteriorDart_pair_inside
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (hstrict : vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region) :
    faceSource system (system.right dart.val) ∈ region := by
  have hfree : FaceRegionVertexBoundaryFree system region
      (vertexOrbitOfDart system dart.val) :=
    (Finset.mem_filter.mp hstrict).2.1
  have hnotBoundary : dart.val.1 ∉
      faceRegionBoundaryRows system region := hfree dart.val rfl
  by_contra htarget
  apply hnotBoundary
  exact (faceRegionBoundaryRows_iff_pairSideChange
    system hflag region dart.val).mpr (by
      intro hside
      exact htarget (Eq.mp hside dart.property))

/-- The partial rotation follows the original vertex rotation at a
strict interior dart. -/
theorem faceRegionRotation_apply_strictInterior
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (hstrict : vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region) :
    (faceRegionRotation system
      (rowPairing_involutive system hflag) region dart).val =
        system.left dart.val :=
  faceRegionRotation_apply_internal system
    (rowPairing_involutive system hflag) region dart
    (faceRegionStrictInteriorDart_pair_inside
      system hflag region dart hstrict)

/-- Strict interior vertex membership is invariant under the partial
rotation, with the same original vertex orbit on both sides. -/
theorem faceRegionRotation_strictInterior_vertex
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (dart : FaceRegionDart system region)
    (hstrict : vertexOrbitOfDart system dart.val ∈
      faceRegionStrictInteriorVertices system region) :
    vertexOrbitOfDart system
        (faceRegionRotation system
          (rowPairing_involutive system hflag) region dart).val =
      vertexOrbitOfDart system dart.val := by
  rw [faceRegionRotation_apply_strictInterior system hflag region
    dart hstrict]
  apply Quotient.sound
  exact (show system.left.SameCycle
    dart.val (system.left dart.val) from ⟨1, by simp⟩).symm

/-- Euler parity of the finite partial map cut out by any face region.
The remaining geometric task is to identify its rotation orbits: a
strict interior vertex contributes one, while each boundary walk
contributes one. -/
theorem faceRegionPartialMap_euler_even
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system)) :
    Even ((orbitCount (faceRegionRotation system
        (rowPairing_involutive system hflag) region) : ℤ) +
      (region.card : ℤ) -
      ((faceRegionInternalRows system region).card : ℤ)) := by
  classical
  let hpairing := rowPairing_involutive system hflag
  let pairing := faceRegionPairing system hpairing region
  let rotation := faceRegionRotation system hpairing region
  have hpair : pairing * pairing = 1 := by
    apply Equiv.ext
    intro dart
    exact faceRegionPairingFunction_involutive system hpairing region dart
  have hface : rotation * pairing =
      faceRegionFacePermutation system region := by
    simp [rotation, faceRegionRotation, pairing, mul_assoc, hpair]
  have heuler := eulerOrbitExpression_even rotation pairing hpair
  change Even ((orbitCount rotation : ℤ) +
      (orbitCount (rotation * pairing) : ℤ) -
      (pairing.supportFinset.card / 2 : ℕ)) at heuler
  rw [hface, face_region_face_orbit_count system region] at heuler
  have hhalf : pairing.supportFinset.card / 2 =
      (faceRegionInternalRows system region).card :=
    faceRegionPairing_support_half_card system hflag region
  rw [hhalf] at heuler
  exact heuler

/-- A single boundary rotation orbit turns the partial map's even
Euler expression into the odd Euler characteristic of the face region.
Whole components inside the region are already included among the
strict interior vertices. -/
theorem faceRegionOddEuler_of_singleBoundaryOrbit
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (region : Finset (FaceOrbit system))
    (hsingle : orbitCount (faceRegionRotation system
        (rowPairing_involutive system hflag) region) =
      (faceRegionStrictInteriorVertices system region).card + 1) :
    FaceRegionOddEuler system region := by
  have heven := faceRegionPartialMap_euler_even system hflag region
  rcases heven with ⟨half, hhalf⟩
  unfold FaceRegionOddEuler
  rw [hsingle] at hhalf
  refine ⟨half - 1, ?_⟩
  omega

end
end SymPlGH.Algorithm.Pfaffian
