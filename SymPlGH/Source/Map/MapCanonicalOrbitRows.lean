module

public import SymPlGH.Source.Map.MapOrderedRowsCertificate
public import SymPlGH.Source.Map.MapOrbitPortListPredecessor
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers

/-!
# Canonical ordered rows of a numeric finite map

The first dart of each rotation orbit is its least numeric dart. Each
row walks inverse rotation from that first dart, so the map's forward
rotation is the cyclic predecessor required by ordered presentations.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian

/-- The darts that are the chosen identifiers of their rotation orbits, in increasing order. -/
def canonicalOrbitSeeds {n : ℕ} (rotation : Equiv.Perm (Fin n)) :
    List (Fin n) :=
  (List.finRange n).filter
    (fun dart => decide (dart = permutationOrbitId rotation dart))

/-- The rotation orbits as ordered rows, one from each seed. -/
def canonicalOrbitRows {n : ℕ} (rotation : Equiv.Perm (Fin n)) :
    List (List (Fin n)) :=
  (canonicalOrbitSeeds rotation).map
    (MapCode.orbitPortList rotation.symm)

/-- A dart is a canonical orbit seed exactly when it is the identifier of its orbit. -/
theorem mem_canonicalOrbitSeeds {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (dart : Fin n) :
    dart ∈ canonicalOrbitSeeds rotation ↔
      dart = permutationOrbitId rotation dart := by
  simp [canonicalOrbitSeeds]

/-- The canonical orbit seeds are distinct. -/
theorem canonicalOrbitSeeds_nodup {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) :
    (canonicalOrbitSeeds rotation).Nodup :=
  (List.nodup_finRange n).filter _

/-- The orbit identifier of every dart is a canonical orbit seed. -/
theorem canonicalOrbitSeeds_id_mem {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (dart : Fin n) :
    permutationOrbitId rotation dart ∈ canonicalOrbitSeeds rotation := by
  rw [mem_canonicalOrbitSeeds]
  exact (permutationOrbitId_idempotent rotation dart).symm

/-- Every target in a seed's orbit has that seed as orbit identifier. -/
theorem canonicalOrbitRow_root {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (seed target : Fin n)
    (hseed : seed ∈ canonicalOrbitSeeds rotation)
    (htarget : target ∈ MapCode.orbitPortList rotation.symm seed) :
    permutationOrbitId rotation target = seed := by
  have hcycle : rotation.SameCycle seed target :=
    Equiv.Perm.sameCycle_inv.mp
      ((MapCode.mem_orbitPortList_iff_sameCycle _ _ _).mp htarget)
  have hroot :=
    (permutationOrbitId_eq_iff_sameCycle rotation seed target).mpr hcycle
  rw [← (mem_canonicalOrbitSeeds rotation seed).mp hseed] at hroot
  exact hroot.symm

/-- Every target lies in the inverse orbit of its identifier. -/
theorem canonicalOrbitRow_id_mem {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (target : Fin n) :
    target ∈ MapCode.orbitPortList rotation.symm
      (permutationOrbitId rotation target) := by
  apply (MapCode.mem_orbitPortList_iff_sameCycle _ _ _).mpr
  apply Equiv.Perm.sameCycle_inv.mpr
  exact (permutationOrbitId_sameCycle rotation target).symm

/-- Each canonical row is the inverse orbit of its seed. -/
theorem canonicalOrbitRows_get {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (vertex : Fin (canonicalOrbitRows rotation).length) :
    (canonicalOrbitRows rotation).get vertex =
      MapCode.orbitPortList rotation.symm
        ((canonicalOrbitSeeds rotation).get
          (vertex.cast (List.length_map
            (as := canonicalOrbitSeeds rotation)
            (MapCode.orbitPortList rotation.symm)))) := by
  change (canonicalOrbitRows rotation)[vertex.val] =
    MapCode.orbitPortList rotation.symm
      ((canonicalOrbitSeeds rotation)[vertex.val]'(by
        simpa [canonicalOrbitRows] using vertex.isLt))
  simpa only [canonicalOrbitRows] using
    (List.getElem_map (MapCode.orbitPortList rotation.symm)
      (l := canonicalOrbitSeeds rotation) (i := vertex.val))

/-- Every element of a canonical orbit row has that row's seed as orbit id. -/
theorem canonicalOrbitRows_get_root {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (vertex : Fin (canonicalOrbitRows rotation).length)
    (target : Fin n)
    (htarget : target ∈
      (canonicalOrbitRows rotation).get vertex) :
    permutationOrbitId rotation target =
      (canonicalOrbitSeeds rotation).get
        (vertex.cast (List.length_map
          (as := canonicalOrbitSeeds rotation)
          (MapCode.orbitPortList rotation.symm))) := by
  rw [canonicalOrbitRows_get] at htarget
  exact canonicalOrbitRow_root rotation _ _
    (List.get_mem _ _) htarget

/-- Each point occurs at most once in the canonical rows. -/
theorem canonicalOrbitRows_injective {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) :
    Function.Injective
      (fun slot : Σ vertex : Fin (canonicalOrbitRows rotation).length,
        Fin ((canonicalOrbitRows rotation).get vertex).length =>
          ((canonicalOrbitRows rotation).get slot.1).get slot.2) := by
  rintro ⟨first, firstPort⟩ ⟨second, secondPort⟩ heq
  have hroot :
      (canonicalOrbitSeeds rotation).get
          (first.cast (List.length_map
            (as := canonicalOrbitSeeds rotation)
            (MapCode.orbitPortList rotation.symm))) =
        (canonicalOrbitSeeds rotation).get
          (second.cast (List.length_map
            (as := canonicalOrbitSeeds rotation)
            (MapCode.orbitPortList rotation.symm))) := by
    calc
      _ = permutationOrbitId rotation
            (((canonicalOrbitRows rotation).get first).get firstPort) :=
          (canonicalOrbitRows_get_root rotation first _
            (List.get_mem _ _)).symm
      _ = permutationOrbitId rotation
            (((canonicalOrbitRows rotation).get second).get secondPort) :=
          congrArg _ heq
      _ = _ := canonicalOrbitRows_get_root rotation second _
          (List.get_mem _ _)
  have hfirst :=
    (canonicalOrbitSeeds_nodup rotation).injective_get hroot
  have hvertex : first = second := Fin.ext (by
    simpa [Fin.cast] using congrArg Fin.val hfirst)
  subst second
  change ((canonicalOrbitRows rotation).get first).get firstPort =
    ((canonicalOrbitRows rotation).get first).get secondPort at heq
  have hnodup : ((canonicalOrbitRows rotation).get first).Nodup := by
    rw [canonicalOrbitRows_get]
    exact MapCode.orbitPortList_nodup _ _
  have hports : firstPort = secondPort := hnodup.injective_get heq
  cases hports
  rfl

/-- Every point occurs in the canonical rows. -/
theorem canonicalOrbitRows_surjective {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) :
    Function.Surjective
      (fun slot : Σ vertex : Fin (canonicalOrbitRows rotation).length,
        Fin ((canonicalOrbitRows rotation).get vertex).length =>
          ((canonicalOrbitRows rotation).get slot.1).get slot.2) := by
  intro target
  let seed := permutationOrbitId rotation target
  have hseed : seed ∈ canonicalOrbitSeeds rotation :=
    canonicalOrbitSeeds_id_mem rotation target
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hseed
  let vertex : Fin (canonicalOrbitRows rotation).length :=
    index.cast (List.length_map
      (as := canonicalOrbitSeeds rotation)
      (MapCode.orbitPortList rotation.symm)).symm
  have hrow : (canonicalOrbitRows rotation).get vertex =
      MapCode.orbitPortList rotation.symm seed := by
    rw [canonicalOrbitRows_get]
    simpa [vertex, Fin.cast] using congrArg
      (MapCode.orbitPortList rotation.symm) hindex
  have hmem : target ∈ (canonicalOrbitRows rotation).get vertex := by
    rw [hrow]
    exact canonicalOrbitRow_id_mem rotation target
  obtain ⟨port, hport⟩ := List.mem_iff_get.mp hmem
  exact ⟨⟨vertex, port⟩, hport⟩

/-- The source-computable orbit rows, with a proof-side permutation
witness for the well-formed numeric rotation table, give a complete
ordered presentation certificate. -/
noncomputable def MapCode.canonicalOrderedRowsCertificate
    (code : MapCode) (hwell : code.WellFormed) :
    MapOrderedRowsCertificate code where
  rows := canonicalOrbitRows (code.rotationPermutation hwell)
  injective := canonicalOrbitRows_injective _
  surjective := canonicalOrbitRows_surjective _
  rotation_prev := by
    intro vertex port
    let rotation := code.rotationPermutation hwell
    let row := (canonicalOrbitRows rotation).get vertex
    calc
      code.rotation (row.get port) = rotation (row.get port) :=
        (code.rotationPermutation_apply hwell _).symm
      _ = row.get ((finRotate row.length).symm port) := by
        let seed := (canonicalOrbitSeeds rotation).get
          (vertex.cast (List.length_map
            (as := canonicalOrbitSeeds rotation)
            (MapCode.orbitPortList rotation.symm)))
        have hrow : row = MapCode.orbitPortList rotation.symm seed :=
          canonicalOrbitRows_get rotation vertex
        let port' : Fin (MapCode.orbitPortList rotation.symm seed).length :=
          port.cast (congrArg List.length hrow)
        have hprev :=
          MapCode.orbitPortList_rotation_prev rotation seed port'
        convert hprev using 1 <;> simp [port', Fin.cast, ← hrow]
        congr 1
        simp [Fin.sub_def, ← hrow, row, rotation, List.get_eq_getElem]

end SymPlGH.Source
