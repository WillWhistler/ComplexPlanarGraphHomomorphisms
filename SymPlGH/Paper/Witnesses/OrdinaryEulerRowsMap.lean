module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Paper.Witnesses.FaceSurgeryEuler
public import PlanarHom.RadialPottsNumericVertices
public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect

/-!
# The combinatorial map of supplied rotation rows, and its checkerboard

Rotation rows of a multigraph with edges `Fin m` are numbered as a combinatorial map on the
darts `2e + [b]`: the rotation is the row cycle, the pairing reverses a dart. The face
successor of the map is the face permutation of the rows read through this numbering.

When the rows have genus zero on a connected multigraph whose vertices all have even degree,
the map is componentwise planar, and the parity program that computes the face checkerboard
succeeds on its tables. Its bits are then constant along faces and opposite on the two darts
of an edge.

The colouring centred at a dart `c` adds the bit of `c` to every bit: it has the same two
properties, and `c` lies on a white face.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Record
open SymPlGH.Bridge.RotationContour (rotationSystem)
open PlanarHom.RadialPotts.Assembly (dartIndexEquiv dartIndexEquiv_val dartIndex)

variable {V : Type} {m : ℕ} {G : PlanarHom.MultiGraph V (Fin m)}

/-! ### The numbered map -/

/-- **The combinatorial map of rotation rows**: `2m` darts, numbered `2e + [b]`; the rotation
is the row cycle and the pairing reverses each dart. -/
def rowsMap (R : RotationRows G) : MapCode where
  dartCount := 2 * m
  rotation d := dartIndexEquiv m (R.rotation ((dartIndexEquiv m).symm d))
  pairing d := dartIndexEquiv m (reversePerm _ ((dartIndexEquiv m).symm d))

/-- The numbering `(e, b) ↦ 2e + [b]` of the darts of the rows. -/
abbrev rowsDartNumber (R : RotationRows G) : Dart (Fin m) ≃ Fin (rowsMap R).dartCount :=
  dartIndexEquiv m

theorem rowsDartNumber_val (R : RotationRows G) (a : Dart (Fin m)) :
    (rowsDartNumber R a).val = 2 * a.1.val + if a.2 then 1 else 0 :=
  dartIndexEquiv_val a

theorem rowsMap_rotation (R : RotationRows G) (a : Dart (Fin m)) :
    (rowsMap R).rotation (rowsDartNumber R a) = rowsDartNumber R (R.rotation a) :=
  congrArg (fun x => dartIndexEquiv m (R.rotation x)) ((dartIndexEquiv m).symm_apply_apply a)

theorem rowsMap_pairing (R : RotationRows G) (a : Dart (Fin m)) :
    (rowsMap R).pairing (rowsDartNumber R a) = rowsDartNumber R (reversePerm _ a) :=
  congrArg (fun x => dartIndexEquiv m (reversePerm (Fin m) x))
      ((dartIndexEquiv m).symm_apply_apply a)

/-- The map of rotation rows is well formed. -/
theorem rowsMap_wellFormed (R : RotationRows G) : (rowsMap R).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((dartIndexEquiv m).symm.trans (R.rotation.trans (dartIndexEquiv m))).bijective
  · intro d
    have hrr : ∀ a : Dart (Fin m), reversePerm _ (reversePerm _ a) = a := fun ⟨e, b⟩ => by
      simp [reversePerm]
    simp only [rowsMap, Equiv.symm_apply_apply, hrr]
    exact (dartIndexEquiv m).apply_symm_apply d
  · intro d h
    have h' := congrArg (dartIndexEquiv m).symm h
    simp only [rowsMap, Equiv.symm_apply_apply] at h'
    revert h'
    generalize (dartIndexEquiv m).symm d = a
    obtain ⟨e, b⟩ := a
    simp [reversePerm]

/-- **The face step**: the face successor of the map is the face permutation of the rows. -/
theorem rowsDartNumber_face (R : RotationRows G) (well : (rowsMap R).WellFormed)
    (d : Dart (Fin m)) :
    rowsDartNumber R ((R.rotation * reversePerm (Fin m)) d) =
      (rowsMap R).facePermutation well (rowsDartNumber R d) := by
  rw [MapCode.facePermutation_apply]
  change _ = (rowsMap R).rotation ((rowsMap R).pairing (rowsDartNumber R d))
  rw [rowsMap_pairing, rowsMap_rotation]
  rfl

theorem rowsDartNumber_faceRotation (R : RotationRows G) (d : Dart (Fin m)) :
    (rowsMap R).faceRotation (rowsDartNumber R d) =
      rowsDartNumber R ((R.rotation * reversePerm (Fin m)) d) :=
  (rowsDartNumber_face R (rowsMap_wellFormed R) d).symm

/-! ### Planarity -/

/-- The two numbered generators are those of the rows. -/
noncomputable def rowsSystemIso (R : RotationRows G) (well : (rowsMap R).WellFormed) :
    (rotationSystem R).Isomorphism ((rowsMap R).componentPermutationSystem well) where
  pointEquiv := rowsDartNumber R
  left_commutes a := (rowsMap_rotation R a).symm
  right_commutes a := (rowsMap_pairing R a).symm

section Finite

variable [Fintype V]

open scoped Classical in
private theorem rotationSystem_measure_zero (R : RotationRows G) (anchor : Dart (Fin m))
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : Fintype.card V + Fintype.card R.Face = m + 2) :
    (rotationSystem R).planarEulerMeasure = 0 := by
  let _ : Nonempty (Fin m) := ⟨anchor.1⟩
  have one := componentCount_rotationSystem R anchor connected
  have vertexCount : orbitCount R.rotation = Fintype.card V :=
    (card_orbitQuotient R.rotation).symm.trans
      (Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connected))
  have faceCount : orbitCount (R.rotation * reversePerm (Fin m)) = count R.facePerm :=
    (card_orbitQuotient (R.rotation * reversePerm (Fin m))).symm
  have faces : count R.facePerm = Fintype.card R.Face := by
    change Nat.card R.Face = _
    exact Nat.card_eq_fintype_card
  have edgeCount : Fintype.card (Dart (Fin m)) / 2 = m := by
    rw [card_dart_div_two, Fintype.card_fin]
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  change 2 * ((rotationSystem R).componentCount : ℤ) - (orbitCount R.rotation : ℤ) -
    (orbitCount (R.rotation * reversePerm (Fin m)) : ℤ) +
      ((Fintype.card (Dart (Fin m)) / 2 : ℕ) : ℤ) = 0
  rw [one, vertexCount, faceCount, faces, edgeCount]
  omega

/-- **The map of genus-zero rows on a connected multigraph is planar.** -/
theorem rowsMap_isPlanar (R : RotationRows G)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (genusZero : 0 < m → Fintype.card V + Fintype.card R.Face = m + 2) :
    (rowsMap R).IsPlanar := by
  have well := rowsMap_wellFormed R
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have empty : ∀ p : Fin (rowsMap R).dartCount → Prop, [DecidablePred p] →
        ((Finset.univ : Finset (Fin (rowsMap R).dartCount)).filter p).card = 0 := by
      intro p _
      exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_fin]; rfl))
    refine ⟨well, ?_⟩
    simp only [MapCode.eulerCharacteristic, MapCode.vertexCount, MapCode.faceCount,
      MapCode.countOrbits, MapCode.edgeCount, MapCode.componentCount, empty]
    simp [rowsMap]
  · rw [MapCode.isPlanar_iff_componentEulerMeasure_eq_zero _ well,
      ← MapCode.componentPermutationSystem_planarEulerMeasure _ well,
      ← (rowsSystemIso R well).planarEulerMeasure_eq]
    exact rotationSystem_measure_zero R (⟨0, hm⟩, true) connected (genusZero hm)

/-! ### The checkerboard -/

/-- At even degrees the rotation orbits of the numbered map have even size. -/
theorem rowsMap_even_orbits (R : RotationRows G) (well : (rowsMap R).WellFormed)
    (even : ∀ v, Even (G.selectedDegree Finset.univ v)) (d : Fin (rowsMap R).dartCount) :
    Even ((Finset.univ.filter (((rowsMap R).rotationPermutation well).SameCycle d)).card) := by
  classical
  obtain ⟨a, rfl⟩ := (rowsDartNumber R).surjective d
  have step : ∀ b, rowsDartNumber R (R.rotation b) =
      ((rowsMap R).rotationPermutation well) (rowsDartNumber R b) := fun b =>
    (rowsMap_rotation R b).symm
  have count : (Finset.univ.filter
      (((rowsMap R).rotationPermutation well).SameCycle (rowsDartNumber R a))).card =
        G.selectedDegree Finset.univ (G.dartPair a).1 := by
    rw [← G.host_card, ← Fintype.card_subtype]
    symm
    refine Fintype.card_congr (Equiv.subtypeEquiv (rowsDartNumber R) fun b => ?_)
    rw [← sameCycle_iff_of_step R.rotation _ (rowsDartNumber R) step a b,
      Fisher.rotation_sameCycle_iff_host R a b]
    exact eq_comm
  rw [count]
  exact even _

/-- **The checkerboard of the rows exists**: on a connected multigraph with all degrees even,
the parity program succeeds on the tables of genus-zero rows. -/
theorem rowsMap_checkerboard_succeeds (R : RotationRows G)
    (even : ∀ v, Even (G.selectedDegree Finset.univ v))
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (genusZero : 0 < m → Fintype.card V + Fintype.card R.Face = m + 2) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables (rowsMap R))).1 = true := by
  have plane := rowsMap_isPlanar R connected genusZero
  exact numberedCheckerboardProgram_succeeds_of_even _ plane (rowsMap_even_orbits R plane.1 even)

/-- The same, for rows of a graph code in the form of a pinned plane input. -/
theorem codeRowsMap_checkerboard_succeeds {g : GraphCode} {valid : g.Valid}
    (R : RotationRows (codeGraph g valid))
    (even : ∀ v, Even ((codeGraph g valid).selectedDegree Finset.univ v))
    (connected : ∀ u v, (codeGraph g valid).componentSetoid Finset.univ u v)
    (genusZero : 0 < g.edges.length → g.vertices + Fintype.card R.Face = g.edges.length + 2) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables (rowsMap R))).1 = true :=
  rowsMap_checkerboard_succeeds R even connected (by simpa using genusZero)

end Finite

/-! ### The colouring centred at a dart -/

/-- **The checkerboard centred at `c`**: the computed bit of a dart plus the computed bit of
`c`. -/
def centralBlack (R : RotationRows G) (c d : Dart (Fin m)) : Bool :=
  computedCheckerboardBit (rowsMap R) (rowsDartNumber R d) ^^
    computedCheckerboardBit (rowsMap R) (rowsDartNumber R c)

variable (R : RotationRows G)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (rowsMap R))).1 = true)

/-- The dart `c` is white in the colouring centred at `c`. -/
theorem centralBlack_self (c : Dart (Fin m)) : centralBlack R c c = false :=
  Bool.xor_self _

include success in
/-- The centred colouring is constant along faces. -/
theorem centralBlack_face (c d : Dart (Fin m)) :
    centralBlack R c ((R.rotation * reversePerm (Fin m)) d) = centralBlack R c d := by
  unfold centralBlack
  rw [← rowsDartNumber_faceRotation]
  rw [(computedCheckerboardBit_sound _ success).1]

include success in
/-- The centred colouring is opposite on the two darts of an edge. -/
theorem centralBlack_reverse (c d : Dart (Fin m)) :
    centralBlack R c (reversePerm _ d) = !centralBlack R c d := by
  unfold centralBlack
  have distinct := (computedCheckerboardBit_sound _ success).2 (rowsDartNumber R d)
  rw [rowsMap_pairing] at distinct
  cases h : computedCheckerboardBit (rowsMap R) (rowsDartNumber R (reversePerm _ d)) <;>
    cases k : computedCheckerboardBit (rowsMap R) (rowsDartNumber R d) <;>
    cases computedCheckerboardBit (rowsMap R) (rowsDartNumber R c) <;> simp_all

include success in
/-- The same, with the reversed dart written as a pair. -/
theorem centralBlack_flip (c : Dart (Fin m)) (d : Dart (Fin m)) :
    centralBlack R c (d.1, !d.2) = !centralBlack R c d :=
  centralBlack_reverse R success c d

end SymPlGH.Paper.Witnesses

end
