module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidence
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane
public import SymPlGH.Source.Map.MapParallelDoubled

/-!
# The two strands give the prescribed ordered-port plane input

The numerical incidence rows rotate in the doubled order. Their
rotation and edge pairing are isomorphic to the simultaneously
doubled source map, including disconnected and empty inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiFuDoubledIncidence

open SymPlGH.Statement SymPlGH.Source

private def shoreLaneEquiv (e : ℕ) :
    (Fin e × Bool) ⊕ (Fin e × Bool) ≃ (Fin e ⊕ Fin e) × Bool where
  toFun
    | .inl (edge, shore) => (if shore then .inr edge else .inl edge, shore)
    | .inr (edge, shore) => (if shore then .inl edge else .inr edge, shore)
  invFun
    | (.inl edge, shore) => if shore then .inr (edge, shore) else .inl (edge, shore)
    | (.inr edge, shore) => if shore then .inl (edge, shore) else .inr (edge, shore)
  left_inv := by rintro (⟨edge, shore⟩ | ⟨edge, shore⟩) <;> cases shore <;> rfl
  right_inv := by rintro ⟨(edge | edge), shore⟩ <;> cases shore <;> rfl

private def doubledDartEquiv (code : RawCode) :
    Dart code ⊕ Dart code ≃ Dart (doubledRawCode code) :=
  (shoreLaneEquiv code.edgeCount).trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))

private theorem doubledDartEquiv_first (code : RawCode) (dart : Dart code) :
    doubledDartEquiv code (.inl dart) = (firstPort dart.2 dart.1, dart.2) := by
  rcases dart with ⟨edge, shore⟩
  cases shore <;> rfl

private theorem doubledDartEquiv_second (code : RawCode) (dart : Dart code) :
    doubledDartEquiv code (.inr dart) = (secondPort dart.2 dart.1, dart.2) := by
  rcases dart with ⟨edge, shore⟩
  cases shore <;> rfl

variable (code : RawCode) (rotation : Equiv.Perm (Dart code))

private abbrev originalMap := toMapCode code rotation
private abbrev parallelMap := (originalMap code rotation).parallelDoubled
private abbrev oldDarts := (originalMap code rotation).dartCount

private def numericDart : Fin (parallelMap code rotation).dartCount ≃ Dart (doubledRawCode code) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (dartEquiv code).symm (dartEquiv code).symm)).trans
    (doubledDartEquiv code)

private theorem numericDart_first (dart : Dart code) :
    numericDart code rotation (Fin.castAdd (oldDarts code rotation) (dartEquiv code dart)) =
      (firstPort dart.2 dart.1, dart.2) := by
  let e : Fin (oldDarts code rotation) ⊕ Fin (oldDarts code rotation) ≃
      Fin (parallelMap code rotation).dartCount := finSumFinEquiv
  change doubledDartEquiv code (Equiv.sumCongr (dartEquiv code).symm (dartEquiv code).symm
    (e.symm (e (.inl (dartEquiv code dart))))) = _
  rw [Equiv.symm_apply_apply]
  change doubledDartEquiv code (.inl ((dartEquiv code).symm (dartEquiv code dart))) = _
  rw [Equiv.symm_apply_apply, doubledDartEquiv_first]

private theorem numericDart_second (dart : Dart code) :
    numericDart code rotation (Fin.natAdd (oldDarts code rotation) (dartEquiv code dart)) =
      (secondPort dart.2 dart.1, dart.2) := by
  let e : Fin (oldDarts code rotation) ⊕ Fin (oldDarts code rotation) ≃
      Fin (parallelMap code rotation).dartCount := finSumFinEquiv
  change doubledDartEquiv code (Equiv.sumCongr (dartEquiv code).symm (dartEquiv code).symm
    (e.symm (e (.inr (dartEquiv code dart))))) = _
  rw [Equiv.symm_apply_apply]
  change doubledDartEquiv code (.inr ((dartEquiv code).symm (dartEquiv code dart))) = _
  rw [Equiv.symm_apply_apply, doubledDartEquiv_second]

private theorem parallel_well : (parallelMap code rotation).WellFormed :=
  (originalMap code rotation).parallelDoubled_wellFormed (toMapCode_wellFormed code rotation)

private noncomputable def newRotation : Equiv.Perm (Dart (doubledRawCode code)) :=
  transportPerm (numericDart code rotation) ((parallelMap code rotation).rotationPermutation (parallel_well code rotation))

private theorem newRotation_numeric (address : Fin (parallelMap code rotation).dartCount) :
    newRotation code rotation (numericDart code rotation address) =
      numericDart code rotation ((parallelMap code rotation).rotation address) := by
  let E := numericDart code rotation
  change E ((parallelMap code rotation).rotation (E.symm (E address))) = _
  exact congrArg (fun index => E ((parallelMap code rotation).rotation index)) (E.symm_apply_apply address)

private theorem newRotation_first (dart : Dart code) :
    newRotation code rotation (firstPort dart.2 dart.1, dart.2) =
      (secondPort dart.2 dart.1, dart.2) := by
  let E := numericDart code rotation
  let address := Fin.castAdd (oldDarts code rotation) (dartEquiv code dart)
  have beginAt := congrArg (newRotation code rotation) (numericDart_first code rotation dart).symm
  have move := newRotation_numeric code rotation address
  have rotate := congrArg E ((originalMap code rotation).parallelDoubled_rotation_first (dartEquiv code dart))
  exact beginAt.trans (move.trans (rotate.trans (numericDart_second code rotation dart)))

private theorem newRotation_second (dart : Dart code) :
    newRotation code rotation (secondPort dart.2 dart.1, dart.2) =
      (firstPort (rotation dart).2 (rotation dart).1, (rotation dart).2) := by
  let E := numericDart code rotation
  let address := Fin.natAdd (oldDarts code rotation) (dartEquiv code dart)
  let first (q : Fin (oldDarts code rotation)) := E (Fin.castAdd (oldDarts code rotation) q)
  have beginAt := congrArg (newRotation code rotation) (numericDart_second code rotation dart).symm
  have move := newRotation_numeric code rotation address
  have rotate := congrArg E ((originalMap code rotation).parallelDoubled_rotation_second (dartEquiv code dart))
  have oldRotate := congrArg first (toMapCode_rotation_dart code rotation dart)
  exact beginAt.trans (move.trans (rotate.trans (oldRotate.trans (numericDart_first code rotation (rotation dart)))))

private theorem newRotation_row (shore : Bool) (original : Row code.edgeCount)
    (law : ∀ i : Fin original.ports.length,
      rotation (original.ports.get i, shore) = (original.nextPort i, shore))
    (index : Fin (doubledRow shore original).ports.length) :
    newRotation code rotation ((doubledRow shore original).ports.get index, shore) =
      ((doubledRow shore original).nextPort index, shore) := by
  obtain ⟨old, first | second⟩ := index_cases shore original index
  · rw [first, get_firstIndex, next_firstIndex]
    exact newRotation_first code rotation (original.ports.get old, shore)
  · rw [second, get_secondIndex, next_secondIndex]
    have action := newRotation_second code rotation (original.ports.get old, shore)
    rw [law old] at action
    exact action

private theorem newRotation_matches (compatible : RotationMatches code rotation) :
    RotationMatches (doubledRawCode code) (newRotation code rotation) := by
  constructor
  · intro row member index
    obtain ⟨original, occurs, rfl⟩ := List.mem_map.mp member
    exact newRotation_row code rotation false original (compatible.1 original occurs) index
  · intro row member index
    obtain ⟨original, occurs, rfl⟩ := List.mem_map.mp member
    exact newRotation_row code rotation true original (compatible.2 original occurs) index

private theorem flip_reverses_strands (dart : Dart code) :
    (secondPort (flipDart dart).2 (flipDart dart).1, (flipDart dart).2) =
      (flipDart (code := doubledRawCode code) (firstPort dart.2 dart.1, dart.2)) ∧
    (firstPort (flipDart dart).2 (flipDart dart).1, (flipDart dart).2) =
      (flipDart (code := doubledRawCode code) (secondPort dart.2 dart.1, dart.2)) := by
  rcases dart with ⟨edge, shore⟩
  cases shore <;> exact ⟨rfl, rfl⟩

private theorem numericDart_pairing (dart : Fin (parallelMap code rotation).dartCount) :
    numericDart code rotation ((parallelMap code rotation).pairing dart) =
      flipDart (numericDart code rotation dart) := by
  let e : Fin (oldDarts code rotation) ⊕ Fin (oldDarts code rotation) ≃
      Fin (parallelMap code rotation).dartCount := finSumFinEquiv
  obtain ⟨address, rfl⟩ := e.surjective dart
  cases address with
  | inl address =>
    obtain ⟨d, rfl⟩ := (dartEquiv code).surjective address
    let E := numericDart code rotation
    let second (q : Fin (oldDarts code rotation)) := E (Fin.natAdd (oldDarts code rotation) q)
    have pair := congrArg E ((originalMap code rotation).parallelDoubled_pairing_first (dartEquiv code d))
    have oldPair := congrArg second (toMapCode_pairing_dart code rotation d)
    have next := numericDart_second code rotation (flipDart d)
    have flip := (flip_reverses_strands code d).1
    exact pair.trans (oldPair.trans (next.trans (flip.trans (congrArg flipDart (numericDart_first code rotation d).symm))))
  | inr address =>
    obtain ⟨d, rfl⟩ := (dartEquiv code).surjective address
    let E := numericDart code rotation
    let first (q : Fin (oldDarts code rotation)) := E (Fin.castAdd (oldDarts code rotation) q)
    have pair := congrArg E ((originalMap code rotation).parallelDoubled_pairing_second (dartEquiv code d))
    have oldPair := congrArg first (toMapCode_pairing_dart code rotation d)
    have next := numericDart_first code rotation (flipDart d)
    have flip := (flip_reverses_strands code d).2
    exact pair.trans (oldPair.trans (next.trans (flip.trans (congrArg flipDart (numericDart_second code rotation d).symm))))

private noncomputable def mapIsomorphism :
    MapCode.Isomorphism (parallelMap code rotation) (toMapCode (doubledRawCode code) (newRotation code rotation)) where
  dartEquiv := (numericDart code rotation).trans (dartEquiv (doubledRawCode code))
  rotation_commutes := by
    intro dart
    let G := dartEquiv (doubledRawCode code)
    let E := numericDart code rotation
    change G (E ((parallelMap code rotation).rotation dart)) =
      G (newRotation code rotation (G.symm (G (E dart))))
    exact congrArg G ((newRotation_numeric code rotation dart).symm.trans
      (congrArg (newRotation code rotation) (G.symm_apply_apply (E dart)).symm))
  pairing_commutes := by
    intro dart
    let G := dartEquiv (doubledRawCode code)
    let E := numericDart code rotation
    change G (E ((parallelMap code rotation).pairing dart)) = G (flipDart (G.symm (G (E dart))))
    exact congrArg G ((numericDart_pairing code rotation dart).trans
      (congrArg flipDart (G.symm_apply_apply (E dart)).symm))

/-- The doubled code of a plane code with each edge used once on each side is plane. -/
theorem doubledRawCode_isPlane (code : RawCode)
    (left : ∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1)
    (right : ∀ edge : Fin code.edgeCount, (sidePorts code.right).count edge = 1)
    (plane : code.IsPlane) : (doubledRawCode code).IsPlane := by
  obtain ⟨r, matched, planar⟩ := (isPlane_iff_exists_mapIsPlanar_of_incidence code left right).mp plane
  have doublePlanar := (originalMap code r).parallelDoubled_hasTotalGenus planar
  exact (isPlane_iff_exists_mapIsPlanar_of_incidence (doubledRawCode code)
    (doubledRows_incidence false code.left left) (doubledRows_incidence true code.right right)).mpr
      ⟨newRotation code r, newRotation_matches code r matched, (mapIsomorphism code r).isPlanar_iff.mp doublePlanar⟩

end SymPlGH.Bridge.CaiFuDoubledIncidence
