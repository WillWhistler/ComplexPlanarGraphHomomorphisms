module

public import SymPlGH.Source.Map.MapGeneratedComponents
public import SymPlGH.Source.Map.MapModTwoEdgeDimension
public import SymPlGH.Source.Permutation.PermutationOrbitSum

/-!
# Simultaneous parallel doubling of a finite rotation system

The two new darts over each old dart are adjacent at their vertex.
The edge involution reverses the order of the two strands. The first
strand traces the old faces, and the second traces the new digons.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Permutation

variable {α : Type*}

def doubleRotation (rotation : α → α) : α ⊕ α → α ⊕ α
  | .inl dart => .inr dart
  | .inr dart => .inl (rotation dart)

def doublePairing (pairing : α → α) : α ⊕ α → α ⊕ α
  | .inl dart => .inr (pairing dart)
  | .inr dart => .inl (pairing dart)

private def doubleRotationPerm (rotation : Equiv.Perm α) : Equiv.Perm (α ⊕ α) where
  toFun := doubleRotation rotation
  invFun := fun dart => match dart with
    | .inl dart => .inr (rotation.symm dart)
    | .inr dart => .inl dart
  left_inv := by intro dart; cases dart <;> simp [doubleRotation]
  right_inv := by intro dart; cases dart <;> simp [doubleRotation]

abbrev doubleDart (n : ℕ) :=
  (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))

/-- The numeric map with two adjacent strands at every old dart. -/
def parallelDoubled (code : MapCode) : MapCode where
  dartCount := code.dartCount + code.dartCount
  rotation dart := (doubleDart code.dartCount)
    (doubleRotation code.rotation ((doubleDart code.dartCount).symm dart))
  pairing dart := (doubleDart code.dartCount)
    (doublePairing code.pairing ((doubleDart code.dartCount).symm dart))

/-- Doubling every edge keeps a map well formed. -/
theorem parallelDoubled_wellFormed (code : MapCode) (well : code.WellFormed) : code.parallelDoubled.WellFormed := by
  let e := doubleDart code.dartCount
  refine ⟨((e.symm.trans (doubleRotationPerm (code.rotationPermutation well))).trans e).bijective, ?_, ?_⟩
  · intro dart
    obtain ⟨p, rfl⟩ := e.surjective dart
    change e (doublePairing code.pairing (e.symm (e (doublePairing code.pairing (e.symm (e p)))))) = e p
    simp only [Equiv.symm_apply_apply]
    rcases p with dart | dart
    · simp [doublePairing, well.2.1 dart]
    · simp [doublePairing, well.2.1 dart]
  · intro dart equal
    obtain ⟨p, rfl⟩ := e.surjective dart
    change e (doublePairing code.pairing (e.symm (e p))) = e p at equal
    rw [Equiv.symm_apply_apply] at equal
    have same := e.injective equal
    cases p <;> simp [doublePairing] at same

private theorem doubleRotation_step (rotation : Equiv.Perm α) (dart : α) :
    Relation.EqvGen (OrbitStep (doubleRotationPerm rotation)) (.inl dart) (.inl (rotation dart)) := by
  refine Relation.EqvGen.trans _ (.inr dart) _ ?_ ?_
  · apply Relation.EqvGen.rel
    rfl
  · apply Relation.EqvGen.rel
    rfl

private theorem doubleRotation_project [Finite α] (rotation : Equiv.Perm α)
    {first last : α ⊕ α} (same : (doubleRotationPerm rotation).SameCycle first last) :
    rotation.SameCycle (first.elim id id) (last.elim id id) := by
  apply (eqvGen_orbitStep_iff_sameCycle rotation _ _).mp
  apply eqvGen_map_of_rel (Sum.elim id id) (sourceRelation := OrbitStep (doubleRotationPerm rotation))
    (targetRelation := OrbitStep rotation) _ ((eqvGen_orbitStep_iff_sameCycle _ _ _).mpr same)
  intro source target step
  change doubleRotation rotation source = target at step
  subst target
  cases source
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ rfl

private theorem doubleRotation_lift [Finite α] (rotation : Equiv.Perm α) {first last : α}
    (same : rotation.SameCycle first last) :
    (doubleRotationPerm rotation).SameCycle (.inl first) (.inl last) := by
  apply (eqvGen_orbitStep_iff_sameCycle (doubleRotationPerm rotation) _ _).mp
  apply eqvGen_map_of_rel Sum.inl (sourceRelation := OrbitStep rotation)
    (targetRelation := OrbitStep (doubleRotationPerm rotation)) _ ((eqvGen_orbitStep_iff_sameCycle _ _ _).mpr same)
  intro source target step
  change rotation source = target at step
  subst target
  exact doubleRotation_step rotation source

private noncomputable def doubleRotationQuotientEquiv [Finite α] (rotation : Equiv.Perm α) :
    OrbitQuotient (doubleRotationPerm rotation) ≃ OrbitQuotient rotation where
  toFun := Quotient.lift (fun dart => ⟦dart.elim id id⟧)
    (fun _ _ same => Quotient.sound (doubleRotation_project rotation same))
  invFun := Quotient.lift (fun dart => ⟦Sum.inl dart⟧)
    (fun _ _ same => Quotient.sound (doubleRotation_lift rotation same))
  left_inv quotient := by
    refine Quotient.inductionOn quotient ?_
    intro dart
    cases dart with
    | inl dart => rfl
    | inr dart =>
      apply Quotient.sound
      exact (eqvGen_orbitStep_iff_sameCycle (doubleRotationPerm rotation) _ _).mp
        (Relation.EqvGen.rel _ _ rfl)
  right_inv quotient := Quotient.inductionOn quotient (fun _ => rfl)

/-- Parallel doubling keeps the vertices. -/
theorem parallelDoubled_vertexCount (code : MapCode) (well : code.WellFormed) :
    code.parallelDoubled.vertexCount = code.vertexCount := by
  let R := code.rotationPermutation well
  let newWell := code.parallelDoubled_wellFormed well
  rw [code.parallelDoubled.vertexCount_eq_orbitCount newWell, code.vertexCount_eq_orbitCount well]
  calc
    _ = orbitCount (doubleRotationPerm R) := by
      symm
      apply orbitCount_conj_equiv (doubleDart code.dartCount)
      intro dart
      change (doubleDart code.dartCount) (doubleRotation code.rotation dart) =
        (doubleDart code.dartCount) (doubleRotation code.rotation
          ((doubleDart code.dartCount).symm ((doubleDart code.dartCount) dart)))
      rw [Equiv.symm_apply_apply]
    _ = _ := orbitCount_eq_of_orbitQuotient_equiv (doubleRotationQuotientEquiv R)

/-- Parallel doubling adds one face per edge. -/
theorem parallelDoubled_faceCount (code : MapCode) (well : code.WellFormed) :
    code.parallelDoubled.faceCount = code.faceCount + code.edgeCount := by
  let R := code.facePermutation well
  let A := code.pairingPermutation well
  let newWell := code.parallelDoubled_wellFormed well
  have pairCount : orbitCount A = code.edgeCount := by
    have count := code.two_mul_pairingOrbitCount_eq_dartCount well
    change 2 * orbitCount A = code.dartCount at count
    unfold edgeCount
    omega
  rw [code.parallelDoubled.faceCount_eq_orbitCount newWell, code.faceCount_eq_orbitCount well, ← pairCount]
  calc
    _ = orbitCount (Equiv.Perm.sumCongr R A) := by
      symm
      apply orbitCount_conj_equiv (doubleDart code.dartCount)
      intro dart
      let e := doubleDart code.dartCount
      change e (Equiv.Perm.sumCongr R A dart) = e (doubleRotation code.rotation
        (e.symm (e (doublePairing code.pairing (e.symm (e dart))))))
      simp only [Equiv.symm_apply_apply]
      cases dart <;> rfl
    _ = _ := orbitCount_sumCongr R A

/-- Parallel doubling doubles the edges. -/
theorem parallelDoubled_edgeCount (code : MapCode) (well : code.WellFormed) :
    code.parallelDoubled.edgeCount = code.edgeCount + code.edgeCount := by
  obtain ⟨n, hn⟩ := code.dartCount_even well
  change (code.dartCount + code.dartCount) / 2 = code.dartCount / 2 + code.dartCount / 2
  omega

private theorem rotation_address (code : MapCode) (dart : Fin code.dartCount ⊕ Fin code.dartCount) :
    code.parallelDoubled.rotation (doubleDart code.dartCount dart) =
      doubleDart code.dartCount (doubleRotation code.rotation dart) := by
  let e := doubleDart code.dartCount
  change e (doubleRotation code.rotation (e.symm (e dart))) = _
  rw [Equiv.symm_apply_apply]

private theorem pairing_address (code : MapCode) (dart : Fin code.dartCount ⊕ Fin code.dartCount) :
    code.parallelDoubled.pairing (doubleDart code.dartCount dart) =
      doubleDart code.dartCount (doublePairing code.pairing dart) := by
  let e := doubleDart code.dartCount
  change e (doublePairing code.pairing (e.symm (e dart))) = _
  rw [Equiv.symm_apply_apply]

/-- In the doubled map, the first copy of a dart rotates to its second copy. -/
theorem parallelDoubled_rotation_first (code : MapCode) (dart : Fin code.dartCount) :
    code.parallelDoubled.rotation (Fin.castAdd code.dartCount dart) = Fin.natAdd code.dartCount dart :=
  rotation_address code (.inl dart)

/-- In the doubled map, the second copy of a dart rotates to the first copy of its rotation. -/
theorem parallelDoubled_rotation_second (code : MapCode) (dart : Fin code.dartCount) :
    code.parallelDoubled.rotation (Fin.natAdd code.dartCount dart) =
      Fin.castAdd code.dartCount (code.rotation dart) :=
  rotation_address code (.inr dart)

/-- In the doubled map, the first copy of a dart is paired with the second copy of its mate. -/
theorem parallelDoubled_pairing_first (code : MapCode) (dart : Fin code.dartCount) :
    code.parallelDoubled.pairing (Fin.castAdd code.dartCount dart) =
      Fin.natAdd code.dartCount (code.pairing dart) :=
  pairing_address code (.inl dart)

/-- In the doubled map, the second copy of a dart is paired with the first copy of its mate. -/
theorem parallelDoubled_pairing_second (code : MapCode) (dart : Fin code.dartCount) :
    code.parallelDoubled.pairing (Fin.natAdd code.dartCount dart) =
      Fin.castAdd code.dartCount (code.pairing dart) :=
  pairing_address code (.inr dart)

private noncomputable def parallelDoubledComponentEquiv (code : MapCode) :
    code.parallelDoubled.ComponentQuotient ≃ code.ComponentQuotient := by
  let e := doubleDart code.dartCount
  let project (dart : Fin code.parallelDoubled.dartCount) := (e.symm dart).elim id id
  let select (dart : Fin code.dartCount) := e (.inl dart)
  have project_address (dart : Fin code.dartCount ⊕ Fin code.dartCount) :
      project (e dart) = dart.elim id id := by
    change (e.symm (e dart)).elim id id = _
    rw [Equiv.symm_apply_apply]
  have forward (source target : Fin code.parallelDoubled.dartCount)
      (step : code.parallelDoubled.ComponentStep source target) :
      Relation.EqvGen code.ComponentStep (project source) (project target) := by
    obtain ⟨dart, rfl⟩ := e.surjective source
    rcases step with turn | edge
    · subst target
      rw [rotation_address, project_address, project_address]
      cases dart
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · subst target
      rw [pairing_address, project_address, project_address]
      cases dart <;> exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  have lanes (dart : Fin code.dartCount) :
      Relation.EqvGen code.parallelDoubled.ComponentStep (select dart) (e (.inr dart)) :=
    Relation.EqvGen.rel _ _ (Or.inl (rotation_address code (.inl dart)))
  have backward (source target : Fin code.dartCount) (step : code.ComponentStep source target) :
      Relation.EqvGen code.parallelDoubled.ComponentStep (select source) (select target) := by
    rcases step with turn | edge
    · subst target
      exact Relation.EqvGen.trans _ (e (.inr source)) _ (lanes source)
        (Relation.EqvGen.rel _ _ (Or.inl (rotation_address code (.inr source))))
    · subst target
      exact Relation.EqvGen.trans _ (e (.inr (code.pairing source))) _
        (Relation.EqvGen.rel _ _ (Or.inr (pairing_address code (.inl source))))
        (Relation.EqvGen.symm _ _ (lanes (code.pairing source)))
  refine {
    toFun := Quotient.lift (fun dart => ⟦project dart⟧)
      (fun _ _ path => Quotient.sound (eqvGen_map_of_rel project forward path))
    invFun := Quotient.lift (fun dart => ⟦select dart⟧)
      (fun _ _ path => Quotient.sound (eqvGen_map_of_rel select backward path))
    left_inv := ?_
    right_inv := ?_ }
  · intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    obtain ⟨side, rfl⟩ := e.surjective dart
    change (⟦select (project (e side))⟧ : code.parallelDoubled.ComponentQuotient) = ⟦e side⟧
    rw [project_address]
    cases side with
    | inl dart => rfl
    | inr dart => exact Quotient.sound (lanes dart)
  · intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    change (⟦project (e (.inl dart))⟧ : code.ComponentQuotient) = ⟦dart⟧
    rw [project_address]
    rfl

/-- Parallel doubling keeps the components. -/
theorem parallelDoubled_componentCount (code : MapCode) (well : code.WellFormed) :
    code.parallelDoubled.componentCount = code.componentCount := by
  rw [code.parallelDoubled.componentCount_eq_natCard_componentQuotient (code.parallelDoubled_wellFormed well),
    code.componentCount_eq_natCard_componentQuotient well]
  exact Nat.card_congr (parallelDoubledComponentEquiv code)

/-- Doubling every edge keeps the total genus. -/
theorem parallelDoubled_hasTotalGenus (code : MapCode) {genus : ℕ} (plane : code.HasTotalGenus genus) :
    code.parallelDoubled.HasTotalGenus genus := by
  obtain ⟨well, euler⟩ := plane
  refine ⟨code.parallelDoubled_wellFormed well, ?_⟩
  unfold eulerCharacteristic at euler ⊢
  rw [code.parallelDoubled_vertexCount well, code.parallelDoubled_faceCount well,
    code.parallelDoubled_edgeCount well, code.parallelDoubled_componentCount well]
  push_cast
  omega

end SymPlGH.Source.MapCode
