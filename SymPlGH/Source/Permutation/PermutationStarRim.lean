module

public import SymPlGH.Source.Permutation.PermutationFirstReturnExistence
public import SymPlGH.Source.Permutation.PermutationFirstReturnOrbitCount
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import Mathlib.Tactic

/-!
# Rims around independent stars in a combinatorial map

The selected centre vertices form an independent set. Each centre
dart contributes one rim edge between its opposite vertex and the
opposite vertex of its cyclic successor. An old Peripheral dart gets
its two new occurrences immediately before and after it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm
open scoped Classical

variable {D : Type*}

/-- The selected complete rotations have no edge between them. -/
structure StarRim (P : PermutationSystem D) where
  centre : D → Prop
  rotates (d : D) : centre (P.left d) ↔ centre d
  apart (d : D) : centre d → ¬ centre (P.right d)
  pairTwice : Function.Involutive P.right

namespace StarRim

variable {P : PermutationSystem D} (R : StarRim P)

/-- The darts at star centres. -/
abbrev Active := {d // R.centre d}
/-- The darts of the rim expansion: the old darts and an outgoing and incoming dart for each active
    dart. -/
abbrev Darts := D ⊕ (R.Active ⊕ R.Active)

/-- An old dart in the rim expansion. -/
abbrev old (d : D) : R.Darts := .inl d
/-- The outgoing rim dart of an active dart. -/
abbrev outgoing (a : R.Active) : R.Darts := .inr (.inl a)
/-- The incoming rim dart of an active dart. -/
abbrev incoming (a : R.Active) : R.Darts := .inr (.inr a)

/-- The rotation restricted to the active darts. -/
def activeTurn : Perm R.Active := P.left.subtypePerm R.rotates

/-- The active turn is the left permutation. -/
@[simp] theorem activeTurn_val (a : R.Active) : (R.activeTurn a).val = P.left a.val := rfl

/-- A dart is Peripheral when its mate is at a star centre. -/
def Peripheral (d : D) : Prop := R.centre (P.right d)

/-- The mate of an active dart is Peripheral. -/
@[simp] theorem peripheral_mate (a : R.Active) : R.Peripheral (P.right a.val) := by
  simpa only [Peripheral, R.pairTwice a.val] using a.property

/-- Centre darts are not Peripheral. -/
@[simp] theorem centre_not_peripheral (a : R.Active) : ¬ R.Peripheral a.val :=
  R.apart _ a.property

/-- The first dart in the expansion at a dart: its outgoing rim dart if Peripheral, otherwise
    itself. -/
def firstAt (d : D) : R.Darts :=
  if h : R.Peripheral d then R.outgoing ⟨P.right d,h⟩ else R.old d

/-- The last dart in the expansion at a dart: its incoming rim dart if Peripheral, otherwise
    itself. -/
def lastAt (d : D) : R.Darts :=
  if h : R.Peripheral d then R.incoming ⟨P.right d,h⟩ else R.old d

def forward : R.Darts → R.Darts
  | .inl d => if h : R.Peripheral d then R.incoming ⟨P.right d,h⟩ else R.firstAt (P.left d)
  | .inr (.inl a) => R.old (P.right a.val)
  | .inr (.inr a) => R.firstAt (P.left (P.right a.val))

def backward : R.Darts → R.Darts
  | .inl d => if h : R.Peripheral d then R.outgoing ⟨P.right d,h⟩ else R.lastAt (P.left.symm d)
  | .inr (.inl a) => R.lastAt (P.left.symm (P.right a.val))
  | .inr (.inr a) => R.old (P.right a.val)

theorem firstAt_mate (a : R.Active) : R.firstAt (P.right a.val) = R.outgoing a := by
  simp only [firstAt, dite_eq_left (R.peripheral_mate a)]
  exact congrArg R.outgoing (Subtype.ext (R.pairTwice a.val))

theorem lastAt_mate (a : R.Active) : R.lastAt (P.right a.val) = R.incoming a := by
  simp only [lastAt, dite_eq_left (R.peripheral_mate a)]
  exact congrArg R.incoming (Subtype.ext (R.pairTwice a.val))

theorem backward_firstAt (d : D) :
    R.backward (R.firstAt d) = R.lastAt (P.left.symm d) := by
  by_cases near : R.Peripheral d
  · simp only [firstAt, dite_eq_left near, backward, R.pairTwice d]
  · simp only [firstAt, dite_eq_right near, backward]

theorem forward_lastAt (d : D) :
    R.forward (R.lastAt d) = R.firstAt (P.left d) := by
  by_cases near : R.Peripheral d
  · simp only [lastAt, dite_eq_left near, forward, R.pairTwice d]
  · simp only [lastAt, dite_eq_right near, forward]

/-- Each added pair of occurrences belongs to the old opposite vertex. -/
def rotation : Perm R.Darts where
  toFun := R.forward
  invFun := R.backward
  left_inv := by
    rintro (d | (a | a))
    · by_cases near : R.Peripheral d
      · simp only [forward, dite_eq_left near, backward, R.pairTwice d]
      · simp only [forward, dite_eq_right near, R.backward_firstAt, symm_apply_apply, lastAt]
    · simp only [forward, backward, dite_eq_left (R.peripheral_mate a)]
      exact congrArg R.outgoing (Subtype.ext (R.pairTwice a.val))
    · simpa only [forward,R.backward_firstAt,symm_apply_apply] using R.lastAt_mate a
  right_inv := by
    rintro (d | (a | a))
    · by_cases near : R.Peripheral d
      · simp only [backward, dite_eq_left near, forward, R.pairTwice d]
      · simp only [backward, dite_eq_right near, R.forward_lastAt, apply_symm_apply, firstAt]
    · simpa only [backward,R.forward_lastAt,apply_symm_apply] using R.firstAt_mate a
    · simp only [backward, forward, dite_eq_left (R.peripheral_mate a)]
      exact congrArg R.incoming (Subtype.ext (R.pairTwice a.val))

/-- The out end of a rim edge and the in end at the next centre
incidence share one edge. -/
def pairing : Perm R.Darts :=
  Equiv.sumCongr P.right
    ((Equiv.sumCongr R.activeTurn R.activeTurn.symm).trans (Equiv.sumComm _ _))

/-- The permutation system of the rim expansion. -/
def expanded : PermutationSystem R.Darts := ⟨R.rotation, R.pairing⟩

/-- The rim pairing acts on old darts as the pairing. -/
@[simp] theorem pairing_old (d : D) : R.pairing (R.old d) = R.old (P.right d) := rfl

/-- The rim pairing sends an outgoing dart to the next incoming dart. -/
@[simp] theorem pairing_outgoing (a : R.Active) :
    R.pairing (R.outgoing a) = R.incoming (R.activeTurn a) := rfl

/-- The rim pairing sends an incoming dart to the previous outgoing dart. -/
@[simp] theorem pairing_incoming (a : R.Active) :
    R.pairing (R.incoming a) = R.outgoing (R.activeTurn.symm a) := rfl

/-- The star rim pairing is an involution. -/
theorem pairing_involutive : Function.Involutive R.pairing := by
  rintro (d | (a | a))
  · exact congrArg R.old (R.pairTwice d)
  · simp only [R.pairing_outgoing, R.pairing_incoming, symm_apply_apply]
  · simp only [R.pairing_incoming, R.pairing_outgoing, apply_symm_apply]

/-- The star rim pairing has no fixed points. -/
theorem pairing_fixedPointFree (h : ∀ d, P.right d ≠ d) (z : R.Darts) : R.pairing z ≠ z := by
  rcases z with d | (a | a)
  · exact fun eq => h d (Sum.inl.inj eq)
  · exact fun eq => Sum.inr_ne_inl (Sum.inr.inj eq)
  · exact fun eq => Sum.inl_ne_inr (Sum.inr.inj eq)

/-- The star rim rotation sends a Peripheral old dart to the incoming dart of its mate. -/
theorem rotation_old_near {d : D} (near : R.Peripheral d) :
    R.rotation (R.old d) = R.incoming ⟨P.right d,near⟩ := dite_eq_left near

/-- The rim rotation sends an old dart to the first dart at its successor. -/
theorem rotation_old_far {d : D} (far : ¬ R.Peripheral d) :
    R.rotation (R.old d) = R.firstAt (P.left d) := dite_eq_right far

/-- The star rim rotation sends an outgoing dart to the old dart of its mate. -/
@[simp] theorem rotation_outgoing (a : R.Active) : R.rotation (R.outgoing a) = R.old (P.right a.val) := rfl

/-- The star rim rotation sends an incoming dart to the first dart at the next vertex. -/
@[simp] theorem rotation_incoming (a : R.Active) :
    R.rotation (R.incoming a) = R.firstAt (P.left (P.right a.val)) := rfl

/-- Forget the new darts, keeping the incident vertex of each. -/
def originalDart : R.Darts → D
  | .inl d => d
  | .inr (.inl a) | .inr (.inr a) => P.right a.val

/-- The original dart of a first dart is the dart. -/
@[simp] theorem originalDart_firstAt (d : D) : R.originalDart (R.firstAt d) = d := by
  by_cases near : R.Peripheral d
  · simpa only [firstAt, dite_eq_left near, originalDart] using R.pairTwice d
  · simp only [firstAt, dite_eq_right near, originalDart]


private theorem rotation_old_mate (a : R.Active) :
    R.rotation (R.old (P.right a.val)) = R.incoming a := by
  rw [R.rotation_old_near (R.peripheral_mate a)]
  exact congrArg R.incoming (Subtype.ext (R.pairTwice a.val))

private theorem firstAt_near {d : D} (near : R.Peripheral d) :
    R.firstAt d = R.outgoing ⟨P.right d,near⟩ := dite_eq_left near

private theorem firstAt_far {d : D} (far : ¬ R.Peripheral d) :
    R.firstAt d = R.old d := dite_eq_right far

private theorem rotation_firstAt_near {d : D} (near : R.Peripheral d) :
    R.rotation (R.firstAt d) = R.old d := by
  rw [R.firstAt_near near, R.rotation_outgoing]
  exact congrArg R.old (R.pairTwice d)

private theorem vertexReturn :
    FirstReturnOnEmbedding R.rotation P.left R.old := by
  intro d
  by_cases near : R.Peripheral d <;> by_cases nextNear : R.Peripheral (P.left d)
  · refine ⟨3, by decide, ?_, ?_⟩
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, R.rotation_old_near near,
        R.rotation_incoming, R.pairTwice d, R.rotation_firstAt_near nextNear]
    · intro step pos bound e
      interval_cases step
      · rw [pow_one,R.rotation_old_near near]
        exact Sum.inr_ne_inl
      · simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply,R.rotation_old_near near,R.rotation_incoming,
          R.pairTwice d,R.firstAt_near nextNear]
        exact Sum.inr_ne_inl
  · refine ⟨2, by decide, ?_, ?_⟩
    · simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply,R.rotation_old_near near,R.rotation_incoming,
        R.pairTwice d,R.firstAt_far nextNear]
    · intro step pos bound e
      interval_cases step
      rw [pow_one,R.rotation_old_near near]
      exact Sum.inr_ne_inl
  · refine ⟨2, by decide, ?_, ?_⟩
    · simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply,R.rotation_old_far near,
        R.rotation_firstAt_near nextNear]
    · intro step pos bound e
      interval_cases step
      rw [pow_one,R.rotation_old_far near,R.firstAt_near nextNear]
      exact Sum.inr_ne_inl
  · exact ⟨1, by decide, by rw [pow_one,R.rotation_old_far near,R.firstAt_far nextNear], by omega⟩

private theorem cycle_step {A : Type*} (perm : Equiv.Perm A) (a : A) :
    perm.SameCycle a (perm a) :=
  sameCycle_apply_right.mpr (SameCycle.refl _ _)

private theorem rotation_projects (d : R.Darts) :
    R.rotation.SameCycle d (R.old (R.originalDart d)) := by
  rcases d with d | (a | a)
  · exact SameCycle.refl _ _
  · exact cycle_step R.rotation (R.outgoing a)
  · change R.rotation.SameCycle (R.incoming a) (R.old (P.right a.val))
    rw [← R.rotation_old_mate a]
    exact (cycle_step R.rotation _).symm

/-- Two rim darts share a rotation cycle exactly when their original darts do. -/
theorem rotation_sameCycle_iff [Finite D] (a b : R.Darts) :
    R.rotation.SameCycle a b ↔ P.left.SameCycle (R.originalDart a) (R.originalDart b) := by
  have first := R.rotation_projects a
  have second := R.rotation_projects b
  have read := R.vertexReturn.sameCycle_iff _ _ _ Sum.inl_injective (R.originalDart a) (R.originalDart b)
  exact ⟨fun same => read.mp (first.symm.trans (same.trans second)),
    fun same => first.trans ((read.mpr same).trans second.symm)⟩

/-- The star rim rotation has as many orbits as the left permutation. -/
theorem orbitCount_rotation [Fintype D] [DecidableEq D] :
    orbitCount R.rotation = orbitCount P.left :=
  R.vertexReturn.orbitCount_eq_of_cover Sum.inl_injective (fun d => ⟨R.originalDart d,R.rotation_projects d⟩)


local notation "oldFace" => (P.left * P.right)

/-- The face permutation of the rim expansion. -/
def face : Perm R.Darts := R.rotation * R.pairing

/-- The darts not at star centres. -/
abbrev Retained := {d // ¬ R.centre d}

private theorem originalFace_centre (d : D) : R.centre (oldFace d) ↔ R.Peripheral d :=
  R.rotates (P.right d)

private theorem originalFace_leaves (a : R.Active) : ¬ R.centre (oldFace a.val) :=
  fun next => R.centre_not_peripheral a ((R.originalFace_centre a.val).mp next)

private theorem original_face_orbit_count [Fintype D] [DecidableEq D] {next : Perm R.Retained}
    (returned : FirstReturnOnEmbedding oldFace next Subtype.val) :
    orbitCount oldFace = orbitCount next := by
  apply returned.orbitCount_eq_of_cover Subtype.val_injective
  intro d
  by_cases inner : R.centre d
  · exact ⟨⟨oldFace d,R.originalFace_leaves ⟨d,inner⟩⟩,cycle_step _ d⟩
  · exact ⟨⟨d,inner⟩,SameCycle.refl _ _⟩

private theorem retained_next_far {next : Perm R.Retained}
    (returned : FirstReturnOnEmbedding oldFace next Subtype.val) (d : R.Retained)
    (far : ¬ R.Peripheral d.val) : (next d).val = oldFace d.val := by
  obtain ⟨n,positive,arrive,avoid⟩ := returned d
  have outside : ¬ R.centre (oldFace d.val) := mt (R.originalFace_centre d.val).mp far
  have length : n = 1 := by
    by_contra early
    exact avoid 1 (by decide) (by omega) ⟨oldFace d.val,outside⟩ (by rw [pow_one])
  simpa only [length,pow_one] using arrive.symm

private theorem retained_next_near {next : Perm R.Retained}
    (returned : FirstReturnOnEmbedding oldFace next Subtype.val) (d : R.Retained)
    (near : R.Peripheral d.val) : (next d).val = oldFace (oldFace d.val) := by
  obtain ⟨n,positive,arrive,avoid⟩ := returned d
  have inner := (R.originalFace_centre d.val).mpr near
  have outside := R.originalFace_leaves ⟨oldFace d.val,inner⟩
  have lower : 1 < n := by
    by_contra early
    have length : n = 1 := by omega
    rw [length,pow_one] at arrive
    exact (next d).property (arrive ▸ inner)
  have length : n = 2 := by
    by_contra early
    apply avoid 2 (by decide) (by omega) ⟨oldFace (oldFace d.val),outside⟩
    rw [pow_two,Equiv.Perm.mul_apply]
  simpa only [length,pow_two,Equiv.Perm.mul_apply] using arrive.symm

private def liftFace (d : R.Retained) : R.Darts := R.firstAt d.val

private theorem liftFace_injective : Function.Injective R.liftFace := by
  intro d e same
  apply Subtype.ext
  change R.firstAt d.val = R.firstAt e.val at same
  simpa only [R.originalDart_firstAt] using congrArg R.originalDart same

private theorem faceLift_step {next : Perm R.Retained}
    (returned : FirstReturnOnEmbedding oldFace next Subtype.val) (d : R.Retained) :
    R.face (R.liftFace d) = R.liftFace (next d) := by
  change R.rotation (R.pairing (R.firstAt d.val)) = R.firstAt (next d).val
  by_cases near : R.Peripheral d.val
  · rw [R.firstAt_near near,R.pairing_outgoing,R.rotation_incoming,R.activeTurn_val,
      R.retained_next_near returned d near]
    rfl
  · have mateFar : ¬ R.Peripheral (P.right d.val) := fun h => d.property (R.pairTwice d.val ▸ h)
    rw [R.firstAt_far near,R.pairing_old,R.rotation_old_far mateFar,R.retained_next_far returned d near]
    rfl

private theorem faceReturn {next : Perm R.Retained}
    (returned : FirstReturnOnEmbedding oldFace next Subtype.val) :
    FirstReturnOnEmbedding R.face next R.liftFace := by
  intro d
  exact ⟨1,by decide,by rw [pow_one,R.faceLift_step returned],by omega⟩

private theorem face_innerOld (a : R.Active) :
    R.face (R.old a.val) = R.incoming a :=
  R.rotation_old_mate a

private theorem face_innerIn (a : R.Active) :
    R.face (R.incoming a) = R.old (P.right (R.activeTurn.symm a).val) := rfl

private theorem face_innerMate (a : R.Active) :
    R.face (R.old (P.right (R.activeTurn.symm a).val)) = R.old a.val := by
  change R.rotation (R.old (P.right (P.right (R.activeTurn.symm a).val))) = R.old a.val
  rw [R.pairTwice (R.activeTurn.symm a).val,R.rotation_old_far (R.centre_not_peripheral _),
    ← R.activeTurn_val, apply_symm_apply,R.firstAt_far (R.centre_not_peripheral a)]

private theorem triangle_cycle [Finite D] {d : R.Darts} (a : R.Active)
    (same : R.face.SameCycle (R.old a.val) d) :
    d = R.old a.val ∨ d = R.incoming a ∨ d = R.old (P.right (R.activeTurn.symm a).val) := by
  have period : (R.face^3) (R.old a.val) = R.old a.val := by
    simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply,R.face_innerOld,R.face_innerIn,R.face_innerMate]
  have periodic (k : ℕ) : (R.face^(3*k)) (R.old a.val) = R.old a.val := by
    rw [pow_mul]
    exact pow_apply_eq_self_of_apply_eq_self period k
  obtain ⟨n,arrive⟩ := same.exists_nat_pow_eq
  rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, periodic] at arrive
  have bound := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = k at arrive bound
  interval_cases k
  · exact Or.inl (by simpa only [pow_zero,Equiv.Perm.one_apply] using arrive.symm)
  · exact Or.inr (Or.inl (by simpa only [pow_one,R.face_innerOld] using arrive.symm))
  · exact Or.inr (Or.inr (by simpa only [pow_two,Equiv.Perm.mul_apply,R.face_innerOld,R.face_innerIn] using arrive.symm))

private theorem triangles_separate [Finite D] (a b : R.Active)
    (same : R.face.SameCycle (R.old a.val) (R.old b.val)) : a = b := by
  rcases R.triangle_cycle a same with eq | eq | eq
  · exact Subtype.ext (Sum.inl.inj eq).symm
  · exact (Sum.inl_ne_inr eq).elim
  · exact (R.apart _ (R.activeTurn.symm a).property ((Sum.inl.inj eq) ▸ b.property)).elim

private theorem liftFace_avoids_triangles [Finite D] (d : R.Retained) (a : R.Active)
    (same : R.face.SameCycle (R.liftFace d) (R.old a.val)) : False := by
  have alternatives := R.triangle_cycle a same.symm
  change R.firstAt d.val = _ ∨ R.firstAt d.val = _ ∨ R.firstAt d.val = _ at alternatives
  by_cases near : R.Peripheral d.val
  · rw [R.firstAt_near near] at alternatives
    rcases alternatives with eq | eq | eq
    · exact Sum.inr_ne_inl eq
    · exact Sum.inl_ne_inr (Sum.inr.inj eq)
    · exact Sum.inr_ne_inl eq
  · rw [R.firstAt_far near] at alternatives
    rcases alternatives with eq | eq | eq
    · exact d.property ((Sum.inl.inj eq).symm ▸ a.property)
    · exact Sum.inl_ne_inr eq
    · exact near ((Sum.inl.inj eq).symm ▸ R.peripheral_mate (R.activeTurn.symm a))

private theorem face_cover (d : R.Darts) :
    (∃ mark : R.Retained, R.face.SameCycle d (R.liftFace mark)) ∨
    (∃ a : R.Active, R.face.SameCycle d (R.old a.val)) := by
  rcases d with d | (a | a)
  · by_cases inner : R.centre d
    · exact Or.inr ⟨⟨d,inner⟩,SameCycle.refl _ _⟩
    · by_cases near : R.Peripheral d
      · let a : R.Active := ⟨P.right d,near⟩
        refine Or.inr ⟨R.activeTurn a,?_⟩
        have closes : R.face (R.old d) = R.old (R.activeTurn a).val := by
          simpa only [symm_apply_apply,a,R.pairTwice d] using R.face_innerMate (R.activeTurn a)
        change R.face.SameCycle (R.old d) (R.old (R.activeTurn a).val)
        rw [← closes]
        exact cycle_step R.face _
      · exact Or.inl ⟨⟨d,inner⟩,by simpa only [liftFace,R.firstAt_far near] using SameCycle.refl R.face (R.old d)⟩
  · exact Or.inl ⟨⟨P.right a.val,R.apart a.val a.property⟩,
      by simpa only [liftFace,R.firstAt_mate] using SameCycle.refl R.face (R.outgoing a)⟩
  · exact Or.inr ⟨a,by simpa only [R.face_innerOld] using (cycle_step R.face (R.old a.val)).symm⟩

/-- There is one new triangular face per centre incidence. The other
faces follow the original walks with centre darts removed. -/
theorem orbitCount_faces [Fintype D] [DecidableEq D] :
    orbitCount R.face = orbitCount oldFace + Fintype.card R.Active := by
  obtain ⟨next,returned⟩ := exists_firstReturnOnEmbedding oldFace
    (Subtype.val : R.Retained → D) Subtype.val_injective
  rw [R.original_face_orbit_count returned,← Nat.card_eq_fintype_card]
  exact (R.faceReturn returned).orbitCount_eq_add_of_cover R.liftFace_injective
    (fun a : R.Active => R.old a.val) R.triangles_separate R.liftFace_avoids_triangles R.face_cover


private theorem around_star (a : R.Active) :
    P.Connected (P.right a.val) (P.right (R.activeTurn a).val) := by
  have intoCentre : P.Connected a.val (P.right a.val) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have fromRim := Relation.EqvGen.symm _ _ intoCentre
  have around : P.Connected a.val (R.activeTurn a).val :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have toRim : P.Connected (R.activeTurn a).val (P.right (R.activeTurn a).val) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  exact Relation.EqvGen.trans _ _ _ fromRim (Relation.EqvGen.trans _ _ _ around toRim)

private theorem projects_step (x y : R.Darts) (step : R.expanded.Step x y) :
    P.Connected (R.originalDart x) (R.originalDart y) := by
  rcases step with step | step
  · change R.rotation x = y at step
    subst y
    rcases x with d | (a | a)
    · by_cases near : R.Peripheral d
      · rw [R.rotation_old_near near]
        change P.Connected d (P.right (P.right d))
        rw [R.pairTwice d]
        exact Relation.EqvGen.refl _
      · rw [R.rotation_old_far near,R.originalDart_firstAt]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.refl _
    · rw [R.rotation_incoming,R.originalDart_firstAt]
      exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · change R.pairing x = y at step
    subst y
    rcases x with d | (a | a)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact R.around_star a
    · change P.Connected (P.right a.val) (P.right (R.activeTurn.symm a).val)
      simpa only [apply_symm_apply] using (R.around_star (R.activeTurn.symm a)).symm

private theorem lifts_step [Finite D] (x y : D) (step : P.Step x y) :
    R.expanded.Connected (R.old x) (R.old y) := by
  rcases step with step | step
  · subst y
    apply R.expanded.connected_of_left_sameCycle
    exact (R.rotation_sameCycle_iff _ _).mpr (cycle_step P.left x)
  · subst y
    exact Relation.EqvGen.rel _ _ (Or.inr rfl)

private def componentEquiv [Finite D] : R.expanded.ComponentQuotient ≃ P.ComponentQuotient where
  toFun := Quotient.lift (fun d => ⟦R.originalDart d⟧)
    (fun _ _ path => Quotient.sound (eqvGen_map_of_rel R.originalDart R.projects_step path))
  invFun := Quotient.lift (fun d => ⟦R.old d⟧)
    (fun _ _ path => Quotient.sound (eqvGen_map_of_rel R.old R.lifts_step path))
  left_inv q := Quotient.inductionOn q (fun d =>
    Quotient.sound (R.expanded.connected_of_left_sameCycle (R.rotation_projects d).symm))
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

/-- The star rim expansion has the same number of components. -/
theorem componentCount [Finite D] :
    R.expanded.componentCount = P.componentCount :=
  Nat.card_congr R.componentEquiv

/-- Simultaneous rims around any independent set of vertices preserve the
Euler measure, with old edges between Peripheral vertices still present. -/
theorem planarEulerMeasure [Fintype D] [DecidableEq D] :
    R.expanded.planarEulerMeasure = P.planarEulerMeasure := by
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  change 2 * (R.expanded.componentCount : ℤ) - orbitCount R.rotation - orbitCount R.face +
    (Fintype.card R.Darts / 2 : ℕ) =
    2 * (P.componentCount : ℤ) - orbitCount P.left - orbitCount oldFace +
    (Fintype.card D / 2 : ℕ)
  rw [R.componentCount,R.orbitCount_rotation,R.orbitCount_faces]
  simp only [Darts,Fintype.card_sum]
  omega

end StarRim

end SymPlGH.Source.Permutation
