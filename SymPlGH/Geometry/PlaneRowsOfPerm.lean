module

public import SymPlGH.Geometry.PlaneRowsStar
public import SymPlGH.Geometry.PlaneJoin

/-!
# Rotation rows read off a rotation permutation

A permutation `ρ` of the darts of a multigraph that keeps the host vertex of
every dart and has the darts of each vertex on one cycle is the rotation of
rotation rows (`permRows`, `permRows_rotation`): the row of a vertex is the
cycle of `ρ` through one of its darts. If the permutation system of `ρ` and
the reversal of darts, carried along a bijection, has Euler measure zero, the
graph is plane (`planar_of_rotationPerm`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.RowsOfPerm

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationContour
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E)
variable (ρ : Equiv.Perm (Dart E))

/-- The row of a vertex: the cycle of `ρ` through one of its darts. -/
def permRow (v : V) : List (Dart E) :=
  if h : ∃ a, (G.dartPair a).1 = v then
    if ρ (Classical.choose h) = Classical.choose h then [Classical.choose h]
    else ρ.toList (Classical.choose h)
  else []

variable (host : ∀ a, (G.dartPair (ρ a)).1 = (G.dartPair a).1)
  (cyc : ∀ a b, (G.dartPair a).1 = (G.dartPair b).1 → ρ.SameCycle a b)

include host in
/-- Darts in the same cycle have the same host. -/
theorem host_of_sameCycle {a b : Dart E} (h : ρ.SameCycle a b) : (G.dartPair a).1 = (G.dartPair b).1 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, host, ih]

include host cyc in
/-- A dart lies in the row of `v` exactly when its host is `v`. -/
theorem mem_permRow (v : V) (a : Dart E) : a ∈ permRow G ρ v ↔ (G.dartPair a).1 = v := by
  unfold permRow
  split_ifs with h hfix
  · have spec := Classical.choose_spec h
    constructor
    · intro ha
      rw [List.mem_singleton] at ha
      rw [ha]; exact spec
    · intro ha
      have same := cyc _ _ (spec.trans ha.symm)
      obtain ⟨n, hn⟩ := same.exists_nat_pow_eq
      have fixed : ∀ m : ℕ, (ρ ^ m) (Classical.choose h) = Classical.choose h := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      rw [List.mem_singleton, ← hn, fixed]
  · have spec := Classical.choose_spec h
    rw [Equiv.Perm.mem_toList_iff, Equiv.Perm.mem_supportFinset_iff]
    constructor
    · rintro ⟨same, -⟩
      exact (host_of_sameCycle G ρ host same).symm.trans spec
    · intro ha
      exact ⟨cyc _ _ (spec.trans ha.symm), hfix⟩
  · simp only [List.not_mem_nil, false_iff]
    intro ha
    exact h ⟨a, ha⟩

/-- The rows have distinct entries. -/
theorem nodup_permRow (v : V) : (permRow G ρ v).Nodup := by
  unfold permRow
  split_ifs
  · exact List.nodup_singleton _
  · exact Equiv.Perm.nodup_toList _ _
  · exact List.nodup_nil

/-- **The rows of a rotation permutation.** -/
def permRows : RotationRows G where
  row := permRow G ρ
  nodup := nodup_permRow G ρ
  mem := mem_permRow G ρ host cyc

include host cyc in
/-- The rows built from a rotation have that rotation. -/
theorem permRows_rotation : (permRows G ρ host cyc).rotation = ρ := by
  refine Equiv.ext fun a => ?_
  rw [RotationRows.rotation_apply]
  change (permRow G ρ _).formPerm a = ρ a
  unfold permRow
  split_ifs with h hfix
  · have same := cyc _ _ (Classical.choose_spec h)
    obtain ⟨n, hn⟩ := same.exists_nat_pow_eq
    have fixed : ∀ m : ℕ, (ρ ^ m) (Classical.choose h) = Classical.choose h := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    rw [fixed] at hn
    have hρ := hfix
    rw [hn] at hρ
    simp only [List.formPerm_singleton, Equiv.Perm.coe_one, id_eq]
    exact hρ.symm
  · rw [Equiv.Perm.formPerm_toList]
    exact (cyc _ _ (Classical.choose_spec h)).cycleOf_apply
  · exact absurd ⟨a, rfl⟩ h

include host cyc in
/-- **A graph is plane when a host-preserving rotation permutation with one
cycle per vertex, together with the reversal of darts, carried along a
bijection, gives a permutation system of Euler measure zero.** -/
theorem planar_of_rotationPerm {α : Type} [Fintype α] [DecidableEq α] (S : PermutationSystem α)
    (plane : S.planarEulerMeasure = 0) (darts : Dart E ≃ α)
    (left : ∀ a, darts (ρ a) = S.left (darts a))
    (right : ∀ a, darts (reversePerm E a) = S.right (darts a)) : G.Planar := by
  let R := permRows G ρ host cyc
  have iso : (rotationSystem R).Isomorphism S :=
    { pointEquiv := darts
      left_commutes := fun a => by
        change darts (R.rotation a) = _
        rw [permRows_rotation G ρ host cyc]
        exact left a
      right_commutes := fun a => right a }
  have plane' : (rotationSystem R).planarEulerMeasure = 0 := by
    rw [iso.planarEulerMeasure_eq]; exact plane
  obtain ⟨D, _⟩ := SymPlGH.Bridge.RotationWheel.exists_storedRotationRowCuts _ plane'
  exact ⟨D⟩

end SymPlGH.RowsOfPerm
