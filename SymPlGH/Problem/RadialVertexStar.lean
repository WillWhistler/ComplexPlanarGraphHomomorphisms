module

public import SymPlGH.Problem.VertexStarIsotopy
public import SymPlGH.Problem.RoundLegCrossing

/-!
# Radial coordinates of a finite vertex star
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ProperVertexStar

open Set unitInterval RadialPottsAssemblyGeometry

/-- The radial path has exactly the affine parameter in the round chart. -/
theorem roundDiskChord_center_coordinates (H : Plane ≃ₜ Plane) (exit : Plane) (t : I) :
    (roundDiskChart H).symm (roundDiskChord H (roundDiskChart H 0) exit t) =
      (t : ℝ) • (roundDiskChart H).symm exit := by
  let C := roundDiskChart H
  change C.symm (C (AffineMap.lineMap (C.symm (C 0)) (C.symm exit) (t : ℝ))) =
    (t : ℝ) • C.symm exit
  simp only [C.symm_apply_apply,AffineMap.lineMap_apply_module',sub_zero,add_zero]

/-- Draw the named arms as straight radii in the round coordinates of the
same marked disk. -/
def radial {A : Type*} (H : Plane ≃ₜ Plane) (exit : A → Plane)
    (exitOn : ∀ k, exit k ∈ frontier (homeomorphicClosedDisk H))
    (exitInj : Function.Injective exit) :
    ProperVertexStar A H (roundDiskChart H 0) exit := by
  let C := roundDiskChart H
  have rootInside : C 0 ∈ interior (homeomorphicClosedDisk H) := by
    rw [roundDiskChart_mem_interior H]
    change rayLength (C.symm (C 0)) < 1
    rw [C.symm_apply_apply]
    norm_num [rayLength]
  let arm (k : A) := roundDiskChord H (C 0) (exit k)
  have rayRead (k : A) (t : I) : C.symm (arm k t) = (t : ℝ) • C.symm (exit k) :=
    roundDiskChord_center_coordinates H (exit k) t
  refine ⟨arm,rootInside,exitOn,?_,?_,?_⟩
  · intro k
    exact roundDiskChord_simple H (fun equal => (exitOn k).2 (equal ▸ rootInside))
  · intro k t before
    exact roundDiskChord_inside_of_start H rootInside
      ((homeomorphicClosedDisk_isCompact H).isClosed.closure_subset (exitOn k).1) t
      (ne_of_lt before)
  · intro i j different p both
    obtain ⟨s,rfl⟩ := both.1
    obtain ⟨t,same⟩ := both.2
    have equal := congrArg C.symm same
    rw [rayRead,rayRead] at equal
    have rad := congrArg rayLength equal
    have ri : rayLength (C.symm (exit i)) = 1 := (roundDiskChart_mem_frontier H).mp (exitOn i)
    have rj : rayLength (C.symm (exit j)) = 1 := (roundDiskChart_mem_frontier H).mp (exitOn j)
    simp only [rayLength_smul,ri,rj,mul_one,abs_of_nonneg s.prop.1,abs_of_nonneg t.prop.1] at rad
    by_cases sZero : s = 0
    · exact mem_singleton_iff.mpr (sZero ▸ (arm i).source)
    · have nonzero : (s : ℝ) ≠ 0 := fun z => sZero (Subtype.ext z)
      rw [rad] at equal
      have cancellation := congrArg (fun x : Plane => (s : ℝ)⁻¹ • x) equal
      have sameExit : C.symm (exit j) = C.symm (exit i) := by
        simpa only [smul_smul,inv_mul_cancel₀ nonzero,one_smul] using cancellation
      exact (different (exitInj (C.symm.injective sameExit).symm)).elim

/-- Carry an actual proper star into the radial model with the same marked
exits and with the specified branch parameters. -/
theorem exists_radialIsotopy {A : Type*} [Finite A] {H : Plane ≃ₜ Plane}
    {root : Plane} {exit : A → Plane} (S : ProperVertexStar A H root exit)
    {i j : A} (different : i ≠ j) :
    ∃ slice : I → (Plane ≃ₜ Plane),
      slice 0 = Homeomorph.refl Plane ∧
      (∀ k (t : I), slice 1 (S.arm k t) = roundDiskChord H (roundDiskChart H 0) (exit k) t) ∧
      (∀ t, EqOn (slice t) id (interior (homeomorphicClosedDisk H))ᶜ) ∧
      Continuous (fun p : I × Plane => slice p.1 p.2) ∧
      Continuous (fun p : I × Plane => (slice p.1).symm p.2) :=
  S.exists_isotopy_matching (radial H exit S.exitOn S.exit_injective) different

end PlanarHom.MultiGraph.ProperVertexStar
