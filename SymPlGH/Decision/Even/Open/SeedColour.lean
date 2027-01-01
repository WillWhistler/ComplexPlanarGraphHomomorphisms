module

public import SymPlGH.Source.Map.MapEvenVertexCheckerboard
public import SymPlGH.Source.Map.MapNumberedPermutations
public import SymPlGH.Decision.Even.Open.SeedJoinMap

/-!
# The checkerboard of a plane map with even vertices

Lemma 14.2 (even degrees give a face colouring by parity of dual paths, since every edge cut has
even size): a plane rotation with an edge pairing, every vertex orbit of even size, has a colouring of the darts
constant along the faces and opposite across every edge (`exists_faceColouring`), read off the face potential of the
numbered map (`MapCode.exists_checkerboard_of_even_vertex_orbits`). Its complement is one too, so a chosen face can be
white (`exists_faceColouring_white`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.Permutation

section Colour

variable {A : Type} [Fintype A] [DecidableEq A] (rot pair : Equiv.Perm A)

/-- **A face colouring of a plane map with even vertices**: constant along the faces, opposite across every edge. -/
theorem exists_faceColouring (hinv : Function.Involutive pair) (hfree : ∀ x, pair x ≠ x)
    (hplane : (⟨rot, pair⟩ : PermutationSystem A).planarEulerMeasure = 0)
    (heven : ∀ x, Even (Finset.univ.filter (rot.SameCycle x)).card) :
    ∃ col : A → Bool, (∀ x, col (rot (pair x)) = col x) ∧ ∀ x, col (pair x) = !col x := by
  let name := Fintype.equivFin A
  let code := MapCode.ofNumberedPermutations name rot pair
  have hplane' : (orbitCount rot : ℤ) + orbitCount (rot * pair) - (Fintype.card A / 2 : ℕ) =
      2 * ((eulerComponentSystem rot pair).componentCount : ℤ) := by
    have h := hplane
    unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at h
    change 2 * ((eulerComponentSystem rot pair).componentCount : ℤ) - (orbitCount rot : ℤ) -
      (orbitCount (rot * pair) : ℤ) + ((Fintype.card A / 2 : ℕ) : ℤ) = 0 at h
    omega
  have planar : code.IsPlanar := MapCode.ofNumberedPermutations_isPlanar name rot pair hinv hfree hplane'
  have hrot : ∀ x, code.rotation (name x) = name (rot x) := MapCode.ofNumberedPermutations_rotation name rot pair
  have hpair : ∀ x, code.pairing (name x) = name (pair x) := MapCode.ofNumberedPermutations_pairing name rot pair
  have hsame : ∀ d d', (code.rotationPermutation planar.1).SameCycle d d' ↔
      rot.SameCycle (name.symm d) (name.symm d') := by
    intro d d'
    have hp : code.rotationPermutation planar.1 = name.permCongr rot := by
      refine Equiv.ext fun p => ?_
      rw [MapCode.rotationPermutation_apply, Equiv.permCongr_apply]
      obtain ⟨x, rfl⟩ := name.surjective p
      rw [hrot, Equiv.symm_apply_apply]
    rw [hp, sameCycle_permCongr]
  obtain ⟨checker, hface, hdelta⟩ := MapCode.exists_checkerboard_of_even_vertex_orbits code planar (fun d => by
    have hcard : (Finset.univ.filter ((code.rotationPermutation planar.1).SameCycle d)).card =
        (Finset.univ.filter (rot.SameCycle (name.symm d))).card := by
      refine Finset.card_bij (fun p _ => name.symm p) (fun p hp => ?_) (fun p _ q _ h => name.symm.injective h)
        (fun x hx => ⟨name x, ?_, name.symm_apply_apply x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hsame d p).mp hp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hsame, name.symm_apply_apply]
        exact hx
    rw [hcard]
    exact heven _)
  refine ⟨fun x => decide (checker (name x) = 1), fun x => ?_, fun x => ?_⟩
  · have h := hface (name (pair x))
    rw [MapCode.facePermutation_apply] at h
    unfold MapCode.faceRotation at h
    rw [hpair, hinv x] at h
    have h' : checker (name (rot (pair x))) = checker (name x) := by
      have := hface (name x)
      rw [MapCode.facePermutation_apply] at this
      unfold MapCode.faceRotation at this
      rw [hpair, hrot] at this
      exact this
    simp only [h']
  · have h := congrFun hdelta (name x)
    change checker (name x) + checker (code.pairing (name x)) = 1 at h
    rw [hpair] at h
    simp only
    generalize checker (name x) = u at h
    generalize checker (name (pair x)) = w at h
    revert u w
    decide

/-- **A face colouring with a chosen face white.** -/
theorem exists_faceColouring_white (hinv : Function.Involutive pair) (hfree : ∀ x, pair x ≠ x)
    (hplane : (⟨rot, pair⟩ : PermutationSystem A).planarEulerMeasure = 0)
    (heven : ∀ x, Even (Finset.univ.filter (rot.SameCycle x)).card) (x₀ : A) :
    ∃ col : A → Bool, (∀ x, col (rot (pair x)) = col x) ∧ (∀ x, col (pair x) = !col x) ∧ col x₀ = false := by
  obtain ⟨col, hf, hp⟩ := exists_faceColouring rot pair hinv hfree hplane heven
  by_cases h : col x₀ = false
  · exact ⟨col, hf, hp, h⟩
  · refine ⟨fun x => !col x, fun x => by simp only [hf], fun x => by simp only [hp], ?_⟩
    simpa using h

end Colour

end SymPlGH.Decision.Even.Open
