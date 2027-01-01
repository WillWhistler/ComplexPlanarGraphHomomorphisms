module

public import SymPlGH.Hardness.Ordinary.Chart.CubeCoef

/-!
# Isometries of the Hamming cube

Lemma 35.4: the charts `φ_{(i,p)}` of the support
components of one outer label induce one Hamming metric. An isometry of
`F₂^e` for the Hamming distance `|x + y|` is a coordinate permutation
followed by a translation (`hamming_isometry`), so the Ising product of a
component, read in the chart of another component, is again an Ising
product with permuted slopes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators
open Classical

variable {e : ℕ}

/-- The Hamming weight is the number of nonzero coordinates. -/
theorem hamming_int_eq_sum (x : Cube e) : (hamming x : ℤ) = ∑ c, (if x c = 0 then 0 else 1) := by
  unfold hamming
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : x c = 0 <;> simp [h]

/-- Adding a unit vector changes the weight by one, up or down. -/
theorem hamming_add_unitVec (y : Cube e) (d : Fin e) :
    (hamming (y + unitVec d) : ℤ) = hamming y + (if y d = 1 then -1 else 1) := by
  rw [hamming_int_eq_sum, hamming_int_eq_sum, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single d]
  · simp only [Pi.add_apply, unitVec, Pi.single_eq_same]
    rcases zmod2_cases (y d) with h | h <;> rw [h] <;> decide
  · intro c _ hc
    simp [unitVec, hc]
  · simp

/-- **Isometries of the Hamming cube** are coordinate permutations followed
by translations. -/
theorem hamming_isometry (ψ : Cube e → Cube e)
    (hψ : ∀ x y, hamming (ψ x + ψ y) = hamming (x + y)) :
    ∃ (σ : Equiv.Perm (Fin e)) (b : Cube e), ∀ x c, ψ x c = x (σ c) + b c := by
  let b := ψ 0
  let φ : Cube e → Cube e := fun x => ψ x + b
  have hφ : ∀ x y, hamming (φ x + φ y) = hamming (x + y) := by
    intro x y
    have : φ x + φ y = ψ x + ψ y := by
      simp only [φ]
      funext c
      simp only [Pi.add_apply]
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    rw [this, hψ]
  have hφ0 : φ 0 = 0 := by
    simp only [φ, b]
    funext c
    exact CharTwo.add_self_eq_zero _
  have hw : ∀ x, hamming (φ x) = hamming x := fun x => by
    have := hφ x 0; rwa [hφ0, add_zero, add_zero] at this
  -- images of unit vectors are unit vectors
  have hunit : ∀ c, ∃ d, φ (unitVec c) = unitVec d := by
    intro c
    have h1 : hamming (φ (unitVec c)) = 1 := by rw [hw, hamming_unitVec]
    unfold hamming at h1
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
    refine ⟨d, funext fun c' => ?_⟩
    have hmem : ∀ c', c' ∈ Finset.univ.filter (fun j => φ (unitVec c) j ≠ 0) ↔ c' = d := by
      intro c'; rw [hd]; simp
    by_cases hc' : c' = d
    · subst hc'
      have := (hmem c').mpr rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      rcases zmod2_cases (φ (unitVec c) c') with h | h
      · exact absurd h this
      · simpa [unitVec] using h
    · have : ¬ φ (unitVec c) c' ≠ 0 := fun h => hc' ((hmem c').mp (by simpa using h))
      push Not at this
      rw [this]
      simp [unitVec, Ne.symm hc']
  choose τ hτ using hunit
  -- the coordinates of an image
  have hcoord : ∀ x c, φ x (τ c) = x c := by
    intro x c
    have h1 := hamming_add_unitVec (φ x) (τ c)
    have h2 := hamming_add_unitVec x c
    rw [← hτ c, hφ, hw] at h1
    rw [h1] at h2
    have : (if φ x (τ c) = 1 then (-1 : ℤ) else 1) = if x c = 1 then -1 else 1 := by
      linarith
    rcases zmod2_cases (φ x (τ c)) with h | h <;> rcases zmod2_cases (x c) with h' | h' <;>
      simp_all
  have hinj : Function.Injective τ := by
    intro c c' h
    by_contra hne
    have := hcoord (unitVec c) c'
    rw [← h, hcoord (unitVec c) c] at this
    simp [unitVec, Ne.symm hne] at this
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hinj
  let τe := Equiv.ofBijective τ hbij
  refine ⟨τe.symm, b, fun x c => ?_⟩
  have := hcoord x (τe.symm c)
  have hτc : τ (τe.symm c) = c := τe.apply_symm_apply c
  rw [hτc] at this
  have hψ' : ψ x c = φ x c + b c := by
    simp only [φ, Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hψ', this]

end SymPlGH.Hardness.Ordinary.Chart
