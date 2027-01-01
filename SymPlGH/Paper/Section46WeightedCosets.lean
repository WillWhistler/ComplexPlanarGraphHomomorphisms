module

public import SymPlGH.Paper.Section46WeightedMoments

/-!
# Periodic weighted traces modulo a group of scalars
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {h : ℕ}

private def inOrbit (L : Subgroup ℂˣ) (x y : ℂ) : Prop :=
  y ^ 8 = 1 ∧ ∃ u ∈ L, x = (u : ℂ) * y

private def orbitTest (L : Subgroup ℂˣ) (x : ℂ) : ℂ :=
  if h : ∃ y, inOrbit L x y then h.choose else 0

private theorem orbitTest_fixed {L : Subgroup ℂˣ} (hL : ∀ u ∈ L, u ^ 8 = 1 → u = 1)
    (x : ℂ) (hx : x ^ 8 = 1) : orbitTest L x = x := by
  have h : ∃ y, inOrbit L x y := ⟨x, hx, 1, L.one_mem, by simp⟩
  rw [orbitTest, dite_eq_left h]
  obtain ⟨hy, u, hu, hxu⟩ := h.choose_spec
  have hu8 : u ^ 8 = 1 := by
    apply Units.ext
    rw [hxu, mul_pow, hy, mul_one] at hx
    simpa using hx
  rw [hL u hu hu8, Units.val_one, one_mul] at hxu
  exact hxu.symm

private theorem orbitTest_mul {L : Subgroup ℂˣ} {u : ℂˣ} (hu : u ∈ L) (x : ℂ) :
    orbitTest L ((u : ℂ) * x) = orbitTest L x := by
  have he : inOrbit L ((u : ℂ) * x) = inOrbit L x := by
    funext y
    apply propext
    constructor
    · rintro ⟨hy, v, hv, h⟩
      exact ⟨hy, u⁻¹ * v, L.mul_mem (L.inv_mem hu) hv, by
        rw [Units.val_mul, mul_assoc, ← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩
    · rintro ⟨hy, v, hv, h⟩
      exact ⟨hy, u * v, L.mul_mem hu hv, by rw [h, Units.val_mul, mul_assoc]⟩
  let T := fun P : ℂ → Prop => if h : ∃ y, P y then h.choose else (0 : ℂ)
  exact congrArg T he

private theorem test_periodic (c : Fin h → ℂ) (s : Fin h → Multiset ℂ)
    (hs : ∀ g, ∀ x ∈ s g, x ≠ 0)
    (hper : ∀ p : ℕ, 0 < p → spectralTest c s (· ^ (p + 8)) = spectralTest c s (· ^ p))
    {L : Subgroup ℂˣ} (hL : ∀ u ∈ L, u ^ 8 = 1 → u = 1) :
    spectralTest c s (orbitTest L) = spectralTest c s (· ^ 1) :=
  spectralTest_eq_of_recurrence c s hs 8 1 1
    (fun p hp => by rw [one_mul, hper p hp])
    _ _ (fun x hx => by rw [pow_one]; exact orbitTest_fixed hL x hx)

/-- When two periodic weighted power sums differ only by rescaling each summand
by an element of a group without nontrivial eighth roots, their first moments agree.
Only the group of rescalings is factored out. -/
theorem first_moment_eq_of_orbits (c : Fin h → ℂ) (s : Fin h → Multiset ℂ)
    (hs : ∀ g, ∀ x ∈ s g, x ≠ 0) (u : Fin h → ℂˣ)
    {L : Subgroup ℂˣ} (hL : ∀ a ∈ L, a ^ 8 = 1 → a = 1) (hu : ∀ g, u g ∈ L)
    (f f' : ℕ → ℂ) (hf : ∀ p, f (p + 8) = f p) (hf' : ∀ p, f' (p + 8) = f' p)
    (he : ∀ p : ℕ, 0 < p → spectralTest c s (· ^ p) = f p)
    (he' : ∀ p : ℕ, 0 < p →
      (∑ g, c g * ((u g : ℂ) ^ p * ((s g).map (· ^ p)).sum)) = f' p) :
    f 1 = f' 1 := by
  let t := fun g => (s g).map fun x => (u g : ℂ) * x
  have ht : ∀ g, ∀ x ∈ t g, x ≠ 0 := by
    intro g x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact mul_ne_zero (u g).ne_zero (hs g y hy)
  have hem (p : ℕ) (hp : 0 < p) : spectralTest c t (· ^ p) = f' p := by
    rw [← he' p hp]
    simp only [spectralTest, t, Multiset.map_map, Function.comp_def, mul_pow,
      Multiset.sum_map_mul_left]
  have hper (p : ℕ) (hp : 0 < p) : spectralTest c s (· ^ (p + 8)) = spectralTest c s (· ^ p) := by
    rw [he _ (by omega), he _ hp, hf]
  have hper' (p : ℕ) (hp : 0 < p) : spectralTest c t (· ^ (p + 8)) = spectralTest c t (· ^ p) := by
    rw [hem _ (by omega), hem _ hp, hf']
  rw [← he 1 one_pos, ← hem 1 one_pos, ← test_periodic c s hs hper hL, ← test_periodic c t ht hper' hL]
  unfold spectralTest
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [t, Multiset.map_map, Function.comp_def, orbitTest_mul (hu g)]

end SymPlGH.Paper.MatchgateCycles.Weighted

