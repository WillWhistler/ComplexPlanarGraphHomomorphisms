module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Entry ratios from finite Hadamard frames

For functions, multiplication is pointwise. If a multiplicatively closed
set has finitely many projective rays, repeated Hadamard powers force the
ratio of any two nonzero entries of an actual function to be torsion.
Zero entries are allowed. This is the algebraic part of the finite-type
constraint argument, before any nonplanar gadget syntax is introduced.
-/

@[expose] public section

namespace Submonoid

variable {F : Type*} [Field F] {α : Type*}

/-- Finiteness of the projective Hadamard frame forces every nonzero
entry ratio to be a root of unity. -/
theorem nonzero_entry_ratio_has_finite_order
    (S : Submonoid (α → F))
    (hfinite : (S.projectiveFrame F).Finite)
    {g : α → F} (hg : g ∈ S)
    {a b : α} (ha : g a ≠ 0) (hb : g b ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (g a / g b) ^ k = 1 := by
  obtain ⟨i, j, hij, hray⟩ :=
    S.exists_projective_power_collision F hfinite hg
  obtain ⟨c, hc⟩ :=
    (SymPlGH.projectiveRay_eq_iff F (g ^ i) (g ^ j)).mp hray
  have hentry (z : α) (hz : g z ≠ 0) :
      (g z) ^ (j - i) = (c : F) := by
    have hvalue : (c : F) * (g z) ^ i = (g z) ^ j := by
      have h := congrFun hc z
      simpa [Units.smul_def, Pi.pow_apply, Pi.smul_apply, smul_eq_mul] using h
    have hpow : (g z) ^ j = (g z) ^ i * (g z) ^ (j - i) := by
      have hj : j = i + (j - i) := by omega
      calc
        (g z) ^ j = (g z) ^ (i + (j - i)) := congrArg ((g z) ^ ·) hj
        _ = (g z) ^ i * (g z) ^ (j - i) := pow_add _ _ _
    apply mul_left_cancel₀ (pow_ne_zero i hz)
    calc
      (g z) ^ i * (g z) ^ (j - i) = (g z) ^ j := hpow.symm
      _ = (c : F) * (g z) ^ i := hvalue.symm
      _ = (g z) ^ i * (c : F) := mul_comm _ _
  refine ⟨j - i, by omega, ?_⟩
  rw [div_pow, hentry a ha, hentry b hb, div_self (Units.ne_zero c)]

end Submonoid

namespace SymPlGH

variable {F : Type*} [Field F] {α : Type*} [Finite α]

/-- If nonzero entry ratios of every function lie in one finite set,
then the functions occupy finitely many projective rays. The finite
normalization set includes zero entries and the zero function. -/
theorem finite_projectiveFrame_of_finite_ratios
    (S : Set (α → F)) (roots : Set F) (hroots : roots.Finite)
    (hratios : ∀ f ∈ S, ∀ {a b : α},
      f a ≠ 0 → f b ≠ 0 → f a / f b ∈ roots) :
    (projectiveRay F '' S).Finite := by
  let normalized : Set (α → F) :=
    {f | ∀ a, f a ∈ roots ∪ {0}}
  have hnormalized : normalized.Finite := by
    exact Set.Finite.pi' (fun _ => hroots.union (Set.finite_singleton 0))
  have hcover : projectiveRay F '' S ⊆
      {⊥} ∪ (projectiveRay F '' normalized) := by
    intro ray hray
    obtain ⟨f, hf, rfl⟩ := hray
    by_cases hzero : f = 0
    · left
      simp [hzero]
    · obtain ⟨b, hb⟩ : ∃ b : α, f b ≠ 0 := by
        by_contra h
        apply hzero
        funext a
        by_contra ha
        exact (not_exists.mp h a) ha
      let g : α → F := fun a => f a / f b
      have hg : g ∈ normalized := by
        intro a
        by_cases ha : f a = 0
        · right
          simp [g, ha]
        · left
          exact hratios f hf ha hb
      have hscale : projectiveRay F f = projectiveRay F g := by
        apply (projectiveRay_eq_iff F f g).2
        refine ⟨Units.mk0 ((f b)⁻¹) (inv_ne_zero hb), ?_⟩
        funext a
        simp [Units.smul_def, g, div_eq_mul_inv, mul_comm]
      right
      exact ⟨g, hg, hscale.symm⟩
  exact ((Set.finite_singleton _).union (hnormalized.image _)).subset hcover

end SymPlGH
