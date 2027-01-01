module

public import SymPlGH.Structure.Characters.Law

/-!
# The probe conclusions from a common character

Section 23. The three conclusions `FrameInputs`
of the probes are consequences of the law itself: if every profile is a
multiple of one character `χ_h`, the binaries `f_a f_a^*` and `∑_a f_a f_a^*`
are scalars times `χ_h ⊗ χ_h`, a tensor binary, and the cap is evaluated at
one character only. `frameInputs_of_law` records this converse of
`profileLaw_of_frames`, so that a moment law proved by another route supplies
the probe conclusions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Characters

open SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators ComplexConjugate

/-- `χ_h ⊗ χ_h` as a tensor binary `⊗(α_j I + β_j J)`. -/
theorem chi_mul_chi {e : ℕ} (h : Fin e → Bool) (s u : Word e) :
    (chi h s : ℂ) * chi h u =
      spanTable (fun j => if h j then (2 : ℂ) else 0) (fun j => if h j then (-1 : ℂ) else 1) s u := by
  simp only [chi, signCharacter, spanTable, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize s j = x, u j = y
  cases h j <;> fin_cases x <;> fin_cases y <;> simp [spin] <;> norm_num

/-- Distinct characters are distinct functions. -/
theorem chi_injective {e : ℕ} {h h' : Fin e → Bool}
    (eq : ∀ s : Word e, (chi h s : ℂ) = chi h' s) : h = h' := by
  by_contra ne
  have key := sum_chi_mul (K := ℂ) h h'
  have self := sum_chi_mul (K := ℂ) h' h'
  simp only [ne, ite_false, ite_true] at key self
  simp_rw [eq] at key
  rw [self] at key
  exact pow_ne_zero e (two_ne_zero) key

/-- **The character law gives the probe conclusions.** -/
theorem frameInputs_of_law {m e : ℕ} (f : Fin m → Word e → ℂ) (h : Fin e → Bool)
    (law : ∀ a s, f a s = f a 0 * chi h s) : FrameInputs f := by
  have active : ∀ a, f a ≠ 0 → f a 0 ≠ 0 := by
    intro a ha h0
    apply ha
    funext s
    rw [law a s, h0, zero_mul]
    rfl
  let α : Fin e → ℂ := fun j => if h j then 2 else 0
  let β : Fin e → ℂ := fun j => if h j then -1 else 1
  refine ⟨fun a _ => ⟨f a 0 * conj (f a 0), α, β, fun s u => ?_⟩,
    ⟨∑ a, f a 0 * conj (f a 0), α, β, fun s u => ?_⟩,
    ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num, ?_⟩⟩
  · rw [← chi_mul_chi, law a s, law a u, map_mul, conj_chi]
    ring
  · rw [← chi_mul_chi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [law a s, law a u, map_mul, conj_chi]
    ring
  · intro a a' h₁ h₂ ha ha' l₁ l₂
    have e₁ : h₁ = h := chi_injective fun s => by
      have := (l₁ s).symm.trans (law a s)
      exact mul_left_cancel₀ (active a ha) this
    have e₂ : h₂ = h := chi_injective fun s => by
      have := (l₂ s).symm.trans (law a' s)
      exact mul_left_cancel₀ (active a' ha') this
    rw [e₁, e₂]

end SymPlGH.Structure.Characters
