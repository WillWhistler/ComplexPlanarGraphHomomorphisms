module

public import SymPlGH.Paper.NormalForm.Value

/-!
# Lemma 4.2: the power sum of a twin class

Let the phases of a block in normal form satisfy the laws with the data
`π(d)`, `ε_a(d)` and `b(d)`: the profile of every twin class `(s, a)` at every
degree `d` is `(-1)^{b(d)·s} ε_a(d) π(d)`. Then for every twin class `(s, a)`
and every degree `d`,

  `∑_k (ρ_k θ_{(s,a,k)})^d = (-1)^{b(d)·s} ε_a(d) P(d)`,

with `P(d) = ∑_ρ ρ^d π(d)_ρ` the power sum of the normal form, the sum being
over the distinct magnitudes. The sum over the twins is a linear function of
the profile (`sum_magnitudeWeight`), and the laws give the profile.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

open Classical in
/-- **Lemma 4.2, for any phases and magnitudes.** If the profiles satisfy the
laws with the data `π`, `ε` and `b`, then at every twin class `(s, a)` and
every degree `d` the power sum of the class is
`(-1)^{b(d)·s} ε_a(d) ∑_ρ ρ^d π(d)_ρ`. -/
theorem twinSum_eq_sign_mul_mult_mul_powerSum {e m t : ℕ}
    {θ : (Fin e → Fin 2) → Fin m → Fin t → K} {ρ : Fin t → K}
    {π : ℕ → K → K} {ε : Fin m → ℕ → K} {b : ℕ → Fin e → Bool}
    (laws : ∀ (d : ℕ) (s : Fin e → Fin 2) (a : Fin m),
      phaseProfile θ ρ s a d = signCharacter (K := K) (b d) s • (ε a d • π d))
    (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) :
    ∑ k, (ρ k * θ s a k) ^ d =
      signCharacter (K := K) (b d) s * ε a d * ∑ r ∈ Finset.univ.image ρ, r ^ d * π d r := by
  simp only [mul_pow]
  rw [sum_magnitudeWeight θ ρ (fun r => r ^ d) s a d, laws, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

namespace NormalForm

variable {X : Type} {A : X → X → K}

open Classical in
/-- **Lemma 4.2 (the power sum of a twin class).** Let `A` be a block in normal
form whose phases satisfy the laws with the data `π(d)`, `ε_a(d)` and `b(d)`,
that is `π_{s,a}(d) = (-1)^{b(d)·s} ε_a(d) π(d)` for all `s`, `a` and `d`. Then
for every twin class `(s, a)` and every degree `d ≥ 0`,
`∑_k (ρ_k θ_{(s,a,k)})^d = (-1)^{b(d)·s} ε_a(d) P(d)`, where
`P(d) = ∑_ρ ρ^d π(d)_ρ` is the power sum of the normal form. -/
theorem twinSum_eq_powerSum (F : NormalForm A) {π : ℕ → K → K} {ε : Fin F.order → ℕ → K}
    {b : ℕ → Fin F.bits → Bool}
    (laws : ∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
      phaseProfile F.phase F.magnitude s a d = signCharacter (K := K) (b d) s • (ε a d • π d))
    (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ) :
    ∑ k, (F.magnitude k * F.phase s a k) ^ d =
      signCharacter (K := K) (b d) s * ε a d *
        ∑ r ∈ Finset.univ.image F.magnitude, r ^ d * π d r :=
  twinSum_eq_sign_mul_mult_mul_powerSum laws s a d

end NormalForm

end SymPlGH.Paper
