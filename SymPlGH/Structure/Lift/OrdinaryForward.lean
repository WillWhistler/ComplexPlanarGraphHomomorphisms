module

public import SymPlGH.Problem.AmplitudeMultiplicityFiniteQuery

/-!
# The ordinary forward step of the integer lift

Section 20, the integer lift and its reverse, ordinary mode.

`m1Lift` builds the record `CanonicalAmplitudeLiftData` from the representative
comparison `amp`, the coefficient law `coef` and the admissible multiplicity `ok`.
The torsion field is `u c * ξ c x` and the degree gauge is `u c ^ d * ω c (d % h)`,
so no periodicity of `u` is needed.

`m1CopyEntry` shows that the physical matrix on copies has exactly the normalized
entries, for every `CanonicalAmplitudeLiftData`, without choosing an inverse to a
repeated-colour enumeration.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open scoped Classical
variable {q n h : ℕ} (P : Presentation q)
local notation "Cl" => Fin (Fintype.card (TwinClass P.interaction))
local notation "Fib" => TwinFiber P.interaction

/-- Lemma 20.5 (ordinary mode): the canonical amplitude lift record with torsion
`u c * ξ c x`, base `b`, the chosen multiplicity `ν`, profile `p` and degree gauge
`u c ^ d * ω c (d mod h)`. -/
noncomputable def m1Lift (hp : 0 < h)
    (lev : ∀ c : Cl, Fib c → Fin n) (b : Fin n → P.field.K) (ν : Fin n → ℕ)
    (ξ : ∀ c : Cl, Fib c → P.field.K) (per : ∀ c x, ξ c x ^ h = 1)
    (u : Cl → P.field.K) (ω : Cl → Fin h → P.field.K)
    (p : Fin h → Fin n → P.field.K)
    (amp : ∀ c x, twinFibreAmplitude P.interaction c x = (u c * ξ c x) * b (lev c x))
    (coef : ∀ c (r : Fin h) a, levelMomentCoefficient lev ξ c r.val a = ω c r * p r a)
    (ok : AdmissibleProfileMultiplicity p ν) : CanonicalAmplitudeLiftData P n h where
  hh := hp
  level := lev
  torsion := fun c x => u c * ξ c x
  base := b
  multiplicity := ν
  profile := p
  phase := fun c d => u c ^ d * ω c ⟨d % h, Nat.mod_lt _ hp⟩
  amplitude_factor := amp
  admissible := ok
  torsion_ne_zero := by
    intro c x bad
    exact twinFibreAmplitude_ne_zero P.interaction c x
      ((amp c x).trans (by rw [bad, zero_mul]))
  profile_factor := by
    intro c d a
    rw [mul_assoc, ← coef]
    simp only [levelMomentCoefficient, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases eq : lev c x = a
    · simp only [eq, ite_true, mul_pow]
      rw [← pow_eq_pow_mod d (per c x)]
    · simp [eq]

variable (D : CanonicalAmplitudeLiftData P n h)
local notation "Copies" => MultiplicityFibre D.level D.multiplicity

/-- Lemma 20.5 (ordinary mode): the original entry between two copies equals the
lifted presentation's entry times the two base factors. -/
theorem m1CopyEntry (x y : MomentExpansionColor Copies) :
    P.interaction.table x.2.1.val y.2.1.val =
    (D.presentation P).interaction.table (momentExpansionFinEquiv.symm x)
      (momentExpansionFinEquiv.symm y) *
    (D.base (D.level x.1 x.2.1) * D.base (D.level y.1 y.2.1)) := by
  rw [twinQuotientPresentation_factorization, x.2.1.property, y.2.1.property]
  change twinFibreAmplitude P.interaction x.1 x.2.1 *
    twinFibreAmplitude P.interaction y.1 y.2.1 * _ =
    momentExpansionInteraction (twinQuotientPresentation P).interaction
      (multiplicityAmplitude D.level D.multiplicity D.torsion)
      (momentExpansionFinEquiv (momentExpansionFinEquiv.symm x))
      (momentExpansionFinEquiv (momentExpansionFinEquiv.symm y)) * _
  rw [D.amplitude_factor, D.amplitude_factor, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold momentExpansionInteraction momentExpansionAmplitude multiplicityAmplitude
  ac_rfl

end SymPlGH.GHStatement
