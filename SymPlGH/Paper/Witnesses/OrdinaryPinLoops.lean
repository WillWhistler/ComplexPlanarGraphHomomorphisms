module

public import SymPlGH.Paper.Witnesses.OrdinaryPinIdentity

/-!
# Loop counts for the class indicators

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The fields of the twin extension
are read from the degrees: modulo the period `T` of the phases and modulo `B = ∏_c p_c` for
distinct primes `p_c` prime to `T`. A degree `≡ β_i (mod B)`, with `β_i = ∏_{c ≠ i} p_c`, has
the divisibility pattern of the class indicator of `i` (`patternField_of_modEq_beta`); a degree
divisible by `B` has the pattern of the field one (`patternField_of_dvd`). Loops raise a degree
`d` to any residue of the parity of `d` modulo `M = T B` (`loopsTo_spec`), and the Chinese
remainder theorem gives the residues: `0` modulo `T` and `β_i` modulo `B` at a pin, the old
degree modulo `T` and `0` modulo `B` at a free vertex, `r` modulo `T` and `β_{a₀}` modulo `B` at
a leaf.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open scoped BigOperators

/-! ### Reaching a residue by loops -/

/-- The number of loops raising the degree `d` to the residue `τ` modulo `M`; it depends on `d`
only modulo `M`. -/
def loopsTo (M τ d : ℕ) : ℕ := ((τ + M - d % M) % M) / 2

theorem loopsTo_mod (M τ d : ℕ) : loopsTo M τ (d % M) = loopsTo M τ d := by
  unfold loopsTo; rw [Nat.mod_mod]

theorem loopsTo_spec {M τ d : ℕ} (hM : 0 < M) (hM2 : 2 ∣ M) (hpar : τ % 2 = d % 2) :
    (d + 2 * loopsTo M τ d) % M = τ % M := by
  have hrM : d % M < M := Nat.mod_lt _ hM
  have hr2 : d % M % 2 = d % 2 := Nat.mod_mod_of_dvd d hM2
  have hu2 : (τ + M - d % M) % 2 = 0 := by
    obtain ⟨m, hm⟩ := hM2
    omega
  have huM : (τ + M - d % M) % M % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ hM2]; exact hu2
  have htwo : 2 * loopsTo M τ d = (τ + M - d % M) % M := by
    unfold loopsTo
    exact Nat.two_mul_div_two_of_even (Nat.even_iff.mpr huM)
  have hd : d + (τ + M - d % M) % M = (d % M + (τ + M - d % M) % M) + M * (d / M) := by
    have := Nat.mod_add_div d M
    omega
  rw [htwo, hd, Nat.add_mul_mod_self_left, Nat.add_mod_mod,
    show d % M + (τ + M - d % M) = τ + M by omega, Nat.add_mod_right]

/-! ### Divisibility patterns -/

section Pattern

variable {Q C K : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Field K]

/-- The product `β_i = ∏_{c ≠ i} p_c`. -/
def patternBeta (p : C → ℕ) (i : C) : ℕ := ∏ c ∈ Finset.univ.erase i, p c

theorem dvd_patternBeta (p : C → ℕ) {i c : C} (h : c ≠ i) : p c ∣ patternBeta p i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

theorem not_dvd_patternBeta (p : C → ℕ) (hp : ∀ c, (p c).Prime) (hinj : Function.Injective p)
    (i : C) : ¬ p i ∣ patternBeta p i := by
  intro h
  obtain ⟨c, hc, hdvd⟩ := ((Nat.prime_iff.mp (hp i)).dvd_finsetProd_iff _).mp h
  have := (Nat.prime_dvd_prime_iff_eq (hp i) (hp c)).mp hdvd
  exact (Finset.mem_erase.mp hc).1 (hinj this).symm

theorem patternBeta_dvd (p : C → ℕ) (i : C) : patternBeta p i ∣ ∏ c, p c :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)

/-- **A degree `≡ β_i (mod B)` has the pattern of the class indicator of `i`.** -/
theorem patternField_of_modEq_beta (a : Q → C) (p : C → ℕ) (hp : ∀ c, (p c).Prime)
    (hinj : Function.Injective p) (i : C) {n : ℕ}
    (hn : n ≡ patternBeta p i [MOD ∏ c, p c]) (x : Q) :
    patternField (K := K) a p n x = if a x = i then 1 else 0 := by
  have hmod : ∀ c, n ≡ patternBeta p i [MOD p c] :=
    fun c => Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)) hn
  have hdvd : ∀ c, p c ∣ n ↔ c ≠ i := by
    intro c
    rw [(hmod c).dvd_iff (dvd_refl _)]
    constructor
    · rintro h rfl
      exact not_dvd_patternBeta p hp hinj c h
    · exact dvd_patternBeta p
  unfold patternField
  by_cases hx : a x = i
  · rw [ite_eq_left hx, ite_eq_left]
    intro c hc
    exact (hdvd c).mpr (hx ▸ hc)
  · rw [ite_eq_right hx, ite_eq_right]
    intro h
    exact (hdvd i).mp (h i (Ne.symm hx)) rfl

/-- **A degree divisible by `B` has the pattern of the field one.** -/
theorem patternField_of_dvd (a : Q → C) (p : C → ℕ) {n : ℕ} (hn : (∏ c, p c) ∣ n) (x : Q) :
    patternField (K := K) a p n x = 1 := by
  unfold patternField
  rw [ite_eq_left]
  intro c _
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)).trans hn

end Pattern

end SymPlGH.Paper.Witnesses
