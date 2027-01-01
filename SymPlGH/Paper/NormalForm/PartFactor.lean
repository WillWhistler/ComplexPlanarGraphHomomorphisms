module

public import SymPlGH.Paper.NormalForm.TypesForm
public import SymPlGH.Paper.NormalForm.ValueExplicit

/-!
# The factor of the Hadamard part by admissible multiplicities

Let `π(d)` be the common profile of the profile law, `π_{0,a}(d) = ε_a(d) π(d)`,
and let `n` be admissible multiplicities, `n_ρ` the multiplicity of the twins of
magnitude `ρ`. The power sums of the Hadamard part by `n` are
`∑_k n_k θ_{(0,a,k)}^d = p_D(d) ε_a(d)` with the explicit factor
`p_D(d) = ∑_ρ n_ρ π(d)_ρ`, the sum over the distinct magnitudes, and
`p_D(d) ≠ 0` unless every class vanishes at `d`
(`NormalForm.hadamardPart_powerSum_eq`, `NormalForm.hadamardPartFactor_ne_zero`).
This is the factor of the Hadamard part in Lemma 4.5(i): any factor `c(d)`
with the same power sums equals `p_D(d)` off the vanishing degrees
(`NormalForm.hadamardPart_factor_eq`).

With `p(d) = ∑_ρ ρ^d π(d)_ρ`, the local factor of Theorem 4.1 is the quotient
`r(d) = p(d) / p_D(d)`, and `r(d) = 0` at a vanishing degree
(`NormalForm.localFactor_eq_explicitFactor`); so Theorem 4.1 holds with this
explicit local factor (`NormalForm.homSum_eq_hadamardPartFactor`). The same
factors are given for the two sides of a bipartite normal form.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

section Profiles

variable {e m t : ℕ} {θ : (Fin e → Fin 2) → Fin m → Fin t → K} {ρ : Fin t → K}

variable (ρ) in
/-- **The factor `p_D(d) = ∑_ρ n_ρ π(d)_ρ`** of the Hadamard part by the
multiplicities `n`: the multiplicities of the distinct magnitudes against the
common profile `π(d)` of the profile law. -/
def partPowerSum (hP : ProfileLaw θ ρ) (n : Fin t → ℕ) (d : ℕ) : K :=
  profileForm ρ n (hP.vector d)

open Classical in
variable (ρ) in
/-- **The power sum `p(d) = ∑_ρ ρ^d π(d)_ρ` of the normal form**, the sum over the
distinct magnitudes. -/
def formPowerSum (hP : ProfileLaw θ ρ) (d : ℕ) : K :=
  ∑ r ∈ Finset.univ.image ρ, r ^ d * hP.vector d r

/-- With multiplicities depending only on the magnitude, the power sum of the
twins of index `a` at bit vector `0` is `p_D(d) ε_a(d)`. -/
theorem sum_mul_pow_zero_eq_partPowerSum (hP : ProfileLaw θ ρ) {n : Fin t → ℕ}
    (hn : ∀ k l, ρ k = ρ l → n k = n l) (a : Fin m) (d : ℕ) :
    ∑ k, (n k : K) * θ 0 a k ^ d = partPowerSum ρ hP n d * hP.multiplier a d := by
  rw [sum_mul_pow_eq_profileForm θ ρ n hn, hP.profile_eq, profileForm_smul, partPowerSum,
    mul_comm]

/-- At a degree where some class does not vanish, some multiplier is not zero. -/
theorem exists_multiplier_ne_zero (hP : ProfileLaw θ ρ) {d : ℕ}
    (hd : d ∉ vanishingDegrees θ ρ) : ∃ a, hP.multiplier a d ≠ 0 := by
  have hd' : ¬ ∀ a, phaseProfile θ ρ 0 a d = 0 := hd
  obtain ⟨a, ha⟩ := not_forall.1 hd'
  exact ⟨a, fun h0 => ha (by rw [hP.profile_eq, h0, zero_smul])⟩

/-- **`p_D(d)` is not zero unless `d` is a vanishing degree**, for admissible
multiplicities. -/
theorem partPowerSum_ne_zero (hP : ProfileLaw θ ρ) {n : Fin t → ℕ}
    (hn : AdmissibleMultiplicities θ ρ n) {d : ℕ} (hd : d ∉ vanishingDegrees θ ρ) :
    partPowerSum ρ hP n d ≠ 0 := by
  have hd' : ¬ ∀ a, phaseProfile θ ρ 0 a d = 0 := hd
  obtain ⟨a, ha⟩ := not_forall.1 hd'
  intro h0
  apply hn.2.2 a d ha
  rw [sum_mul_pow_zero_eq_partPowerSum hP hn.2.1, h0, zero_mul]

/-- **The factor is determined by the power sums**: a number `c` with
`∑_k n_k θ_{(0,a,k)}^d = c ε_a(d)` for every index `a` is `p_D(d)`, at a degree
that is not vanishing. -/
theorem eq_partPowerSum_of_powerSums (hP : ProfileLaw θ ρ) {n : Fin t → ℕ}
    (hn : ∀ k l, ρ k = ρ l → n k = n l) {d : ℕ} (hd : d ∉ vanishingDegrees θ ρ) {c : K}
    (hc : ∀ a, ∑ k, (n k : K) * θ 0 a k ^ d = c * hP.multiplier a d) :
    c = partPowerSum ρ hP n d := by
  obtain ⟨a, ha⟩ := exists_multiplier_ne_zero hP hd
  have h := (hc a).symm.trans (sum_mul_pow_zero_eq_partPowerSum hP hn a d)
  exact mul_right_cancel₀ ha h

/-- **The local factor is `p(d) / p_D(d)`**, and zero at a vanishing degree:
the quotient of twin sums `profileFactor` is the closed form `explicitFactor`
for the common profile and the factor `p_D`. -/
theorem profileFactor_eq_explicitFactor (hP : ProfileLaw θ ρ) {n : Fin t → ℕ}
    (hn : AdmissibleMultiplicities θ ρ n) (d : ℕ) :
    profileFactor θ ρ n d = explicitFactor θ ρ hP.vector (partPowerSum ρ hP n) d := by
  classical
  unfold profileFactor explicitFactor
  by_cases hv : ∀ a, phaseProfile θ ρ 0 a d = 0
  · have h : ¬ ∃ a, phaseProfile θ ρ 0 a d ≠ 0 := fun ⟨a, ha⟩ => ha (hv a)
    rw [dite_eq_right_iff.2 fun h' => absurd h' h, ite_eq_left hv]
  · have h : ∃ a, phaseProfile θ ρ 0 a d ≠ 0 := not_forall.1 hv
    rw [dite_eq_left h, ite_eq_right hv]
    have h₀ := Classical.choose_spec h
    have hε : hP.multiplier (Classical.choose h) d ≠ 0 :=
      fun h0 => h₀ (by rw [hP.profile_eq, h0, zero_smul])
    unfold partMoment
    rw [twinSum_multiplier_side (fun a d => hP.profile_eq a d),
      sum_mul_pow_zero_eq_partPowerSum hP hn.2.1, mul_comm (partPowerSum ρ hP n d)]
    exact mul_div_mul_left _ _ hε

end Profiles

/-! ### Nonbipartite normal forms -/

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **The factor `p_D(d) = ∑_ρ n_ρ π(d)_ρ` of the Hadamard part by the
multiplicities `n`.** -/
def hadamardPartFactor (n : Fin F.twins → ℕ) (d : ℕ) : K :=
  partPowerSum F.magnitude F.profileLaw n d

/-- **The power sum `p(d) = ∑_ρ ρ^d π(d)_ρ` of the normal form.** -/
def powerSum (d : ℕ) : K :=
  formPowerSum F.magnitude F.profileLaw d

/-- **The power sums of the Hadamard part by admissible multiplicities**: the
power sum of its class `a` at degree `d` is `p_D(d) ε_a(d)`, with
`p_D(d) = ∑_ρ n_ρ π(d)_ρ` (Lemma 4.5(i), the step on the factor). -/
theorem hadamardPart_powerSum_eq {n : Fin F.twins → ℕ} (hn : F.Admissible n)
    (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion 0 n hn.1).powerSum a d =
      F.hadamardPartFactor n d * F.profileLaw.multiplier a d := by
  rw [F.cellExpansion_powerSum]
  exact sum_mul_pow_zero_eq_partPowerSum F.profileLaw hn.2.1 a d

/-- **The factor `p_D(d)` is not zero unless `d` is a vanishing degree.** -/
theorem hadamardPartFactor_ne_zero {n : Fin F.twins → ℕ} (hn : F.Admissible n) {d : ℕ}
    (hd : d ∉ vanishingDegrees F.phase F.magnitude) : F.hadamardPartFactor n d ≠ 0 :=
  partPowerSum_ne_zero F.profileLaw hn hd

/-- **The factor of the Hadamard part is `p_D(d)`**: any factor `c(d)` for
which the power sums of the Hadamard part by admissible multiplicities are
`c(d) ε_a(d)` equals `p_D(d)` at every degree that is not vanishing. -/
theorem hadamardPart_factor_eq {n : Fin F.twins → ℕ} (hn : F.Admissible n) {c : ℕ → K}
    (hc : ∀ a d, (F.cellExpansion 0 n hn.1).powerSum a d = c d * F.profileLaw.multiplier a d)
    {d : ℕ} (hd : d ∉ vanishingDegrees F.phase F.magnitude) :
    c d = F.hadamardPartFactor n d :=
  eq_partPowerSum_of_powerSums F.profileLaw hn.2.1 hd fun a => by
    rw [← F.cellExpansion_powerSum 0 n hn.1]
    exact hc a d

/-- The Hadamard part by admissible multiplicities is a Hadamard part of the
normal form with the explicit factor `p_D`. -/
theorem hadamardPart_isHadamardPart_explicit {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → F.hadamardPartFactor n d ≠ 0) ∧
      (∀ d ∈ vanishingDegrees F.phase F.magnitude, ∀ a,
        (F.cellExpansion 0 n hn.1).powerSum a d = 0) ∧
      ∀ a d, (F.cellExpansion 0 n hn.1).powerSum a d =
        F.hadamardPartFactor n d * F.profileLaw.multiplier a d := by
  refine ⟨fun d hd => F.hadamardPartFactor_ne_zero hn hd, fun d hd a => ?_,
    F.hadamardPart_powerSum_eq hn⟩
  rw [F.cellExpansion_powerSum, sum_mul_pow_eq_profileForm F.phase F.magnitude n hn.2.1, hd a,
    profileForm_zero]

/-- **The local factor of Theorem 4.1 is `r(d) = p(d) / p_D(d)`**, and
`r(d) = 0` at a vanishing degree. -/
theorem localFactor_eq_explicitFactor {n : Fin F.twins → ℕ} (hn : F.Admissible n) (d : ℕ) :
    F.localFactor n d =
      explicitFactor F.phase F.magnitude F.profileLaw.vector (F.hadamardPartFactor n) d :=
  profileFactor_eq_explicitFactor F.profileLaw hn d

/-- At a degree that is not vanishing, `r(d) = p(d) / p_D(d)`. -/
theorem localFactor_eq_div {n : Fin F.twins → ℕ} (hn : F.Admissible n) {d : ℕ}
    (hd : d ∉ vanishingDegrees F.phase F.magnitude) :
    F.localFactor n d = F.powerSum d / F.hadamardPartFactor n d := by
  have hd' : ¬ ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0 := hd
  rw [F.localFactor_eq_explicitFactor hn, explicitFactor, ite_eq_right hd']
  rfl

/-- At a vanishing degree, `r(d) = 0`. -/
theorem localFactor_eq_zero {n : Fin F.twins → ℕ} (hn : F.Admissible n) {d : ℕ}
    (hd : d ∈ vanishingDegrees F.phase F.magnitude) : F.localFactor n d = 0 := by
  have hd' : ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0 := hd
  rw [F.localFactor_eq_explicitFactor hn, explicitFactor, ite_eq_left hd']

/-- **Theorem 4.1 with the explicit local factor.** For admissible
multiplicities `n` and every finite multigraph `G`, the value of the block is
`λ^{|E|}`, times at every vertex `r(deg v) = p(deg v) / p_D(deg v)` (zero at a
vanishing degree), times the value of the Hadamard part by `n`, times for every
Ising bit `j` the Ising sum with coupling `κ_j` and a sign at the vertices `v`
with `b_j(deg v) = 1`. -/
theorem homSum_eq_hadamardPartFactor [Fintype X] {n : Fin F.twins → ℕ} (hn : F.Admissible n)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = F.scale ^ Fintype.card E *
      (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector (F.hadamardPartFactor n)
        (G.degree v)) *
      homSum G (F.hadamardPart n) *
      ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j)
        (fun v => F.signVector (G.degree v) j) := by
  rw [F.homSum_eq_core hn G]
  simp only [F.localFactor_eq_explicitFactor hn]

end NormalForm

/-! ### Bipartite normal forms -/

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- The factor `p_D(d)` of the rows of the Hadamard part by the multiplicities `n`. -/
def rowPartFactor (n : Fin F.rowTwins → ℕ) (d : ℕ) : K :=
  partPowerSum F.rowMagnitude F.rowProfileLaw n d

/-- The factor `p_D(d)` of the columns of the Hadamard part by the multiplicities `n'`. -/
def colPartFactor (n' : Fin F.colTwins → ℕ) (d : ℕ) : K :=
  partPowerSum F.colMagnitude F.colProfileLaw n' d

/-- **The row power sums of the Hadamard part** by admissible multiplicities are
`p_D(d) ε_a(d)` with `p_D(d) = ∑_ρ n_ρ π(d)_ρ` for the rows. -/
theorem hadamardPart_rowPowerSum_eq {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion 0 0 n n' hn.1 hn'.1).rowPowerSum a d =
      F.rowPartFactor n d * F.rowProfileLaw.multiplier a d := by
  rw [F.cellExpansion_rowPowerSum]
  exact sum_mul_pow_zero_eq_partPowerSum F.rowProfileLaw hn.2.1 a d

/-- **The column power sums of the Hadamard part** by admissible multiplicities
are `p_D(d) ε_a(d)` with `p_D(d) = ∑_ρ n_ρ π(d)_ρ` for the columns. -/
theorem hadamardPart_colPowerSum_eq {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') (a : Fin F.order) (d : ℕ) :
    (F.cellExpansion 0 0 n n' hn.1 hn'.1).colPowerSum a d =
      F.colPartFactor n' d * F.colProfileLaw.multiplier a d := by
  rw [F.cellExpansion_colPowerSum]
  exact sum_mul_pow_zero_eq_partPowerSum F.colProfileLaw hn'.2.1 a d

theorem rowPartFactor_ne_zero {n : Fin F.rowTwins → ℕ} (hn : F.RowAdmissible n) {d : ℕ}
    (hd : d ∉ vanishingDegrees F.rowPhase F.rowMagnitude) : F.rowPartFactor n d ≠ 0 :=
  partPowerSum_ne_zero F.rowProfileLaw hn hd

theorem colPartFactor_ne_zero {n' : Fin F.colTwins → ℕ} (hn' : F.ColAdmissible n') {d : ℕ}
    (hd : d ∉ vanishingDegrees F.colPhase F.colMagnitude) : F.colPartFactor n' d ≠ 0 :=
  partPowerSum_ne_zero F.colProfileLaw hn' hd

end BipartiteNormalForm

end SymPlGH.Paper
