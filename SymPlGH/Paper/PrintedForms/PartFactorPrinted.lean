module

public import SymPlGH.Paper.NormalForm.PartFactor

/-!
# Hadamard parts by multiplicities, with the factor `p_D(d)`

Lemma 4.5(i) of the paper: for admissible multiplicities `n`, the Hadamard part by
`n` is a Hadamard part of the normal form, and the factor of its power sums is the
explicit `p_D(d) = ∑_ρ n_ρ π(d)_ρ`. A Hadamard part is a twinned expansion of the
Hadamard factor together with a factor `c(d)`, nonzero off the vanishing degrees,
such that the power sums vanish at the vanishing degrees and are `c(d) ε_a(d)` at
every degree (`IsHadamardPart`). The statements below give that expansion with
`c = p_D`, for normal forms and for both sides of bipartite normal forms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open scoped BigOperators

variable {K : Type} [Field K]

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **Lemma 4.5(i)**: for admissible multiplicities `n`, the Hadamard part by `n` is
a Hadamard part of the normal form with the factor `p_D(d)`: a twinned expansion
of the Hadamard factor whose power sums are `p_D(d) ε_a(d)` and vanish at the
vanishing degrees, with `p_D(d) ≠ 0` at every other degree. -/
theorem isHadamardPartOf_hadamardPart_factor {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    ∃ T : TwinnedExpansion F.hadamard (F.hadamardPart n),
      (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → F.hadamardPartFactor n d ≠ 0) ∧
      (∀ d ∈ vanishingDegrees F.phase F.magnitude, ∀ a, T.powerSum a d = 0) ∧
      ∀ a d, T.powerSum a d = F.hadamardPartFactor n d * F.profileLaw.multiplier a d :=
  ⟨F.cellExpansion 0 n hn.1, F.hadamardPart_isHadamardPart_explicit hn⟩

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- **Lemma 4.5(i), bipartite**: for admissible multiplicities `n` on the rows and
`n'` on the columns, the Hadamard part is a Hadamard part of the bipartite normal
form with the factors `p_D(d)` of the rows and of the columns: a twinned
expansion of the Hadamard factor whose row and column power sums are the factor
times the multipliers and vanish at the vanishing degrees of their side, with
the factors nonzero at every other degree. -/
theorem isHadamardPartOf_hadamardPart_factor {n : Fin F.rowTwins → ℕ}
    {n' : Fin F.colTwins → ℕ} (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    ∃ T : TwinnedBlockExpansion F.hadamard (F.hadamardPart n n'),
      ((∀ d, d ∉ vanishingDegrees F.rowPhase F.rowMagnitude → F.rowPartFactor n d ≠ 0) ∧
        (∀ d ∈ vanishingDegrees F.rowPhase F.rowMagnitude, ∀ a, T.rowPowerSum a d = 0) ∧
        ∀ a d, T.rowPowerSum a d = F.rowPartFactor n d * F.rowProfileLaw.multiplier a d) ∧
      ((∀ d, d ∉ vanishingDegrees F.colPhase F.colMagnitude → F.colPartFactor n' d ≠ 0) ∧
        (∀ d ∈ vanishingDegrees F.colPhase F.colMagnitude, ∀ a, T.colPowerSum a d = 0) ∧
        ∀ a d, T.colPowerSum a d = F.colPartFactor n' d * F.colProfileLaw.multiplier a d) := by
  refine ⟨F.cellExpansion 0 0 n n' hn.1 hn'.1,
    ⟨fun d hd => F.rowPartFactor_ne_zero hn hd, fun d hd a => ?_,
      F.hadamardPart_rowPowerSum_eq hn hn'⟩,
    ⟨fun d hd => F.colPartFactor_ne_zero hn' hd, fun d hd a => ?_,
      F.hadamardPart_colPowerSum_eq hn hn'⟩⟩
  · have h := F.cellExpansion_rowPowerSum 0 0 n n' hn.1 hn'.1 a d
    rw [sum_mul_pow_eq_profileForm F.rowPhase F.rowMagnitude n hn.2.1, hd a,
      profileForm_zero] at h
    exact h
  · have h := F.cellExpansion_colPowerSum 0 0 n n' hn.1 hn'.1 a d
    rw [sum_mul_pow_eq_profileForm F.colPhase F.colMagnitude n' hn'.2.1, hd a,
      profileForm_zero] at h
    exact h

end BipartiteNormalForm

end SymPlGH.Paper
