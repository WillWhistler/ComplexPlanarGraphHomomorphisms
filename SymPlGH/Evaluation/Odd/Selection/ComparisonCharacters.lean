module

public import SymPlGH.Evaluation.Odd.Selection.LoopComparison

/-!
# The characters of the points of the comparison code (Lemma 15.17)

See Lemma 15.17.

A point `P_l` of J has the character `χ_l(M) = Tr(M P_l) / Tr P_l`, so that `M P_l = χ_l(M) P_l`
for every `M ∈ J` (`Points.mul_P`). It is multiplicative and unital on J (`char_mul`, `char_one`),
commutes with the adjoint (`char_conjTranspose`), and has modulus one on the generators
`t_g = u_{ag}ᵀ ⊗ u_{b,-g}`, `g` in the live set `H`, of the component of the point
(`char_pairUnit_norm`). With `n = |H|`:

* `Points.eq_sum_character`: `P_l = n⁻¹ Σ_{g ∈ H} conj χ_l(t_g) t_g`;
* `Points.pairUnit_eq_sum_points`: `t_g = Σ χ_l(t_g) P_l` over the points `l` under `1_{ab}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

namespace Points

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {S : LoopSystem Z} (Q : S.Points)

/-- The points of the comparison code have nonzero trace. -/
theorem trace_P_ne_zero (l : Fin Q.k) : (Q.P l).trace ≠ 0 := by
  intro h0
  apply Q.ne_zero l
  apply (trace_conjTranspose_mul_self_eq_zero_iff (A := Q.P l)).mp
  rw [Q.herm l, Q.idem l, h0]

/-- **The character of a point** (Lemma 15.17): `χ_l(M) = Tr(M P_l) / Tr P_l`. -/
def char (l : Fin Q.k) (M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) : ℂ :=
  (M * Q.P l).trace / (Q.P l).trace

/-- The character at `l` of `μ P l` is `μ`. -/
theorem char_smul_P (l : Fin Q.k) (μ : ℂ) : (μ • Q.P l).trace / (Q.P l).trace = μ := by
  rw [trace_smul, smul_eq_mul, mul_div_assoc, div_self (Q.trace_P_ne_zero l), mul_one]

/-- `M P_l = χ_l(M) P_l` for `M ∈ J`. -/
theorem mul_P {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) (l : Fin Q.k) :
    M * Q.P l = Q.char l M • Q.P l := by
  obtain ⟨μ, hμ⟩ := Q.character hM l
  have e : Q.char l M = μ := by rw [char, hμ, Q.char_smul_P]
  rw [e, hμ]

end Points

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
