module

public import SymPlGH.Evaluation.Odd.Matching.UnitalProjection

/-!
# Lines of an actual resolution are spanned by unitaries (Lemma 15.21, first step)

Lemma 15.21, on a matrix block `X = M_n` with its standard trace
`⟨x, y⟩ = n Tr(x^* y)`, `d = dim X = n²`.

Let `b_a` be unit generators of the selected lines of an actual resolution of `X` into lines,
`b_0 = η / d^{1/2} = 1/n` at the unit position. The controlled operator
`m (P_a ⊗ I) m^*` acts at position `a` by left multiplication by `b_a b_a^*`; Lemma 13.1 applied to
it, with the control retained, gives one scalar `c` and projections `Π_a` with
`b_a b_a^* = c Π_a` for every `a` (hypothesis `controlledR1`). At the unit position
`b_0 b_0^* = 1/d`, so `c = 1/d`; the trace `Tr(b_a b_a^*) = 1/n` then forces `Π_a = 1`, and
`u_a := n b_a` is unitary (`unitary_of_resolution`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {n A : Type} [Fintype n] [DecidableEq n] [Nonempty n]

/-- A projection of full trace is the identity. -/
theorem eq_one_of_trace {p : Matrix n n ℂ} (idem : p * p = p) (herm : pᴴ = p)
    (tr : trace p = Fintype.card n) : p = 1 := by
  have q_idem : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul,mul_sub,mul_sub,idem]; simp
  have trq : trace ((1 - p)ᴴ * (1 - p)) = 0 := by
    rw [conjTranspose_sub,conjTranspose_one,herm,q_idem,trace_sub,trace_one,tr,sub_self]
  have := trace_conjTranspose_mul_self_eq_zero_iff.mp trq
  exact (sub_eq_zero.mp this).symm

end SymPlGH.Evaluation.Odd.Matching
