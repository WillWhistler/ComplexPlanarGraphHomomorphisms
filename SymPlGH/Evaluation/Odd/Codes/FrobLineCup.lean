module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergedLines
public import SymPlGH.Evaluation.Frames.MergedFramePairTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# The star of the code lines is the transposed cup

Section 13 (a code is a special dagger Frobenius algebra with the cup `m^* η`; its star is
`a^* = (I ⊗ a^*)(m^* η)`), Lemma 13.27 (the code cup between two frames).

* `FrobCodeFamily.codeCup_lineMul_mk`, `FrobCodeFamily.codeCup_lineMul_ne`: the cup of the codes on the lines
  (`Frames.codeCup` of `lineMul` and `lineUnit`) is the cup of the code of the common sort, zero between sorts.
* `FrobCodeFamily.lineAdj_eq_codeCup`: **the star of the code lines is the transposed cup**,
  `κ(c, c') = cup(c', c)`, the hypothesis of `Frames.pairTest_of_laws` on the code lines of a Frobenius code family.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The cup of the codes on two lines of one sort is the cup of the code of the sort.** -/
theorem codeCup_lineMul_mk (s : σ) (h h' : (F.code s).H) :
    codeCup F.lineMul F.lineUnit ⟨s, h⟩ ⟨s, h'⟩ = (F.code s).cup h h' := by
  rw [codeCup, Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp [lineMul, lineUnit, FrobCode.cup, Matrix.mul_apply]
  · intro t _ ht
    refine Finset.sum_eq_zero fun y _ => ?_
    have hc : ¬s = t := fun hh => ht hh.symm
    simp [lineMul, hc]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- **The cup of the codes on two lines of different sorts is zero.** -/
theorem codeCup_lineMul_ne (c c' : F.LineP) (hne : c.1 ≠ c'.1) : codeCup F.lineMul F.lineUnit c c' = 0 := by
  rw [codeCup]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hc : ¬(c.1 = x.1 ∧ c'.1 = x.1) := fun hh => hne (hh.1.trans hh.2.symm)
  simp [lineMul, hc]

/-- **The star of the code lines is the transposed cup** (Section 13): `κ(c, c') = cup(c', c)`. -/
theorem lineAdj_eq_codeCup (c c' : F.LineP) : F.lineAdj c c' = codeCup F.lineMul F.lineUnit c' c := by
  obtain ⟨s, h⟩ := c
  obtain ⟨s', h'⟩ := c'
  by_cases hs : s' = s
  · subst hs
    rw [codeCup_lineMul_mk]
    simp [lineAdj]
  · rw [codeCup_lineMul_ne F _ _ hs]
    simp [lineAdj, hs]

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
