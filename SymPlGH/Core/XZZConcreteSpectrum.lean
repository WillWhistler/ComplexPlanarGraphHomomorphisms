module

public import SymPlGH.Core.XZZConjugateSpectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Numeric facts about the XZZ device eigenvalues

Xia–Zhang–Zhao (2007), Lemma 8, gives the positive spectrum
`26, (209 + √32793)/2, (209 - √32793)/2`. These arithmetic facts
establish the inequalities needed by the conjugate-pair separation
lemma. The field conjugation step is separate.
-/

@[expose] public section

namespace SymPlGH.XZZ

private theorem sqrt32793_sq :
    (Real.sqrt (32793 : ℝ)) ^ 2 = 32793 := by
  exact Real.sq_sqrt (by norm_num)

private theorem sqrt32793_pos :
    0 < Real.sqrt (32793 : ℝ) :=
  Real.sqrt_pos.2 (by norm_num)

private theorem sqrt32793_lt_209 :
    Real.sqrt (32793 : ℝ) < 209 := by
  nlinarith [sqrt32793_sq, Real.sqrt_nonneg (32793 : ℝ)]

/-- The rational eigenvalue of the four-state XZZ device. -/
def xzzAlpha : ℝ := 26

/-- The larger irrational eigenvalue of the four-state XZZ device. -/
noncomputable def xzzBeta : ℝ :=
  ((209 : ℝ) + Real.sqrt 32793) / 2

/-- The smaller irrational eigenvalue of the four-state XZZ device. -/
noncomputable def xzzGamma : ℝ :=
  ((209 : ℝ) - Real.sqrt 32793) / 2

/-- The eigenvalue `α` is positive. -/
theorem xzzAlpha_pos : 0 < xzzAlpha := by
  norm_num [xzzAlpha]

/-- The eigenvalue `β` is positive. -/
theorem xzzBeta_pos : 0 < xzzBeta := by
  dsimp [xzzBeta]
  nlinarith [sqrt32793_pos]

/-- The eigenvalue `γ` is positive. -/
theorem xzzGamma_pos : 0 < xzzGamma := by
  dsimp [xzzGamma]
  nlinarith [sqrt32793_lt_209]

/-- The eigenvalues `β` and `γ` are distinct. -/
theorem xzzBeta_ne_xzzGamma : xzzBeta ≠ xzzGamma := by
  dsimp [xzzBeta, xzzGamma]
  nlinarith [sqrt32793_pos]

/-- `β γ = 2722`. -/
theorem xzzBeta_mul_xzzGamma :
    xzzBeta * xzzGamma = 2722 := by
  dsimp [xzzBeta, xzzGamma]
  nlinarith [sqrt32793_sq]

/-- `α ^ 2 ≠ β γ`. -/
theorem xzzAlpha_sq_ne_conjugate_product :
    xzzAlpha ^ 2 ≠ xzzBeta * xzzGamma := by
  rw [xzzBeta_mul_xzzGamma]
  norm_num [xzzAlpha]

/-- The concrete XZZ spectral separation reduces to conjugating any
relation in the quadratic number field and then returning to its
chosen real embedding. -/
theorem xzzSpectrum_no_homogeneous_relation_of_swap
    (hswap : ∀ l m k : ℤ,
      xzzAlpha ^ l * xzzBeta ^ m * xzzGamma ^ k = 1 →
      xzzAlpha ^ l * xzzBeta ^ k * xzzGamma ^ m = 1) :
    ∀ l m k : ℤ,
      l + m + k = 0 →
      xzzAlpha ^ l * xzzBeta ^ m * xzzGamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0 :=
  no_homogeneous_relation_of_conjugate_pair
    xzzAlpha xzzBeta xzzGamma
    xzzAlpha_pos xzzBeta_pos xzzGamma_pos
    xzzBeta_ne_xzzGamma xzzAlpha_sq_ne_conjugate_product
    hswap

end SymPlGH.XZZ
