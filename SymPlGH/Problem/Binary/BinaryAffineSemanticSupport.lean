module

public import SymPlGH.Problem.Binary.BinaryAffineSupportOrbit
public import SymPlGH.Problem.Binary.BinaryNondegenerateWitness
public import SymPlGH.Core.CaiFuAffineParityPhase
public import SymPlGH.Core.Boolean.BooleanQuadraticBlocks

/-!
# The support of a CFGW affine Boolean signature

The affine class in CFGW Definition 2.5 uses Boolean linear support
equations and a fourth-root phase given by a finite sum of affine
Boolean forms. The coefficient-row representation below is the same
finite form used by the Cai–Fu evaluator. For a nonzero
affine signature, its nonzero support is exactly the row solution set.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement
open SymPlGH.Core
open Classical

/-- A binary port word as a vector over `ZMod 2`. -/
def binaryWordBits {n : ℕ} (x : Fin n → Fin 2) :
    Fin n → ZMod 2 :=
  fun i => if x i = 1 then 1 else 0

/-- Evaluating an affine row at a word is its coefficient linear form. -/
theorem binaryAffineRowEval_eq_coefficientLinear
    {n : ℕ} (row : Fin n → ZMod 2)
    (x : Fin n → Fin 2) :
    binaryAffineRowEval row x =
      affineCoefficientLinear row (binaryWordBits x) := by
  classical
  simp [binaryAffineRowEval, binaryOneSupport, binaryWordBits,
    affineCoefficientLinear, Finset.sum_filter]

/-- CFGW Definition 2.5 in finite coefficient-row form. The list of
phase terms is a sum of affine Boolean linear forms evaluated modulo
four. A supplied fourth root `ι` is checked separately. -/
def IsCFGWBinaryAffine {K : Type} [Field K]
    (ι : K) (f : Statement.Signature K 2) : Prop :=
  ∃ (scalar : K)
    (rows : List ((Fin f.arity → ZMod 2) × ZMod 2))
    (terms : List (AffineParityCoefficientTerm f.arity)),
    ∀ x : Fin f.arity → Fin 2,
      f.table x =
        if BinaryAffineSupport rows x then
          scalar * fourthPhase ι
            (affineCoefficientRawExponent terms (binaryWordBits x))
        else 0

/-- A nonzero signature in the CFGW affine class has exactly the
Boolean row solution set as its nonzero support. -/
theorem IsCFGWBinaryAffine.is_binary_affine_support
    {K : Type} [Field K]
    (ι : K) (hι : ι ^ 2 = -1)
    (f : Statement.Signature K 2)
    (haffine : IsCFGWBinaryAffine ι f)
    (hnonzero : ∃ x : Fin f.arity → Fin 2, f.table x ≠ 0) :
    IsBinaryAffineSupport f := by
  obtain ⟨scalar, rows, terms, htable⟩ := haffine
  obtain ⟨x0, hx0⟩ := hnonzero
  have hscalar : scalar ≠ 0 := by
    intro hz
    have hzero : f.table x0 = 0 := by
      rw [htable x0]
      simp [hz]
    exact hx0 hzero
  have hroot : ι ≠ 0 := by
    intro hz
    rw [hz] at hι
    norm_num at hι
  refine ⟨rows, ?_⟩
  intro x
  rw [htable x]
  by_cases hs : BinaryAffineSupport rows x
  · simp [hs, hscalar, fourthPhase, hroot]
  · simp [hs]

end SymPlGH.GHStatement
