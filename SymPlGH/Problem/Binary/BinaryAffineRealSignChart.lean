module

public import SymPlGH.Problem.Binary.BinaryAffineCoordinates
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback

/-!
# Real affine phases on a linear Boolean chart

On a supported chart, a normalized affine table taking real signs
has an even mod-four exponent. Halving that exponent gives a Boolean
quadratic refinement with its exact sign character.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core
open LinearMap (BilinForm)

/-- On a supported affine chart, an affine signature is its value
at the chart origin times a normalized mod-four quadratic phase. -/
theorem IsCFGWBinaryAffine.exists_fourthPhase_on_affineChart
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : Statement.Signature ℂ 2) (affine : IsCFGWBinaryAffine Complex.I f)
    (offset : Fin f.arity → ZMod 2)
    (chart : V →ₗ[ZMod 2] (Fin f.arity → ZMod 2))
    (supported : ∀ x, f.table ((binaryWordBitsEquiv f.arity).symm (offset + chart x)) ≠ 0) :
    ∃ (B : BilinForm (ZMod 2) V) (phase : BooleanModFourQuadratic B),
      ∀ x, f.table ((binaryWordBitsEquiv f.arity).symm (offset + chart x)) =
        f.table ((binaryWordBitsEquiv f.arity).symm offset) * fourthPhase Complex.I (phase x) := by
  obtain ⟨scalar, rows, terms, table⟩ := affine
  let phase := affineCoefficientPhase terms
  let constant := affineCoefficientOffsetExponent terms
  let word := (binaryWordBitsEquiv f.arity).symm
  have raw (x : V) :
      f.table (word (offset + chart x)) = scalar * fourthPhase Complex.I (constant + phase (offset + chart x)) := by
    have rowSupport : BinaryAffineSupport rows (word (offset + chart x)) := by
      by_contra outside
      exact supported x (by rw [table, ite_eq_right outside])
    rw [table, ite_eq_left rowSupport, affineCoefficientRawExponent_eq]
    simp only [word, binaryWordBits_wordBitsEquiv_symm, constant, phase]
  have origin : f.table (word offset) = scalar * fourthPhase Complex.I (constant + phase offset) := by
    simpa only [map_zero, add_zero] using raw (0 : V)
  refine ⟨_, phase.affinePullback offset chart, fun x => ?_⟩
  rw [raw, origin, phase.affinePullback_reconstruct offset chart, ← add_assoc,
    fourthPhase_add _ Complex.I_sq, mul_assoc]

private def halfEvenPhase (phase : ZMod 4) : ZMod 2 := if phase = 2 then 1 else 0

private theorem evenLift_halfEven_of_realSign (phase : ZMod 4)
    (signed : fourthPhase Complex.I phase = 1 ∨ fourthPhase Complex.I phase = -1) :
    evenLift (halfEvenPhase phase) = phase := by
  fin_cases phase
  · rfl
  · exfalso
    change Complex.I ^ (1 : ℕ) = 1 ∨ Complex.I ^ (1 : ℕ) = -1 at signed
    simp only [pow_one] at signed
    rcases signed with one | minus
    · have imag := congrArg Complex.im one
      norm_num at imag
    · have imag := congrArg Complex.im minus
      norm_num at imag
  · rfl
  · exfalso
    change Complex.I ^ 3 = 1 ∨ Complex.I ^ 3 = -1 at signed
    have cube : Complex.I ^ 3 = -Complex.I := by
      calc
        _ = Complex.I ^ 2 * Complex.I := pow_succ _ _
        _ = _ := by rw [Complex.I_sq]; ring
    rw [cube] at signed
    rcases signed with one | minus
    · have imag := congrArg Complex.im one
      norm_num at imag
    · have imag := congrArg Complex.im minus
      norm_num at imag

/-- An affine table equal to one at the zero word restricts to an
ordinary Boolean quadratic sign on any supported linear chart on
which its entries are real signs. -/
theorem IsCFGWBinaryAffine.exists_realSign_on_linearChart
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : Statement.Signature ℂ 2) (affine : IsCFGWBinaryAffine Complex.I f)
    (vacuum : f.table (fun _ => 0) = 1)
    (chart : V →ₗ[ZMod 2] (Fin f.arity → ZMod 2))
    (supported : ∀ x, f.table ((binaryWordBitsEquiv f.arity).symm (chart x)) ≠ 0)
    (signed : ∀ x, f.table ((binaryWordBitsEquiv f.arity).symm (chart x)) = 1 ∨
      f.table ((binaryWordBitsEquiv f.arity).symm (chart x)) = -1) :
    ∃ (B : BilinForm (ZMod 2) V) (phase : BooleanQuadraticRefinement B),
      ∀ x, f.table ((binaryWordBitsEquiv f.arity).symm (chart x)) = booleanSign (K := ℂ) (phase x) := by
  let word := fun x => (binaryWordBitsEquiv f.arity).symm (chart x)
  obtain ⟨B, chartPhase, raw⟩ := affine.exists_fourthPhase_on_affineChart f 0 chart
    (fun x => by simpa only [zero_add] using supported x)
  have first : (binaryWordBitsEquiv f.arity).symm 0 = fun _ => 0 := rfl
  have read (x : V) :
      f.table (word x) = fourthPhase Complex.I (chartPhase x) := by
    simpa only [word, first, zero_add, vacuum, one_mul] using raw x
  have even (x : V) : evenLift (halfEvenPhase (chartPhase x)) = chartPhase x := by
    apply evenLift_halfEven_of_realSign
    rw [← read]
    exact signed x
  let phase : BooleanQuadraticRefinement B := {
    toFun := fun x => halfEvenPhase (chartPhase x)
    polar := by
      intro x y
      apply evenLift_injective
      rw [evenLift_add, evenLift_add, even, even, even, chartPhase.polar] }
  refine ⟨_, phase, fun x => ?_⟩
  change f.table (word x) = booleanSign (K := ℂ) (halfEvenPhase (chartPhase x))
  rw [read, ← fourthPhase_evenLift _ Complex.I_sq, even]

end SymPlGH.GHStatement
