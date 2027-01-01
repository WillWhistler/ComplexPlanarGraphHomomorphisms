module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic.NormNum
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Sign-pattern counts from signatures (Lemma 17.29)

For a finite set `R` of points and functions `p₁, …, p_k` with values in
`{-1, 0, 1}`, write `σ(e) = ∑_{x∈R} ∏ᵢ pᵢ(x)^{eᵢ}` for `e ∈ {0,1,2}^k`.  Since the
`3 × 3` matrix `(t^e)` with rows `e = 0, 1, 2` and columns `t = -1, 0, 1` is
invertible, the vector of counts `#{x ∈ R | (pᵢ(x))ᵢ = s}` is the image of `σ`
under the inverse of its `k`-th tensor power.  `invTensor` applies that inverse
one tensor factor at a time.

`signCount_eq` is the statement for polynomials `pᵢ` over a linearly ordered
field, with `σ(e)` the sum of the signs of `∏ᵢ pᵢ^{eᵢ}` over `R`.  Combined with
Hermite's theorem (`hermite_signSum`) for `R` the real roots of a square-free `Q`
this is the step of Section 45 in which these signatures give the counts.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Finset Polynomial

/-- The inverse of the matrix `(t^e)_{e ∈ {0,1,2}, t ∈ {-1,0,1}}`: row `s`. -/
def signInv : SignType → Fin 3 → ℚ
  | .neg, 0 => 0
  | .neg, 1 => -1 / 2
  | .neg, 2 => 1 / 2
  | .zero, 0 => 1
  | .zero, 1 => 0
  | .zero, 2 => -1
  | .pos, 0 => 0
  | .pos, 1 => 1 / 2
  | .pos, 2 => 1 / 2

/-- `signInv` is the inverse of `(t^e)`: `∑ₑ signInv s e * t^e = [t = s]`. -/
theorem sum_signInv (s t : SignType) :
    ∑ e : Fin 3, signInv s e * ((t : ℚ)) ^ (e : ℕ) = if t = s then 1 else 0 := by
  cases s <;> cases t <;> simp [Fin.sum_univ_three, signInv] <;> norm_num

/-- Apply the inverse of the `k`-th tensor power of `(t^e)` to a vector indexed by
exponent lists, and read the entry at the sign list `s`. -/
def invTensor : List SignType → (List (Fin 3) → ℚ) → ℚ
  | [], σ => σ []
  | s :: t, σ =>
    signInv s 0 * invTensor t (fun es => σ (0 :: es)) +
      signInv s 1 * invTensor t (fun es => σ (1 :: es)) +
      signInv s 2 * invTensor t (fun es => σ (2 :: es))

/-- The inverse sign tensor at `s :: t` is the sum over the first coordinate of the inverse sign
    entry times the inverse tensor at `t`. -/
theorem invTensor_cons (s : SignType) (t : List SignType) (σ : List (Fin 3) → ℚ) :
    invTensor (s :: t) σ = ∑ e : Fin 3, signInv s e * invTensor t (fun es => σ (e :: es)) := by
  simp [invTensor, Fin.sum_univ_three]

/-- The inverse tensor of a finite sum is the sum of the inverse tensors. -/
theorem invTensor_sum {ι : Type*} (I : Finset ι) (t : List SignType)
    (F : ι → List (Fin 3) → ℚ) :
    invTensor t (fun es => ∑ i ∈ I, F i es) = ∑ i ∈ I, invTensor t (F i) := by
  induction t generalizing F with
  | nil => rfl
  | cons s t ih =>
    simp only [invTensor_cons]
    simp_rw [ih, Finset.mul_sum]
    exact Finset.sum_comm

/-- The inverse tensor commutes with scalars. -/
theorem invTensor_smul (t : List SignType) (c : ℚ) (F : List (Fin 3) → ℚ) :
    invTensor t (fun es => c * F es) = c * invTensor t F := by
  induction t generalizing F with
  | nil => rfl
  | cons s t ih =>
    simp only [invTensor_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]; ring

/-- `∏ᵢ pᵢ(x)^{eᵢ}` for sign-valued `pᵢ`; extra entries of either list are ignored. -/
def signPowProd {α : Type*} : List (α → SignType) → List (Fin 3) → α → ℚ
  | p :: ps, e :: es, x => ((p x : SignType) : ℚ) ^ (e : ℕ) * signPowProd ps es x
  | _, _, _ => 1

/-- The single-point case: the inverse tensor recovers the indicator of the sign
list at `x`. -/
theorem invTensor_signPowProd {α : Type*} (ps : List (α → SignType)) (x : α)
    (s : List SignType) (hs : s.length = ps.length) :
    invTensor s (fun es => signPowProd ps es x) = if ps.map (fun p => p x) = s then 1 else 0 := by
  induction ps generalizing s with
  | nil =>
    cases s with
    | nil => simp [invTensor, signPowProd]
    | cons _ _ => simp at hs
  | cons p ps ih =>
    cases s with
    | nil => simp at hs
    | cons s t =>
      simp only [List.length_cons, add_left_inj] at hs
      rw [invTensor_cons]
      simp only [signPowProd]
      simp_rw [invTensor_smul, ih t hs, ← mul_assoc, ← Finset.sum_mul, sum_signInv]
      simp only [List.map_cons, List.cons.injEq]
      by_cases h1 : p x = s <;> by_cases h2 : ps.map (fun p => p x) = t <;> simp [h1, h2]

/-- **Sign-pattern counts** (abstract form, Lemma 17.29): the number of points of
`R` with sign list `s` is `invTensor s σ` for `σ(e) = ∑_{x∈R} ∏ᵢ pᵢ(x)^{eᵢ}`. -/
theorem card_filter_eq_invTensor {α : Type*} (R : Finset α) (ps : List (α → SignType))
    (s : List SignType) (hs : s.length = ps.length) :
    ((R.filter (fun x => ps.map (fun p => p x) = s)).card : ℚ) =
      invTensor s (fun es => ∑ x ∈ R, signPowProd ps es x) := by
  classical
  rw [invTensor_sum]
  simp_rw [invTensor_signPowProd ps _ s hs]
  rw [Finset.sum_boole]

section Polynomials

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `∏ᵢ pᵢ^{eᵢ}`; extra entries of either list are ignored. -/
noncomputable def powProd {R : Type*} [CommSemiring R] : List R[X] → List (Fin 3) → R[X]
  | p :: ps, e :: es => p ^ (e : ℕ) * powProd ps es
  | _, _ => 1

/-- The sign of a power product at `x` is the product of the powers of the signs. -/
theorem sign_eval_powProd (ps : List K[X]) (es : List (Fin 3)) (x : K) :
    (((SignType.sign ((powProd ps es).eval x) : SignType) : ℤ) : ℚ) =
      signPowProd (ps.map fun p y => SignType.sign (p.eval y)) es x := by
  induction ps generalizing es with
  | nil => cases es <;> simp [powProd, signPowProd]
  | cons p ps ih =>
    cases es with
    | nil => simp [powProd, signPowProd]
    | cons e es =>
      simp only [powProd, signPowProd, List.map_cons, eval_mul, eval_pow, sign_mul, sign_pow,
        ← ih es]
      push_cast
      ring

/-- **Sign-pattern counts for polynomials** (Lemma 17.29).  For a finite set `R`,
polynomials `p₁, …, p_k` and a sign list `s` of length `k`, the number of
`x ∈ R` with `(sign pᵢ(x))ᵢ = s` is `invTensor s σ`, where
`σ(e) = ∑_{x ∈ R} sign (∏ᵢ pᵢ^{eᵢ})(x)` for `e ∈ {0,1,2}^k`. -/
theorem signCount_eq (R : Finset K) (ps : List K[X]) (s : List SignType)
    (hs : s.length = ps.length) :
    ((R.filter (fun x => ps.map (fun p => SignType.sign (p.eval x)) = s)).card : ℚ) =
      invTensor s (fun es =>
        ((∑ x ∈ R, ((SignType.sign ((powProd ps es).eval x) : SignType) : ℤ) : ℤ) : ℚ)) := by
  have h := card_filter_eq_invTensor R (ps.map fun p y => SignType.sign (p.eval y)) s
    (by simpa using hs)
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  congr 1
  funext es
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sign_eval_powProd]
  norm_cast

end Polynomials

end SymPlGH.Decision.RealTest
