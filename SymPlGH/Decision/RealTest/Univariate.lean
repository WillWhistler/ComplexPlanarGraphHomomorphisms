module

public import SymPlGH.Decision.RealTest.Hermite
public import SymPlGH.Decision.RealTest.Diagonalize
public import SymPlGH.Decision.RealTest.SignCounts
public import SymPlGH.Decision.RealTest.Samples
public import SymPlGH.Decision.RealTest.SquareFree
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Deciding a univariate sign condition over `ℝ` (Lemma 17.29)

`decideSigns ps cs` decides, by explicit rational arithmetic, whether some real `x`
gives each polynomial `ps[i]` (a coefficient list over `ℚ`, constant term first) a
sign allowed by `cs[i]`.  It follows Lemma 17.29:

1. Zero polynomials have sign zero everywhere and are removed.
2. For the remaining family `F` with product `P`, a sign list is realized iff it is
   one of the two tail lists (leading coefficients and degrees) or is realized at a
   real root of `P` or of `P'` (`sample_points`).
3. The real roots of `P` (resp. `P'`) are those of its monic square-free part `Q`
   (`sqfreeL`, Euclidean algorithm).  For each `e ∈ {0,1,2}^k` the signature of the
   trace form of `b = ∏ Fᵢ^{eᵢ}` on `ℚ[X]/(Q)` is computed by congruence
   diagonalization (`listSignature`); by Hermite's theorem it is
   `∑_{Q(r)=0, r∈ℝ} sign b(r)` (`hermite_signSum`), and the inverse tensor power of
   the `3 × 3` matrix recovers the number of real roots with each sign list
   (`signCount_eq`).

`decideSigns_iff` is the specification.  `signature_hermiteMatrix` is Hermite's
theorem for the signature of the real trace form as an invariant.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial

/-- An allowed set of signs for one polynomial. -/
structure SignCondition where
  /-- negative values allowed -/
  neg : Bool
  /-- zero allowed -/
  zero : Bool
  /-- positive values allowed -/
  pos : Bool
  deriving DecidableEq, Repr

/-- Whether a sign is allowed. -/
def SignCondition.holds (c : SignCondition) : SignType → Bool
  | .neg => c.neg
  | .zero => c.zero
  | .pos => c.pos

section Computation
/-- `∑_{l<n} coeff_l ((X^l f) mod Q)`, the trace of multiplication by `f`. -/
def traceL (n : ℕ) (Q f : List ℚ) : ℚ :=
  ((List.range n).map fun l => ((divModL (mulL (xpowL l) f) Q).2).getD l 0).sum


/-- `p ^ e` as a list. -/
def powL (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | e + 1 => mulL p (powL p e)

/-- All sign lists of length `k`. -/
def allSigns : ℕ → List (List SignType)
  | 0 => [[]]
  | k + 1 => (allSigns k).flatMap fun s => [.neg :: s, .zero :: s, .pos :: s]

end Computation

section Proofs

local notation "φ" => algebraMap ℚ ℝ

/-- A sign list lies in `allSigns k` exactly when it has length `k`. -/
theorem mem_allSigns (k : ℕ) (s : List SignType) : s ∈ allSigns k ↔ s.length = k := by
  induction k generalizing s with
  | zero => simp [allSigns, List.length_eq_zero_iff]
  | succ k ih =>
    simp only [allSigns, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ⟨t, ht, h | h | h⟩ <;> simp [h, ht]
    · intro h
      cases s with
      | nil => simp at h
      | cons a t =>
        refine ⟨t, by simpa using h, ?_⟩
        cases a <;> simp

end Proofs

section Signature

/-- The signature of a real symmetric matrix, computed by the congruence
diagonalization of `Diagonalize`.  By Sylvester's law it is an invariant. -/
noncomputable def signature (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℤ :=
  diagSig n fun a b => if h : a < n ∧ b < n then A ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

end Signature

end SymPlGH.Decision.RealTest
