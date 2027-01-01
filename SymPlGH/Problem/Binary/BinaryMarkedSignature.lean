module

public import SymPlGH.Problem.Two.TwoColumnFactorMoments
public import SymPlGH.Problem.Twin.TwinMomentFiniteCheck
public import SymPlGH.Problem.HolographicLocal
/-!
# Binary generating polynomials and marked-port signatures

The generating polynomial of a Boolean signature records the total
weight at each Hamming weight. It agrees with the polynomial
of a binary tensor-power sum and has an explicit formula under the
actual holographic port action. Pure tensors and one-marked sums then
give exact transformed formulas for ExactOne and AllButOne, including
arity zero. These are the local normal forms used in the matchgate
branch of the planar Boolean Holant classification.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open Polynomial SymPlGH.Statement
open SymPlGH.Problem.Holographic
variable {K : Type} [Field K]

/-- The generating polynomial sums all Boolean words, retaining the
weight of each one as a factor of `X`. -/
def binarySignatureGeneratingPolynomial
    (f : Statement.Signature K 2) : K[X] :=
  ∑ x : Fin f.arity → Fin 2,
    C (f.table x) *
      ∏ j : Fin f.arity, if x j = 1 then (X : K[X]) else 1

/-- Sum of pure tensors with one distinguished port. -/
def binaryMarkedSignature (u v : Fin 2 → K) (n : ℕ) :
    Statement.Signature K 2 where
  arity := n
  table := fun x =>
    ∑ mark : Fin n,
      ∏ j : Fin n, if j = mark then v (x j) else u (x j)

/-- Coordinate delta at a Boolean state. -/
def binaryKronecker (b : Fin 2) : Fin 2 → K :=
  fun x => if x = b then 1 else 0

/-- A one-marked tensor made from opposite coordinate deltas is the
indicator of assignments with exactly one marked state. -/
theorem binaryMarkedSignature_kronecker_table
    (base marked : Fin 2) (hneq : base ≠ marked)
    (n : ℕ) (x : Fin n → Fin 2) :
    (binaryMarkedSignature (binaryKronecker (K := K) base)
      (binaryKronecker (K := K) marked) n).table x =
      if (Finset.univ.filter (fun j : Fin n => x j = marked)).card = 1
      then (1 : K) else 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j => x j = marked)
  have hcomp (b : Fin 2) : b = base ↔ b ≠ marked := by
    fin_cases b <;> fin_cases base <;> fin_cases marked <;>
      simp_all
  have hterm (mark : Fin n) :
      (∏ j : Fin n,
        if j = mark then binaryKronecker (K := K) marked (x j)
        else binaryKronecker (K := K) base (x j)) =
      if s = {mark} then (1 : K) else 0 := by
    have hpoint :
        (∏ j : Fin n,
          if j = mark then binaryKronecker (K := K) marked (x j)
          else binaryKronecker (K := K) base (x j)) =
        ∏ j : Fin n,
          if j = mark ↔ x j = marked then (1 : K) else 0 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = mark
      · simp [hj, binaryKronecker]
      · simp [hj, binaryKronecker, hcomp]
    rw [hpoint, Finset.prod_boole]
    have hequiv :
        (∀ j : Fin n, j = mark ↔ x j = marked) ↔ s = {mark} := by
      constructor
      · intro h
        ext j
        simpa [s] using (h j).symm
      · intro h j
        have hj := congrArg (fun t : Finset (Fin n) => j ∈ t) h
        simpa [s] using hj.symm
    simp [hequiv]
  change (∑ mark : Fin n,
    ∏ j : Fin n,
      if j = mark then binaryKronecker (K := K) marked (x j)
      else binaryKronecker (K := K) base (x j)) = _
  simp_rw [hterm]
  by_cases hc : s.card = 1
  · obtain ⟨mark, hS⟩ := Finset.card_eq_one.mp hc
    simp [s, hS]
  · have hnone : ∀ mark : Fin n, s ≠ {mark} := by
      intro mark hS
      exact hc (by simp [hS])
    simp [s, hc, hnone]

/-- ExactOne, including its zero table at arity zero. -/
def binaryExactOneSignature (n : ℕ) : Statement.Signature K 2 :=
  binaryMarkedSignature (binaryKronecker 0) (binaryKronecker 1) n

/-- AllButOne, meaning exactly one zero, including arity zero. -/
def binaryAllButOneSignature (n : ℕ) : Statement.Signature K 2 :=
  binaryMarkedSignature (binaryKronecker 1) (binaryKronecker 0) n

/-- The exact-one signature is one exactly on words of weight one. -/
theorem binaryExactOneSignature_table (n : ℕ) (x : Fin n → Fin 2) :
    (binaryExactOneSignature (K := K) n).table x =
      if binaryOneCount x = 1 then 1 else 0 := by
  exact binaryMarkedSignature_kronecker_table (K := K) 0 1
    (by decide) n x

/-- The all-but-one signature is one exactly on words of weight `n - 1`. -/
theorem binaryAllButOneSignature_table (n : ℕ) (x : Fin n → Fin 2) :
    (binaryAllButOneSignature (K := K) n).table x =
      if (Finset.univ.filter (fun j : Fin n => x j = 0)).card = 1
      then 1 else 0 := by
  exact binaryMarkedSignature_kronecker_table (K := K) 1 0
    (by decide) n x

end SymPlGH.GHStatement
