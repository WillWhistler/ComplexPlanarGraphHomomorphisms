module

public import SymPlGH.Problem.Actual.ActualCrossConeOperations
public import SymPlGH.Problem.Actual.ActualCrossSpectralProjection

/-!
# The alternating Gram path in the actual gadget cone

A forward table and a reverse table in their respective typed
closures give every normalized alternating word by series gluing.
A positive spectral expansion of the resulting Gram path then
determines the saturated relations of the normalized cross table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH MvPolynomial
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Alternating powers of a forward table and a backward table, ending with the forward table, lie
    in the polynomial closure of the actual binary cone. -/
theorem gramPath_mem_actualBinaryConeClosure {s t : Fin 2}
    (A : Matrix (Dom s) (Dom t) Qbar) (B : Matrix (Dom t) (Dom s) Qbar)
    (hA : (fun p : Dom s × Dom t => A p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone s t))
    (hB : (fun p : Dom t × Dom s => B p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone t s))
    (normalizer : Qbar) (n : ℕ) :
    (fun p : Dom s × Dom t => (((normalizer • (A * B)) ^ n) * A) p.1 p.2) ∈
      polynomialClosure (D.actualBinaryCone s t) := by
  let G : Matrix (Dom s) (Dom s) Qbar := normalizer • (A * B)
  have gram : (fun p : Dom s × Dom s => G p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone s s) := by
    exact D.polynomialClosure_actualBinaryCone_scale
      (D.polynomialClosure_actualBinaryCone_series hA hB) normalizer
  change (fun p : Dom s × Dom t => (G ^ n * A) p.1 p.2) ∈ _
  induction n with
  | zero => simpa only [pow_zero, Matrix.one_mul] using hA
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc]
    have step := D.polynomialClosure_actualBinaryCone_series (s := s) (m := s) (t := t)
      (A := fun p => G p.1 p.2) (B := fun p => (G ^ n * A) p.1 p.2) gram ih
    change (fun p : Dom s × Dom t => ∑ z : Dom s, G p.1 z * (G ^ n * A) z p.2) ∈
      polynomialClosure (D.actualBinaryCone s t)
    exact step

/-- The exact alternating path expansion supplies the spectral
samples; the endpoint at exponent zero is the original table. -/
theorem respectsActualCrossRelations_of_gramPath
    {s t shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (A : Matrix (Dom s) (Dom t) Qbar) (B : Matrix (Dom t) (Dom s) Qbar)
    (hA : (fun p : Dom s × Dom t => A p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone s t))
    (hB : (fun p : Dom t × Dom s => B p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone t s))
    (normalizer : Qbar) {J : Type} [Fintype J] (eig : J → Qbar) (ρ : J → ℝ)
    (embed : Qbar →+* ℂ) (read : ∀ j, embed (eig j) = (ρ j : ℂ))
    (positive : ∀ j, 0 < ρ j) (bounded : ∀ j, ρ j ≤ 1)
    (coefficient : J → Dom s × Dom t → Qbar)
    (expansion : ∀ (n : ℕ) (p : Dom s × Dom t),
      (((normalizer • (A * B)) ^ n) * A) p.1 p.2 = ∑ j, eig j ^ n * coefficient j p)
    (support : ∀ p : Dom s × Dom t, A p.1 p.2 ≠ 0)
    (projected : Dom s × Dom t → Qbarˣ)
    (topRead : ∀ p, (projected p : Qbar) =
      ∑ j, (if eig j = 1 then 1 else 0) * coefficient j p) :
    D.RespectsActualCrossRelations (fun p => Units.mk0 (A p.1 p.2) (support p) / projected p) := by
  let original (p : Dom s × Dom t) := Units.mk0 (A p.1 p.2) (support p)
  let coordinate (p : Dom s × Dom t) : MvPolynomial J Qbar := ∑ j, X j * C (coefficient j p)
  have eval (x : J → Qbar) (p : Dom s × Dom t) :
      polynomialTupleMap coordinate x p = ∑ j, x j * coefficient j p := by
    simp only [polynomialTupleMap, coordinate, map_sum, map_mul, eval_X, eval_C]
  refine D.respectsActualCrossRelations_of_positiveSpectralPath large eig ρ embed read
    positive bounded coordinate (fun n => ?_) original projected ?_ ?_
  · have eq : polynomialTupleMap coordinate (fun j => eig j ^ (n+1)) =
        fun p => (((normalizer • (A * B)) ^ (n+1)) * A) p.1 p.2 := by
      funext p
      exact (eval _ p).trans (expansion (n+1) p).symm
    rw [eq]
    exact D.gramPath_mem_actualBinaryConeClosure A B hA hB normalizer (n+1)
  · funext p
    change polynomialTupleMap coordinate (fun _ => 1) p = A p.1 p.2
    exact (eval _ p).trans (by simpa only [pow_zero, Matrix.one_mul] using (expansion 0 p).symm)
  · exact funext fun p => (eval _ p).trans (topRead p).symm

end SymPlGH.TwoSorted.TwinPhaseCompletionData
