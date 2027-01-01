module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QWitnessPositive

/-!
# The last average of a type Q record as a positive step

See Lemma 17.26 and Lemma 12.8 (the row
version of the positive test).

The vector of the values of the closed diagram at the exterior labels gives the reduced operator `d dᴴ`; the norm
before the step is `Σ_x |d_x|²` and after it, with the row of ones, `|Σ_x d_x|²`. With an empty key this is a positive
step of the Q record (`qPositiveStep_last`) once the kernel `|⟨d_a, d_b⟩|²` is a member of the family and the Q
templates decide the kernel and the averaged value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix PlanarCounting.Statement SymPlGH.Core SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped ComplexOrder

namespace Strand

variable {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (T : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D)) (κ : L.K →+* ℂ)

/-- **The last average is a positive step of the Q record** (Lemma 17.26): with an empty key, the
vector `d` of the values of the closed diagram at the exterior labels, the norm before the step `Σ_x d_x σ(d_x)`, the
norm after it `(Σ_x d_x) σ(Σ_x d_x)`, the kernel `Tr(d_a d_aᴴ d_b d_bᴴ)` a member of the scaled family, and the Q
templates of the step deciding the kernel and the averaged value. -/
theorem qPositiveStep_last (σ : L.K →+* L.K) (hκσ : ∀ x, κ (σ x) = star (κ x)) (e : QCapStepL m R nA nC Bq)
    (he : e.1 = []) {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dv : (Fin n → Fin D) → Λ → L.K)
    (ker : (Fin (n + n) → Fin D) → L.K) (hker : ker ∈ family.scaled.functions (n + n))
    (hkerA : ∀ a b, ker (Fin.append a b) =
      (redOpK σ (fun i : Unit × Λ × Unit => dv a i.2.1) * redOpK σ (fun i : Unit × Λ × Unit => dv b i.2.1)).trace)
    (r : ℕ) (hr : Fintype.card Λ ≤ r)
    (cmp : ∀ a b, ∑ x, dv a x * σ (dv a x) ≠ 0 → ∑ x, dv b x * σ (dv b x) ≠ 0 →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn b) e.2.1 ≠ 0 ↔ ker (Fin.append a b) ≠ 0))
    (test : ∀ a, ∑ x, dv a x * σ (dv a x) ≠ 0 →
      (qValueSumL codeLetter L par T bq tabP qBitL (List.ofFn a, List.ofFn a) e.2.2 ≠ 0 ↔
        (∑ x, dv a x) * σ (∑ x, dv a x) ≠ 0)) :
    QPositiveStep codeLetter L par T bq tabP qBitL family κ e (fun z => ∑ x, dv z x * σ (dv z x))
      (fun z => (∑ x, dv z x) * σ (∑ x, dv z x)) r := by
  refine qPositiveStep_of_redOp codeLetter L par T bq tabP qBitL family κ σ hκσ e
    (fun z (i : Unit × Λ × Unit) => dv z i.2.1) (fun _ => Matrix.of fun (_ : Unit) (_ : Λ) => (1 : L.K))
    (fun _ _ _ => rfl) _ _ (fun z => ?_) (fun z => ?_) ker hker hkerA r (by rw [he]; simpa using hr)
    (fun a b ha hb _ => (cmp a b ha hb).trans (by rw [hkerA])) test
  · simp [redOpK, Matrix.trace]
  · simp [redOpK, Matrix.trace, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
