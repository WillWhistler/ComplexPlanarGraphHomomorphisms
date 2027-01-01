module

public import SymPlGH.Core.ExactGramPathSpectrum
public import SymPlGH.Problem.Actual.ActualCrossGramPath

/-!
# Exact top Gram projection and actual cross relations

The normalized Gram is formed from tables in opposite typed cone
closures. Its Hermitian power expansion yields the exact top
cross table in the algebraic closure. When that projection and
the original table are zero-free, the quotient is a saturated
cross table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- If the normalized product of `A` and `B` is a Hermitian Gram matrix of `A` with spectrum in
    `[0, 1]`, and both `A` and its projection onto the eigenvalue-one part have no zero entry, then
    that projection takes unit values and the entrywise quotient of `A` by it respects the actual
    cross relations. -/
theorem exists_saturatedQuotient_of_normalizedGram
    {s t shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (A : Matrix (Dom s) (Dom t) Qbar) (B : Matrix (Dom t) (Dom s) Qbar)
    (hA : (fun p : Dom s × Dom t => A p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone s t))
    (hB : (fun p : Dom t × Dom s => B p.1 p.2) ∈ polynomialClosure (D.actualBinaryCone t s))
    (embed : Qbar →+* ℂ) (normalizer : Qbar) (nonzero : normalizer ≠ 0)
    (gram : (normalizer • (A * B)).map embed = embed normalizer • (A.map embed * (A.map embed)ᴴ))
    (hermitian : ((normalizer • (A * B)).map embed).IsHermitian)
    (nonnegative : ∀ i, 0 ≤ hermitian.eigenvalues i)
    (bounded : ∀ i, hermitian.eigenvalues i ≤ 1)
    (support : ∀ p : Dom s × Dom t, A p.1 p.2 ≠ 0)
    (topSupport : ∀ p : Dom s × Dom t,
      (∑ i : Dom s, if hermitian.eigenvalues i = 1 then
        (hermitianSpectralLine hermitian i * A.map embed) p.1 p.2 else 0) ≠ 0) :
    ∃ top : Dom s × Dom t → Qbarˣ,
      (∀ p, embed (top p : Qbar) = ∑ i : Dom s, if hermitian.eigenvalues i = 1 then
        (hermitianSpectralLine hermitian i * A.map embed) p.1 p.2 else 0) ∧
      D.RespectsActualCrossRelations (fun p => Units.mk0 (A p.1 p.2) (support p) / top p) := by
  obtain ⟨n, eig, ρ, coefficient, read, positive, bound, expansion, exactTop⟩ :=
    exists_exactGramPathSpectrum A (normalizer • (A * B)) embed hermitian
      (embed normalizer) ((map_ne_zero embed).mpr nonzero) gram nonnegative bounded
  let topValue (p : Dom s × Dom t) := ∑ i : Fin n, (if eig i = 1 then 1 else 0) * coefficient i p
  have topLive (p : Dom s × Dom t) : topValue p ≠ 0 := by
    intro zero
    have h : embed (topValue p) = 0 := by rw [zero, map_zero]
    exact topSupport p ((exactTop p).symm.trans h)
  let top (p : Dom s × Dom t) := Units.mk0 (topValue p) (topLive p)
  refine ⟨top, exactTop, ?_⟩
  exact D.respectsActualCrossRelations_of_gramPath large A B hA hB normalizer eig ρ embed read
    positive bound coefficient expansion support top (fun _ => rfl)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
