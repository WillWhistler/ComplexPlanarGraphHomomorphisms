module

public import SymPlGH.Problem.Native.NativeAdjointCodeExchange
public import SymPlGH.Even.Support.BankLawCode
public import SymPlGH.Core.FiveRailExchangeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The COPY diagonal of the cable of an exchange

Lemma 14.24 (the labels: actual unitaries natural for the two COPY structures), Section 14 (the own gate: the
cable carries the COPY diagonal of the strand through itself). A unitary exchange natural for both COPYs is its own
time reversal, `C(f, c; y, x) = C(x, y; c, f)` (`probeExchange_reflection`), so the blocks of its inverse are symmetric
(`adjoint_block_symm_of_reflection`); its inverse is again an exchange, with projection blocks. Hence the cable of the
exchange through the two rails of its strand carries the COPY diagonal of the strand to itself after the exchange
(`exchange_diag`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker

/-- **The blocks of the inverse of a reflection-symmetric passage are symmetric.** -/
theorem adjoint_block_symm_of_reflection {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (C : Matrix (Q × P) (P × Q) ℂ) (h : ∀ p q, C p q = C q.swap p.swap) (w u : Q) :
    (passageBlock Cᴴ w u)ᵀ = passageBlock Cᴴ u w := by
  ext y y'
  simp only [Matrix.transpose_apply, passageBlock, Matrix.conjTranspose_apply]
  rw [h (u, y) (y', w)]
  rfl

/-- **The cable of an exchange carries the COPY diagonal of its strand** (Section 14, the own gate): for a placed
exchange of a code with the host of a strand, natural for both COPYs. -/
theorem exchange_diag {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I A B : Type} [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
    {emb : P.field.K →+* ℂ} {u : Fin a → Bool} {v : Fin b → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (X : NativeProbeExchange R emb u v J K)
    (control : CheckerboardEncoderControl R side colour emb) :
    mixedProbePassage X.exchange X.exchange * ((1 : Matrix A A ℂ) ⊗ₖ coordinateCopy (C := B)) =
      (coordinateCopy (C := B) ⊗ₖ (1 : Matrix A A ℂ)) * X.exchange := by
  have h := mixed_adjoint_diag X.exchangeᴴ (X.adjoint control).block_projections
    (adjoint_block_symm_of_reflection X.exchange
      (probeExchange_reflection X.exchange X.iso X.coiso X.copyLeft X.copyRight))
  simpa only [Matrix.conjTranspose_conjTranspose] using h

end SymPlGH.Even.Support
