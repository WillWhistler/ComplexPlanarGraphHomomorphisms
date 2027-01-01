module

public import SymPlGH.Paper.Section14StepsChannelNormal

/-!
# Sizes and multiplicities: the minimal projections of the commutant have one rank (Section 14.6, Lemma 14.17)

For an expectation in the form `Ψ(X) = ∑_g E'_g X E'_g`, with pairwise orthogonal nonzero orthogonal
projections `E'_g`, the Choi operator is `Ch = ∑_g vec(E'_g) vec(E'_g)^*` (`choi`). The vectors `vec(E'_g)`
are pairwise orthogonal eigenvectors of `Ch`, with the eigenvalues `tr E'_g` (`choi_mulVec_vecE`). If `Ch`
is a positive multiple `c Q` of an orthogonal projection (the conclusion of Lemma 13.1), then
every `E'_g` has the trace `c` (`trace_eq_of_choi`): the minimal projections have one rank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannelBridge

open Matrix SymPlGH.Paper.StepsChannel
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The Choi operator** of the map `X ↦ ∑_j K_j X K_j^*`: `∑_j vec(K_j) vec(K_j)^*`. -/
def choi (K : κ → Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ∑ j, K j p.1 p.2 * star (K j q.1 q.2)

/-- The vectors of entries of pairwise orthogonal Hermitian idempotents are eigenvectors of the Choi
operator, with the traces as eigenvalues. -/
theorem choi_mulVec_vecE (E : κ → Matrix ι ι ℂ) (herm : ∀ g, (E g)ᴴ = E g)
    (orth : ∀ g h, E g * E h = if g = h then E g else 0) (h : κ) :
    choi E *ᵥ vecE (E h) = trace (E h) • vecE (E h) := by
  have inner : ∀ g, ∑ q : ι × ι, star (E g q.1 q.2) * E h q.1 q.2 = if g = h then trace (E h) else 0 := by
    intro g
    have : ∑ q : ι × ι, star (E g q.1 q.2) * E h q.1 q.2 = trace ((E g)ᴴ * E h) := by
      rw [Fintype.sum_prod_type, trace]
      simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
      exact Finset.sum_comm
    rw [this, herm, orth]
    split_ifs with hg
    · subst hg; rfl
    · exact trace_zero _ _
  funext p
  simp only [mulVec, dotProduct, choi, of_apply, vecE, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, inner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem trace_pos_of_herm_idem {E : Matrix ι ι ℂ} (herm : Eᴴ = E) (idem : E * E = E) (ne : E ≠ 0) :
    trace E ≠ 0 := by
  intro h
  apply ne
  have : trace (Eᴴ * E) = 0 := by rw [herm, idem, h]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp this

/-- **One rank** (the step `Sizes and multiplicities'): if the Choi operator of `∑_g E'_g · E'_g` is
`c Q` for an orthogonal projection `Q`, then every `E'_g` has the trace `c`. -/
theorem trace_eq_of_choi (E : κ → Matrix ι ι ℂ) (herm : ∀ g, (E g)ᴴ = E g)
    (orth : ∀ g h, E g * E h = if g = h then E g else 0) (ne : ∀ g, E g ≠ 0)
    {c : ℂ} {Q : Matrix (ι × ι) (ι × ι) ℂ} (idem : Q * Q = Q) (hQ : choi E = c • Q) (g : κ) :
    trace (E g) = c := by
  set v := vecE (E g)
  set t := trace (E g)
  have hv : choi E *ᵥ v = t • v := choi_mulVec_vecE E herm orth g
  have idem_g : E g * E g = E g := by rw [orth]; simp
  have ht : t ≠ 0 := trace_pos_of_herm_idem (herm g) idem_g (ne g)
  have v0 : v ≠ 0 := by
    intro h0; apply ne g
    ext a b; exact congrFun h0 (a, b)
  rw [hQ, smul_mulVec] at hv
  -- `c Q v = t v`, so `t Q v = c Q (Q v) = c Q v = t v`
  have h2 : t • (Q *ᵥ v) = t • v := by
    rw [← mulVec_smul, ← hv, mulVec_smul, mulVec_mulVec, idem]
  have hQv : Q *ᵥ v = v := smul_right_injective _ ht h2
  rw [hQv] at hv
  by_contra hc
  apply v0
  have : (c - t) • v = 0 := by rw [sub_smul, hv, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hc))

end SymPlGH.Paper.StepsChannelBridge
