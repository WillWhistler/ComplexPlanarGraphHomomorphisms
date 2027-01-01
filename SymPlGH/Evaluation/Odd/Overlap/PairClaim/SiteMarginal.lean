module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MarginalBridge
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded
public import SymPlGH.Algebra.Super.Basic
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Reduction

/-!
# The full one-site marginals read through the graded embedding

See Section 15.

With full one-site marginals, the expectation of an even operator of the site at a position of a
block spinor `ψ` is its normalised trace times the squared norm: `ψ^* embedAt(x) ψ =
(ψ^* ψ / n_p) Tr(x)` (`dot_embedAt_even`). The graded embedding of an even operator is the operator at
its position and the identity elsewhere (`embedH_zero_apply`), so the left side is the pairing of `x`
with the one-site marginal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot idxList)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The entries of the graded embedding of an even operator. -/
theorem embedH_zero_apply : ∀ (w : List (Fin S.types)) (i : Fin w.length) (x : SiteMat S w[i])
    (a b : SpinIdx S w),
    embedH w i 0 (natMat x) a b =
      x (Refine.spinAt w i a) (Refine.spinAt w i b) * L.complexEmbedding (Refine.eqExcept L w i a b)
  | [], i, _, _, _ => Fin.elim0 i
  | t :: w, ⟨0, h⟩, x, a, b => by
    simp only [embedH, Refine.spinAt, Refine.eqExcept]
    rw [ShiftClock.natMat_apply]
    split_ifs <;> simp
  | t :: w, ⟨i + 1, h⟩, x, a, b => by
    simp only [embedH, Refine.spinAt, Refine.eqExcept]
    rw [embedH_zero_apply w ⟨i, Nat.lt_of_succ_lt_succ h⟩ x a.2 b.2]
    split_ifs <;> simp [Algebra.Super.sgn_zero]

/-- Equality away from slot `i` is symmetric. -/
theorem eqExcept_symm : ∀ (w : List (Fin S.types)) (i : Fin w.length) (a b : SpinIdx S w),
    Refine.eqExcept L w i a b = Refine.eqExcept L w i b a
  | [], i, _, _ => Fin.elim0 i
  | t :: w, ⟨0, h⟩, a, b => by
    simp only [Refine.eqExcept]
    by_cases hab : a.2 = b.2
    · simp [hab]
    · simp [hab, Ne.symm hab]
  | t :: w, ⟨i + 1, h⟩, a, b => by
    simp only [Refine.eqExcept]
    rw [eqExcept_symm w ⟨i, Nat.lt_of_succ_lt_succ h⟩ a.2 b.2]
    by_cases hab : a.1 = b.1
    · simp [hab]
    · simp [hab, Ne.symm hab]

/-- The complex coordinates of a coefficient function on index tuples. -/
def cvec (w : List (Fin S.types)) (f : List ℕ → L.K) : SpinIdx S w → ℂ :=
  fun a => L.complexEmbedding (f (idxList a))

/-- The pairing of an even site operator with the one-site marginal. -/
theorem dot_embedAt_margMat (C : ActualCollection L S conj) (w : List (Fin S.types))
    (f : List ℕ → L.K) (p : Fin w.length) (x : SiteMat S w[p])
    (hx : Algebra.Super.IsHom (sitePar S w[p]) 0 x) :
    star (cvec w f) ⬝ᵥ (embedAt w p x *ᵥ cvec w f) =
      ∑ s, ∑ s', x s s' * L.complexEmbedding (Refine.margMat conj w p f s' s) := by
  have hE : ∀ a b, embedAt w p x a b =
      x (Refine.spinAt w p a) (Refine.spinAt w p b) * L.complexEmbedding (Refine.eqExcept L w p a b) := by
    intro a b
    rw [ShiftClock.embedAt_homog _ p x 0 hx]
    exact embedH_zero_apply w p x a b
  have rhs : ∀ s s', x s s' * L.complexEmbedding (Refine.margMat conj w p f s' s) =
      ∑ a, ∑ b, (if Refine.spinAt w p b = s ∧ Refine.spinAt w p a = s' then
        x (Refine.spinAt w p b) (Refine.spinAt w p a) * (cvec w f a *
          star (cvec w f b) * L.complexEmbedding (Refine.eqExcept L w p a b)) else 0) := by
    intro s s'
    simp only [Refine.margMat, Matrix.of_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : Refine.spinAt w p a = s' <;> by_cases h2 : Refine.spinAt w p b = s <;>
      simp [h1, h2, C.conj_embedding, cvec]
  simp only [rhs]
  have swap : ∀ (G : Fin (S.spin w[p]) → Fin (S.spin w[p]) → SpinIdx S w → SpinIdx S w → ℂ),
      ∑ s, ∑ s', ∑ a, ∑ b, G s s' a b = ∑ a, ∑ b, ∑ s, ∑ s', G s s' a b := by
    intro G
    calc ∑ s, ∑ s', ∑ a, ∑ b, G s s' a b = ∑ s, ∑ a, ∑ s', ∑ b, G s s' a b :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ a, ∑ s, ∑ s', ∑ b, G s s' a b := Finset.sum_comm
      _ = ∑ a, ∑ s, ∑ b, ∑ s', G s s' a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ s, ∑ s', G s s' a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [swap]
  have collapse : ∀ a b : SpinIdx S w, (∑ s, ∑ s', if Refine.spinAt w p b = s ∧ Refine.spinAt w p a = s' then
      x (Refine.spinAt w p b) (Refine.spinAt w p a) * (cvec w f a * star (cvec w f b) *
        L.complexEmbedding (Refine.eqExcept L w p a b)) else 0) =
      x (Refine.spinAt w p b) (Refine.spinAt w p a) * (cvec w f a * star (cvec w f b) *
        L.complexEmbedding (Refine.eqExcept L w p a b)) := by
    intro a b
    rw [Finset.sum_eq_single (Refine.spinAt w p b)]
    · rw [Finset.sum_eq_single (Refine.spinAt w p a)]
      · simp
      · intro s' _ hs'; simp [Ne.symm hs']
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun s' _ => ?_
      simp [Ne.symm hs]
    · simp
  simp only [collapse]
  rw [Finset.sum_comm]
  simp only [dotProduct, mulVec, hE, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [eqExcept_symm w p a b]
  ring

/-- When the marginal matrix at slot `p` is the scalar `c`, the pairing with a homogeneous site
    matrix is `c` times its trace. -/
theorem margMat_scalar_pairing (C : ActualCollection L S conj) (w : List (Fin S.types))
    (f : List ℕ → L.K) (p : Fin w.length) {c : L.K} (hc : Refine.margMat conj w p f = c • 1)
    (x : SiteMat S w[p]) (hx : Algebra.Super.IsHom (sitePar S w[p]) 0 x) :
    star (cvec w f) ⬝ᵥ (embedAt w p x *ᵥ cvec w f) = L.complexEmbedding c * x.trace := by
  rw [dot_embedAt_margMat C w f p x hx, hc, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp; ring
  · intro s' _ hs'; simp [hs']
  · simp

/-- **The expectation of an even site operator in a block spinor with full marginals.** -/
theorem dot_embedAt_even (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hfull : FullMarginals spinors conj) (k : Fin spinors.size)
    (p : Fin (spinors.sites k).length) (x : SiteMat S (spinors.sites k)[p])
    (hx : Algebra.Super.IsHom (sitePar S (spinors.sites k)[p]) 0 x) :
    star (cSpinor spinors k) ⬝ᵥ (embedAt (spinors.sites k) p x *ᵥ cSpinor spinors k) =
      (star (cSpinor spinors k) ⬝ᵥ cSpinor spinors k) / S.spin (spinors.sites k)[p] * x.trace := by
  obtain ⟨c, hc⟩ := hfull k p
  rw [Refine.blockMarginal_eq_margMat] at hc
  have e1 := margMat_scalar_pairing C (spinors.sites k) (spinors.coeff k) p hc x hx
  have e2 := margMat_scalar_pairing C (spinors.sites k) (spinors.coeff k) p hc 1
    Algebra.Super.isHom_one
  rw [LabelledProd.embedAt_one, one_mulVec, trace_one, Fintype.card_fin] at e2
  change star (cvec (spinors.sites k) (spinors.coeff k)) ⬝ᵥ
      (embedAt (spinors.sites k) p x *ᵥ cvec (spinors.sites k) (spinors.coeff k)) =
    (star (cvec (spinors.sites k) (spinors.coeff k)) ⬝ᵥ cvec (spinors.sites k) (spinors.coeff k)) /
      S.spin (spinors.sites k)[p] * x.trace
  rw [e1, e2]
  by_cases hn : S.spin (spinors.sites k)[p] = 0
  · have : x.trace = 0 := by
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
    rw [this]; simp
  · have : (S.spin (spinors.sites k)[p] : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
