module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesComm

/-!
# The range projection of an actual tensor

See Lemma 15.21.

For a nonzero actual `W : U → Z`, `W W^*` is an actual positive endomorphism, so by Lemma 13.1 it is
`c E` with `c ≠ 0` and `E` an orthogonal projection; `E` is actual and `E W = W`, so `E` is the
projection onto the range of `W` (`exists_rangeProj`). Splitting off one factor of the flattening
range gives a word `t :: w`, and `insMul` inverts the splitting tensor up to `n_t`
(`insMul_isoM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  (C : ActualCollection L S conj)

/-- **The range projection of an actual tensor** (Lemma 15.21). -/
theorem exists_rangeProj {U Z : List (Fin S.types)} {W : Matrix (WordSiteIdx S Z) (WordSiteIdx S U) ℂ}
    (hW : W ∈ CActual C U Z) (hne : W ≠ 0) :
    ∃ (c : ℂ) (E : Matrix (WordSiteIdx S Z) (WordSiteIdx S Z) ℂ), c ≠ 0 ∧ W * Wᴴ = c • E ∧
      E ∈ CActual C Z Z ∧ E * E = E ∧ Eᴴ = E ∧ E * W = W := by
  have hWW : W * Wᴴ ∈ CActual C Z Z := CActual.mul_mem C hW (CActual.adj_mem C hW)
  have hpsd : (W * Wᴴ).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self Wᴴ
    rwa [conjTranspose_conjTranspose] at h
  obtain ⟨c, E, -, hEE, hEh, hEq⟩ := CActual.r1 C hWW hpsd
  have hc : (c : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, self_mul_conjTranspose_eq_zero] at hEq
    exact hne hEq
  have hEmem : E ∈ CActual C Z Z := by
    have : E = (c : ℂ)⁻¹ • (W * Wᴴ) := by rw [hEq, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]; exact CActual.smul_mem C hWW (inv_ne_zero hc)
  refine ⟨c, E, hc, hEq, hEmem, hEE, hEh, ?_⟩
  -- `(1 - E) W W^* (1 - E) = 0`, so `(1 - E) W = 0`
  have h0 : ((1 - E) * W) * ((1 - E) * W)ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hEq, conjTranspose_sub,
      conjTranspose_one, hEh, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one]
    simp only [hEE, sub_self, Matrix.mul_zero, smul_zero]
  rw [self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  exact h0.symm

/-- Every matrix lies in the algebra of all factors. -/
theorem mem_alg_univ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {par : n → ZMod 2}
    (F' : Algebra.Super.Factorization par) (x : Matrix n n ℂ) : x ∈ F'.alg Finset.univ := by
  have h := F'.expect_mem Finset.univ x
  have e : F'.expect Finset.univ x = x := by
    simp [Algebra.Super.Factorization.expect, Algebra.Super.Factorization.outside,
      Algebra.Super.Factorization.expectL]
  rwa [e] at h

/-- Dividing a vectorised matrix by `c` and converting back gives `c⁻¹ x`. -/
theorem matOf_div {t : Fin S.types} (x : SiteMat S t) (c : ℂ) :
    matOf (fun y : WordSiteIdx S [t] => vecOf x y / c) = c⁻¹ • x := by
  ext a b; simp [matOf, vecOf, div_eq_inv_mul]

variable {C} (F : ∀ t, SiteFactorization C t)

/-- **`insMul` inverts the splitting tensor** up to the dimension of the site. -/
theorem insMul_isoM (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (s : Fin (wordFact F w).m)
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w s = ⟨p, i⟩)
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]}
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect (Finset.univ.erase s) (opOf v)))
    (Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    insMul (L := L) w p *ᵥ (isoM (L := L) w p Q PC *ᵥ vecOfC Z) =
      (Fintype.card (Fin (S.spin w[p])) : ℂ)⁻¹ • vecOfC Z := by
  have hd : Disjoint ({s} : Finset (Fin (wordFact F w).m)) (Finset.univ.erase s) := by simp
  have hZ : Z ∈ (wordFact F w).alg ({s} ∪ Finset.univ.erase s) := by
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ s)]
    exact mem_alg_univ _ Z
  have hspan := (wordFact F w).mem_span_mul hd hZ
  clear hZ
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [Algebra.Super.Factorization.alg_singleton] at ha
    obtain ⟨x, hx, rfl⟩ := (mem_factor_iff F w s hs _).1 ha
    rw [isoM_prod F w s hs hQ (Finset.notMem_erase s _) hPC hx hb, insMul_kronV, matOf_div,
      opOf_vecOfC, embedAt_smul, Matrix.smul_mul, vecOfC_smul]
  | zero =>
    rw [vecOfC_zero, mulVec_zero, mulVec_zero, smul_zero]
  | add x y _ _ hx hy =>
    rw [vecOfC_add, mulVec_add, mulVec_add, hx, hy, smul_add]
  | smul c x _ hx =>
    rw [vecOfC_smul, mulVec_smul, mulVec_smul, hx, smul_comm]

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
