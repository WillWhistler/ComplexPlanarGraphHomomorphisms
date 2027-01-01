module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesMain

/-!
# (Lemma 15.21): the support of the partial trace is not the unit line

See Lemma 15.21.

If every vector of the split flattening has the unit of the site `j` as its first leg, the
flattening lies in the algebra of the factors other than `j`, and by the minimality of `T` it is
scalar on the trace-zero part (`flat_unit_of_range`). A flattening of unit type makes the marginal on
`{i₀} ∪ M` scalar (`marg_scalar_of_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens ntr IsScalar)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)

/-- **A flattening of unit type has a scalar marginal.** -/
theorem marg_scalar_of_unit (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    {i0 : Fin (wordFact F w).m} {M : Finset (Fin (wordFact F w).m)} (hi0 : i0 ∉ M)
    {p0 : Fin w.length} {k0 : Fin (F w[p0]).m} (hs0 : slotEquiv F w i0 = ⟨p0, k0⟩) {κ : ℂ}
    (hunit : ∀ x : SiteMat S w[p0], x ∈ ((F w[p0]).factor k0).carrier →
      (wordFact F w).flat ψ M (embedAt w p0 x) = (κ * ntr x) • 1) :
    (wordFact F w).marg ψ (insert i0 M) = κ • 1 := by
  have a0 : SpinIdx S w := Classical.arbitrary _
  have hnw : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : Disjoint ({i0} : Finset (Fin (wordFact F w).m)) M := Finset.disjoint_singleton_left.2 hi0
  refine (wordFact F w).eq_of_trace_mul (insert i0 M) ((wordFact F w).expect_mem _ _)
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) κ) fun c hc => ?_
  have hc' : c ∈ (wordFact F w).alg ({i0} ∪ M) := by rwa [Finset.singleton_union]
  have hspan := (wordFact F w).mem_span_mul hd hc'
  clear hc hc'
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    have hab : a * b ∈ (wordFact F w).alg (insert i0 M) :=
      Subalgebra.mul_mem _ ((wordFact F w).alg_mono (by simp) ha)
        ((wordFact F w).alg_mono (Finset.subset_insert _ _) hb)
    rw [Algebra.Super.Factorization.alg_singleton] at ha
    obtain ⟨x, hx, rfl⟩ := (mem_factor_iff F w i0 hs0 _).1 ha
    rw [Algebra.Super.Factorization.marg, (wordFact F w).trace_expect_mul_mem _ _ hab, ← Matrix.mul_assoc,
      ← (wordFact F w).trace_expect_mul_mem M _ hb]
    change ((wordFact F w).flat ψ M (embedAt w p0 x) * b).trace = _
    rw [hunit x hx, Matrix.smul_mul, Matrix.one_mul, trace_smul, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, smul_eq_mul]
    have hn := (wordFact F w).ntr_mul_of_disjoint hd
      (by rw [Algebra.Super.Factorization.alg_singleton]; exact (mem_factor_iff F w i0 hs0 _).2 ⟨x, hx, rfl⟩) hb
    rw [ntr_embedAt] at hn
    unfold Algebra.Super.ntr at hn ⊢
    rw [div_eq_iff hnw] at hn
    rw [hn]
    field_simp
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, hx, hy]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, hx]

/-- A matrix acting as the conditional expectation onto the factors in `T` is idempotent. -/
theorem expectMat_idem (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] {T : Finset (Fin (wordFact F w).m)}
    {P : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hP : ∀ v, P *ᵥ v = vecOfC ((wordFact F w).expect T (opOf v))) (v : WordSiteIdx S w → ℂ) :
    P *ᵥ (P *ᵥ v) = P *ᵥ v := by
  rw [hP, hP, opOf_vecOfC, (wordFact F w).expect_fix T ((wordFact F w).expect_mem T _)]

/-- **A split flattening with the unit as first leg is scalar on the trace-zero part.** -/
theorem flat_unit_of_range (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    {j i0 : Fin (wordFact F w).m} {M : Finset (Fin (wordFact F w).m)} (hi0M : i0 ∉ M)
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w j = ⟨p, i⟩)
    {p0 : Fin w.length} {k0 : Fin (F w[p0]).m} (hs0 : slotEquiv F w i0 = ⟨p0, k0⟩)
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]}
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect (Finset.univ.erase j) (opOf v)))
    {κ3 : ℂ} (hκ3 : (wordFact F w).marg ψ (insert i0 (M.erase j)) = κ3 • 1)
    {x : SiteMat S w[p0]} (hx : x ∈ ((F w[p0]).factor k0).carrier)
    {g : WordSiteIdx S w → ℂ}
    (hg : isoM (L := L) w p Q PC *ᵥ vecOfC ((wordFact F w).flat ψ M (embedAt w p0 x)) =
      fun b : SiteIdx S w[p] × WordSiteIdx S w => unitX w[p] b.1 * g b.2) :
    (wordFact F w).flat ψ M (embedAt w p0 x) = (κ3 * ntr x) • 1 := by
  set Z := (wordFact F w).flat ψ M (embedAt w p0 x)
  have a0 : SpinIdx S w := Classical.arbitrary _
  have : Nonempty (Fin (S.spin w[p])) := ⟨spinComp w a0 p⟩
  have hnt : (Fintype.card (Fin (S.spin w[p])) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- `Z` is a multiple of the operator of `g`
  have hk : (fun b : SiteIdx S w[p] × WordSiteIdx S w => unitX w[p] b.1 * g b.2) =
      kronV (X := [w[p]]) (vecOf (1 : SiteMat S w[p])) g := by
    funext b; simp [kronV, vecOf, unitX, Matrix.one_apply]; rfl
  have hZ : Z = (Fintype.card (Fin (S.spin w[p])) : ℂ) • opOf g := by
    have h1 := insMul_isoM (L := L) F w j hs hQ hPC Z
    rw [hg, hk, insMul_kronV, matOf_vecOf, LabelledProd.embedAt_one, Matrix.one_mul] at h1
    have h2 := congrArg opOf h1
    rw [opOf_vecOfC, opOf_smul, opOf_vecOfC] at h2
    rw [h2, smul_smul, mul_inv_cancel₀ hnt, one_smul]
  -- the second leg lies in the range of the expectation onto the other factors
  have hPCg : PC *ᵥ g = g := by
    have hPP : PC * PC = PC := by
      apply Matching.eq_of_mulVec; intro v
      rw [← mulVec_mulVec, expectMat_idem F w hPC]
    have hr : mulW (B := WordSiteIdx S ([w[p]] ++ w)) (siteKron (1 : SiteMatrix ℂ S [w[p]] [w[p]]) PC)
        (isoM (L := L) w p Q PC) = isoM (L := L) w p Q PC := by
      have h := siteKron_mul (S := S) (1 : SiteMatrix ℂ S [w[p]] [w[p]]) Q PC PC
      unfold mulW at h
      rw [Matrix.one_mul, hPP] at h
      rw [isoM]
      unfold mulW
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
    have h1 := congrArg (fun M => M *ᵥ vecOfC Z) hr
    unfold mulW at h1
    rw [← mulVec_mulVec, hg, hk, kron_mulVec_kronV, one_mulVec] at h1
    funext y
    have a1 : Fin (S.spin w[p]) := spinComp w a0 p
    have := congrFun h1 ((a1, a1), y)
    change (1 : SiteMat S w[p]) a1 a1 * (PC *ᵥ g) y = (1 : SiteMat S w[p]) a1 a1 * g y at this
    simpa using this
  have hZC : Z ∈ (wordFact F w).alg (Finset.univ.erase j) := by
    rw [hZ]
    refine Subalgebra.smul_mem _ ?_ _
    have := (wordFact F w).expect_mem (Finset.univ.erase j) (opOf g)
    rwa [← opOf_vecOfC ((wordFact F w).expect _ (opOf g)), ← hPC, hPCg] at this
  have hZM : Z ∈ (wordFact F w).alg M := (wordFact F w).flat_mem ψ M _
  -- so `Z` is its own expectation onto `M ∖ {j}`
  have hinter : M ∩ Finset.univ.erase j = M.erase j := by ext k; simp [and_comm]
  have hfix : (wordFact F w).expect (M.erase j) Z = Z := by
    rw [← hinter, ← (wordFact F w).expect_expect, LinearMap.comp_apply,
      (wordFact F w).expect_fix _ hZC, (wordFact F w).expect_fix _ hZM]
  rw [← hfix]
  have hx2 : embedAt w p0 x ∈ (wordFact F w).alg (insert i0 (M.erase j)) :=
    (wordFact F w).factor_le_alg (by simp) ((mem_factor_iff F w i0 hs0 _).2 ⟨x, hx, rfl⟩)
  have e1 : (wordFact F w).expect (M.erase j) Z =
      (wordFact F w).expect (M.erase j) ((wordFact F w).expect (insert i0 (M.erase j)) (dens ψ * embedAt w p0 x)) := by
    rw [show Z = (wordFact F w).expect M (dens ψ * embedAt w p0 x) from rfl, ← LinearMap.comp_apply,
      (wordFact F w).expect_expect, ← LinearMap.comp_apply, (wordFact F w).expect_expect]
    congr 2
    ext k; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    tauto
  rw [e1, (wordFact F w).expect_mul_right _ hx2]
  change (wordFact F w).expect (M.erase j) ((wordFact F w).marg ψ (insert i0 (M.erase j)) * embedAt w p0 x) = _
  rw [hκ3, Matrix.smul_mul, Matrix.one_mul, map_smul,
    (wordFact F w).expect_of_disjoint (T := M.erase j) (T' := {i0})
      (by simp only [Finset.disjoint_singleton_right, Finset.mem_erase, not_and]; exact fun _ => hi0M)
      (by rw [Algebra.Super.Factorization.alg_singleton]; exact (mem_factor_iff F w i0 hs0 _).2 ⟨x, hx, rfl⟩),
    smul_smul, ntr_embedAt]

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
