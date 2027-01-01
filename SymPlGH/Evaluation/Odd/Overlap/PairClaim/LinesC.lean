module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.RangeProj

/-!
# (Lemma 15.21): an inclusion-minimal non-scalar marginal on three factors gives lines

Lemma 15.21 with its proof, Lemma 15.21.

Let `T` be an inclusion-minimal set of factors of a block word with non-scalar marginal, `|T| ≥ 3`,
`j ∈ T`, `i₀ ∈ T` another factor and `M = T ∖ {i₀}`. The flattening `Λ x = E_M(ρ ι(x))` of the factor
`i₀` (`flatMat`), followed by the splitting tensor of the factor `j`, is an actual tensor `W` from the
site of `i₀` to `t ++ w` (`t` the site of `j`); its range projection `E` (Lemma 13.1) is an actual projection
fixing `1 ⊗ 1`.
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
open Algebra.Super (IsHom dens ntr IsScalar)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)

/-- The actual reading of the flattening of a factor at position `p₀` into the factors `B`. -/
def flatMat (w : List (Fin S.types)) (p0 : Fin w.length) (Q0 : SiteMatrix ℂ S [w[p0]] [w[p0]])
    (PB : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) (ρ : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S [w[p0]]) ℂ :=
  PB * leftMul (L := L) w (vecOfC ρ) * insertM w p0 * Q0

/-- For actual `Q0` and `PB`, the flattened matrix at slot `p0` is actual. -/
theorem flatMat_mem (w : List (Fin S.types)) (p0 : Fin w.length) {Q0 : SiteMatrix ℂ S [w[p0]] [w[p0]]}
    (hQ0 : Q0 ∈ CActual C [w[p0]] [w[p0]]) {PB : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPB : PB ∈ CActual C w w) {ρ : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    (hcol : colOf w (vecOfC ρ) ∈ CActual C [] w) :
    flatMat (L := L) w p0 Q0 PB ρ ∈ CActual C [w[p0]] w :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.mul_mem C hPB (leftMul_mem C w hcol))
    (insertM_mem C w p0)) hQ0

/-- The flattening matrix applied to `u` is the vectorised flattening of `ψ` against the embedding
    at `p0` of `Q0` acting on the matrix of `u`. -/
theorem flatMat_mulVec (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (p0 : Fin w.length)
    (Q0 : SiteMatrix ℂ S [w[p0]] [w[p0]]) (B : Finset (Fin (wordFact F w).m))
    {PB : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPB : ∀ v, PB *ᵥ v = vecOfC ((wordFact F w).expect B (opOf v))) (ψ : SpinIdx S w → ℂ)
    (u : WordSiteIdx S [w[p0]] → ℂ) :
    flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ u =
      vecOfC ((wordFact F w).flat ψ B (embedAt w p0 (actOn Q0 (matOf u)))) := by
  have hins : ∀ z : SiteMat S w[p0], insertM w p0 *ᵥ vecOf z = vecOfC (embedAt w p0 z) := by
    intro z; rw [← opOf_insertM w p0 z, vecOfC_opOf]
  have hQv : Q0 *ᵥ u = vecOf (actOn Q0 (matOf u)) := by
    rw [actOn_eq_matOf', vecOf_matOf, vecOf_matOf]
  rw [flatMat, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hQv, hins, leftMul_mulVec,
    opOf_vecOfC, opOf_vecOfC, hPB, opOf_vecOfC]
  rfl

/-- **The flattening read at one other factor is scalar**: with `j ∈ M` and the marginal on
`{j, i₀}` scalar, `E_{j}(E_M(ρ ι(x))) = c ntr(x)` for `x` in the factor `i₀`. -/
theorem expect_single_flat (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    {j i0 : Fin (wordFact F w).m} (hji : j ≠ i0) {M : Finset (Fin (wordFact F w).m)} (hjM : j ∈ M)
    {κ : ℂ} (hκ : (wordFact F w).marg ψ {j, i0} = κ • 1) {X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    (hX : X ∈ ((wordFact F w).factor i0).carrier) :
    (wordFact F w).expect {j} ((wordFact F w).flat ψ M X) = (κ * ntr X) • 1 := by
  have hX2 : X ∈ (wordFact F w).alg {j, i0} :=
    (wordFact F w).factor_le_alg (by simp) hX
  have e1 : (wordFact F w).expect {j} ((wordFact F w).flat ψ M X) =
      (wordFact F w).expect {j} (dens ψ * X) := by
    rw [Algebra.Super.Factorization.flat, ← LinearMap.comp_apply, (wordFact F w).expect_expect,
      Finset.singleton_inter_of_mem hjM]
  have e2 : (wordFact F w).expect {j} (dens ψ * X) =
      (wordFact F w).expect {j} ((wordFact F w).expect {j, i0} (dens ψ * X)) := by
    rw [← LinearMap.comp_apply, (wordFact F w).expect_expect,
      Finset.singleton_inter_of_mem (by simp)]
  rw [e1, e2, (wordFact F w).expect_mul_right _ hX2]
  change (wordFact F w).expect {j} ((wordFact F w).marg ψ {j, i0} * X) = _
  rw [hκ, Matrix.smul_mul, Matrix.one_mul, map_smul,
    (wordFact F w).expect_of_disjoint (T := {j}) (T' := {i0}) (by simp [hji])
      (by rw [Algebra.Super.Factorization.alg_singleton]; exact hX), smul_smul]

/-- **The contraction of the splitting tensor with the unit of the word**: for `Z` whose
expectation onto the factor `j` is scalar, the second leg of `isoM Z` contracted with `vec 1` is a
multiple of the unit of the site. -/
theorem isoM_contract (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (j : Fin (wordFact F w).m)
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w j = ⟨p, i⟩)
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]}
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect (Finset.univ.erase j) (opOf v)))
    {Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} {c : ℂ} (hZ : (wordFact F w).expect {j} Z = c • 1)
    (x : SiteIdx S w[p]) :
    ∑ y : WordSiteIdx S w, star (vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) y) *
        (isoM (L := L) w p Q PC *ᵥ vecOfC Z) ((x, y) : WordSiteIdx S (w[p] :: w)) =
      c * ((Fintype.card (SpinIdx S w) : ℂ) / Fintype.card (Fin (S.spin w[p]))) *
        (if x.1 = x.2 then 1 else 0) := by
  obtain ⟨-, hQh, hQin, hQfix⟩ := hQ
  have a0 : SpinIdx S w := Classical.arbitrary _
  have : Nonempty (Fin (S.spin w[p])) := ⟨spinComp w a0 p⟩
  have hnt : (Fintype.card (Fin (S.spin w[p])) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnw : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : rowM Q ((x, ()) : WordSiteIdx S [w[p]]) ∈ ((F w[p]).factor i).carrier := by
    rw [rowM_eq_adj hQh]
    exact ((F w[p]).factor i).star_mem _ (hQin _)
  obtain ⟨r, hrdef⟩ : ∃ r, r = rowM Q ((x, ()) : WordSiteIdx S [w[p]]) := ⟨_, rfl⟩
  rw [← hrdef] at hr
  have hrj : embedAt w p r ∈ (wordFact F w).alg {j} := by
    rw [Algebra.Super.Factorization.alg_singleton]; exact (mem_factor_iff F w j hs _).2 ⟨r, hr, rfl⟩
  rw [isoM_mulVec]
  change star (vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) ⬝ᵥ
    (PC *ᵥ vecOfC (embedAt w p (rowM Q ((x, ()) : WordSiteIdx S [w[p]])) * Z)) = _
  rw [← hrdef]
  rw [hPC, opOf_vecOfC, dot_vecOfC, conjTranspose_one, Matrix.one_mul,
    (wordFact F w).trace_expect, ← (wordFact F w).trace_mul_expect_mem {j} Z hrj, hZ,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  have htr : (embedAt w p r).trace = (Fintype.card (SpinIdx S w) : ℂ) * (r.trace / Fintype.card (Fin (S.spin w[p]))) := by
    have hn := ntr_embedAt w p r
    unfold Algebra.Super.ntr at hn
    rw [div_eq_iff hnw] at hn
    rw [hn]; ring
  have hr1 : r.trace = if x.1 = x.2 then 1 else 0 := by
    have h := trace_rowM_mul Q ((x, ()) : WordSiteIdx S [w[p]]) 1
    rw [Matrix.mul_one, ← hrdef] at h
    rw [h]
    have hf := hQfix 1 (((F w[p]).factor i).carrier.one_mem)
    rw [actOn_eq_matOf'] at hf
    rw [← vecOf_matOf (Q *ᵥ vecOf 1), hf]
    simp [vecOf, Matrix.one_apply]
  rw [htr, hr1]
  field_simp

/-- The unit of a site in coordinates. -/
def unitX (t : Fin S.types) : SiteIdx S t → ℂ := fun b => if b.1 = b.2 then 1 else 0

/-- **The range projection of the split flattening** (Lemma 15.21, first paragraph). -/
theorem line_setup (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    (hψ : ψ ≠ 0) (hcol : colOf w (vecOfC (dens ψ)) ∈ CActual C [] w)
    (j : Fin (wordFact F w).m) {M : Finset (Fin (wordFact F w).m)}
    (hMs : IsScalar ((wordFact F w).marg ψ M))
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w j = ⟨p, i⟩)
    {p0 : Fin w.length} {k0 : Fin (F w[p0]).m}
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]} (hQmem : Q ∈ CActual C [w[p]] [w[p]])
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {Q0 : SiteMatrix ℂ S [w[p0]] [w[p0]]} (hQ0mem : Q0 ∈ CActual C [w[p0]] [w[p0]])
    (hQ0 : ProjectsOnto Q0 (Subalgebra.toSubmodule ((F w[p0]).factor k0).carrier))
    {PB : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hPBmem : PB ∈ CActual C w w)
    (hPB : ∀ v, PB *ᵥ v = vecOfC ((wordFact F w).expect M (opOf v)))
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hPCmem : PC ∈ CActual C w w)
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect (Finset.univ.erase j) (opOf v))) :
    ∃ (c : ℂ) (E : Matrix (WordSiteIdx S ([w[p]] ++ w)) (WordSiteIdx S ([w[p]] ++ w)) ℂ), c ≠ 0 ∧
      isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ) *
        (isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ))ᴴ = c • E ∧
      E ∈ CActual C ([w[p]] ++ w) ([w[p]] ++ w) ∧ E * E = E ∧ Eᴴ = E ∧
      E * (isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ)) =
        isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ) ∧
      E *ᵥ (fun b : SiteIdx S w[p] × WordSiteIdx S w =>
          unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2) =
        (fun b : SiteIdx S w[p] × WordSiteIdx S w =>
          unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2) := by
  set W := isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ) with hW
  have hWmem : W ∈ CActual C [w[p0]] ([w[p]] ++ w) :=
    CActual.mul_mem C (isoM_mem C w p hQmem hPCmem) (flatMat_mem w p0 hQ0mem hPBmem hcol)
  -- the image of the unit
  obtain ⟨κ, hκ⟩ := hMs
  have a0 : SpinIdx S w := Classical.arbitrary _
  have : Nonempty (Fin (S.spin w[p])) := ⟨spinComp w a0 p⟩
  have hnt : (Fintype.card (Fin (S.spin w[p])) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hκ0 : κ ≠ 0 := by
    intro h0
    have htr := (wordFact F w).trace_marg ψ M
    rw [hκ, h0, zero_smul, trace_zero] at htr
    exact Algebra.Super.star_dot_self_ne_zero hψ htr.symm
  have hW1 : W *ᵥ vecOf (1 : SiteMat S w[p0]) = (κ / Fintype.card (Fin (S.spin w[p]))) •
      (fun b : SiteIdx S w[p] × WordSiteIdx S w =>
        unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2) := by
    rw [hW, ← mulVec_mulVec, flatMat_mulVec F w p0 Q0 M hPB, matOf_vecOf,
      hQ0.2.2.2 1 (((F w[p0]).factor k0).carrier.one_mem), LabelledProd.embedAt_one]
    have hflat : (wordFact F w).flat ψ M 1 = κ • 1 := by
      rw [Algebra.Super.Factorization.flat, Matrix.mul_one]; exact hκ
    have hp := isoM_prod (L := L) F w j hs hQ (Finset.notMem_erase j _) hPC
      (((F w[p]).factor i).carrier.one_mem)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem ((wordFact F w).alg (Finset.univ.erase j))) κ)
    rw [LabelledProd.embedAt_one, Matrix.one_mul] at hp
    rw [hflat, hp]
    funext b
    simp only [kronV, Pi.smul_apply, smul_eq_mul, vecOfC_smul, unitX, vecOf]
    change (1 : SiteMat S w[p]) b.1.1 b.1.2 / _ * (κ * vecOfC 1 b.2) = _
    simp only [Matrix.one_apply]
    split_ifs <;> ring
  have hk : (κ / Fintype.card (Fin (S.spin w[p])) : ℂ) ≠ 0 := div_ne_zero hκ0 hnt
  have hf : (fun b : SiteIdx S w[p] × WordSiteIdx S w =>
      unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2) ≠ 0 := by
    intro h0
    have a1 : Fin (S.spin w[p]) := Classical.arbitrary _
    have := congrFun h0 ((a1, a1), GradedDensity.unitOf a0 a0)
    have e : vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) (GradedDensity.unitOf a0 a0) = 1 := by
      simp only [vecOfC, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf, WordAlgebra.tauI_self,
        Algebra.Super.sgn_zero, one_mul]
      simp [Matrix.one_apply, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf]
    have e2 : unitX w[p] (a1, a1) = 1 := by simp [unitX]
    simp only [Pi.zero_apply] at this
    rw [e, e2] at this
    norm_num at this
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, zero_mulVec] at hW1
    exact hf ((smul_eq_zero.1 hW1.symm).resolve_left hk)
  obtain ⟨c, E, hc, hWW, hEmem, hEE, hEh, hEW⟩ := exists_rangeProj C hWmem hWne
  refine ⟨c, E, hc, hWW, hEmem, hEE, hEh, hEW, ?_⟩
  have h1 : E *ᵥ (W *ᵥ vecOf (1 : SiteMat S w[p0])) = W *ᵥ vecOf (1 : SiteMat S w[p0]) := by
    rw [mulVec_mulVec, hEW]
  rw [hW1, mulVec_smul] at h1
  exact smul_right_injective _ hk h1

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
