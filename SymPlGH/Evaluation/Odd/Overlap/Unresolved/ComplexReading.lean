module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Rules
public import SymPlGH.Structure.Sheet.Extension

/-!
# Complex readings of actual tensors

Theorem 15.22 (statement: the collection is closed under composition, tensor
products, adjoints and nonzero scalars, and contains the site product, unit, trace and symmetry),
Lemma 15.21.

The complex readings `CActual C X Y` (nonzero complex multiples of the complex readings of actual
tensors) inherit the closure properties of the collection (`CActual.mul_mem`, `kron_mem`, `adj_mem`,
`smul_mem`) and contain the site operations. Every member is even. Lemma 13.1 holds for them:
a positive semidefinite member is a multiple of an orthogonal projection (`CActual.r1`). A nonzero
idempotent member has algebraic entries (`CActual.algebraic_of_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

section Readings

variable {X Y Z X' Y' : List (Fin S.types)}

/-- The complex reading is multiplicative. -/
theorem cread_mul (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y) :
    cread (g * f) = cread g * cread f :=
  Matrix.map_mul

/-- The complex reading commutes with site Kronecker products. -/
theorem cread_siteKron (f : SiteTensor L S X Y) (g : SiteTensor L S X' Y') :
    cread (siteKron f g) = siteKron (cread f) (cread g) := by
  ext y x
  simp [cread, siteKron, Matrix.kroneckerMap_apply]

/-- The complex reading carries the adjoint of the collection to the conjugate transpose. -/
theorem cread_siteAdj {conj : L.K →+* L.K} (C : ActualCollection L S conj) (f : SiteTensor L S X Y) :
    cread (siteAdj conj f) = (cread f)ᴴ := by
  ext y x
  simp [cread, siteAdj, C.conj_embedding]

/-- The complex reading of a scalar multiple. -/
theorem cread_smul (c : L.K) (f : SiteTensor L S X Y) :
    cread (c • f) = L.complexEmbedding c • cread f := by
  ext y x
  simp [cread]

/-- The complex reading of the identity is the identity. -/
theorem cread_one : cread (1 : SiteTensor L S X X) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The complex reading fixes the site multiplications. -/
theorem cread_siteMul (t : Fin S.types) : cread (siteMul t : SiteTensor L S _ _) = siteMul t := by
  ext y x
  simp only [cread, siteMul, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The complex reading fixes the site units. -/
theorem cread_siteUnit (t : Fin S.types) : cread (siteUnit t : SiteTensor L S _ _) = siteUnit t := by
  ext y x
  simp only [cread, siteUnit, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The complex reading of the site trace is the site trace. -/
theorem cread_siteTrace (t : Fin S.types) : cread (siteTrace t : SiteTensor L S _ _) = siteTrace t := by
  ext y x
  simp only [cread, siteTrace, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The complex embedding of a sign is the complex sign. -/
theorem cread_sgn (e : ZMod 2) : L.complexEmbedding (sgn L.K e) = sgn ℂ e := by
  unfold sgn; split_ifs <;> simp

/-- The complex reading of the site swap is the site swap. -/
theorem cread_siteSwap (t t' : Fin S.types) :
    cread (siteSwap t t' : SiteTensor L S _ _) = siteSwap t t' := by
  ext y x
  simp only [cread, siteSwap, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [cread_sgn]

end Readings

namespace CActual

variable {conj : L.K →+* L.K} (C : ActualCollection L S conj)
variable {X Y Z X' Y' : List (Fin S.types)}

/-- Complex readings of actual tensors are complex actual. -/
theorem of_actual {f : SiteTensor L S X Y} (hf : f ∈ C.actual X Y) : cread f ∈ CActual C X Y :=
  ⟨f, hf, 1, one_ne_zero, by rw [one_smul]⟩

/-- Complex actual maps compose. -/
theorem mul_mem {g : Matrix (WordSiteIdx S Z) (WordSiteIdx S Y) ℂ}
    {f : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ}
    (hg : g ∈ CActual C Y Z) (hf : f ∈ CActual C X Y) : g * f ∈ CActual C X Z := by
  obtain ⟨g0, hg0, a, ha, rfl⟩ := hg
  obtain ⟨f0, hf0, b, hb, rfl⟩ := hf
  refine ⟨g0 * f0, C.comp_mem _ _ hf0 hg0, a * b, mul_ne_zero ha hb, ?_⟩
  rw [cread_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Site Kronecker products of complex actual maps are complex actual. -/
theorem kron_mem {f : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ}
    {g : Matrix (WordSiteIdx S Y') (WordSiteIdx S X') ℂ}
    (hf : f ∈ CActual C X Y) (hg : g ∈ CActual C X' Y') :
    siteKron f g ∈ CActual C (X ++ X') (Y ++ Y') := by
  obtain ⟨f0, hf0, a, ha, rfl⟩ := hf
  obtain ⟨g0, hg0, b, hb, rfl⟩ := hg
  refine ⟨siteKron f0 g0, C.tensor_mem _ _ hf0 hg0, a * b, mul_ne_zero ha hb, ?_⟩
  rw [cread_siteKron]
  ext y x
  simp [siteKron, Matrix.kroneckerMap_apply]
  ring

/-- Adjoints of complex actual maps are complex actual. -/
theorem adj_mem {f : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ} (hf : f ∈ CActual C X Y) :
    fᴴ ∈ CActual C Y X := by
  obtain ⟨f0, hf0, a, ha, rfl⟩ := hf
  refine ⟨siteAdj conj f0, C.adj_mem _ hf0, star a, star_ne_zero.mpr ha, ?_⟩
  rw [cread_siteAdj C, conjTranspose_smul]

/-- Nonzero multiples of complex actual maps are complex actual. -/
theorem smul_mem {f : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ} (hf : f ∈ CActual C X Y)
    {c : ℂ} (hc : c ≠ 0) : c • f ∈ CActual C X Y := by
  obtain ⟨f0, hf0, a, ha, rfl⟩ := hf
  exact ⟨f0, hf0, c * a, mul_ne_zero hc ha, by rw [smul_smul]⟩

/-- Identities are complex actual. -/
theorem one_mem (X : List (Fin S.types)) : (1 : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ) ∈
    CActual C X X := by
  have := of_actual C (C.id_mem X)
  rwa [cread_one] at this

/-- The site multiplications are complex actual. -/
theorem siteMul_mem (t : Fin S.types) : (siteMul t : SiteMatrix ℂ S [t, t] [t]) ∈ CActual C [t, t] [t] := by
  have := of_actual C (C.mul_mem t)
  rwa [cread_siteMul] at this

/-- The site units are complex actual. -/
theorem siteUnit_mem (t : Fin S.types) : (siteUnit t : SiteMatrix ℂ S [] [t]) ∈ CActual C [] [t] := by
  have := of_actual C (C.unit_mem t)
  rwa [cread_siteUnit] at this

/-- The site traces are complex actual. -/
theorem siteTrace_mem (t : Fin S.types) : (siteTrace t : SiteMatrix ℂ S [t] []) ∈ CActual C [t] [] := by
  have := of_actual C (C.trace_mem t)
  rwa [cread_siteTrace] at this

/-- The site swaps are complex actual. -/
theorem siteSwap_mem (t t' : Fin S.types) :
    (siteSwap t t' : SiteMatrix ℂ S [t, t'] [t', t]) ∈ CActual C [t, t'] [t', t] := by
  have := of_actual C (C.swap_mem t t')
  rwa [cread_siteSwap] at this

/-- Every member is even. -/
theorem even {f : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) ℂ} (hf : f ∈ CActual C X Y) :
    f * parityOp (𝕜 := ℂ) X =
      parityOp (𝕜 := ℂ) Y * f := by
  obtain ⟨f0, hf0, a, -, rfl⟩ := hf
  have h := C.even f0 hf0
  refine Matrix.ext fun y x => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [parityOp, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply,
    smul_eq_mul, cread, Matrix.map_apply]
  have e := ActualCollection.even_entry f0 h y x
  have e' := congrArg L.complexEmbedding e
  simp only [map_mul, cread_sgn] at e'
  linear_combination a * e'

/-- **(Lemma 15.21)** on complex readings: a positive semidefinite member is a nonnegative multiple
of an orthogonal projection. -/
theorem r1 {Q : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ} (hQ : Q ∈ CActual C X X)
    (psd : Q.PosSemidef) : ∃ (c : ℝ) (p : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ),
      0 ≤ c ∧ p * p = p ∧ pᴴ = p ∧ Q = (c : ℂ) • p := by
  obtain ⟨F, hF, a, ha, rfl⟩ := hQ
  obtain ⟨j, k, hjk, b, hb⟩ := C.exists_pow_ray hF
  have hpow : (a • cread F) ^ k =
      (a ^ (k - j) * L.complexEmbedding b) • (a • cread F) ^ j := by
    have e1 : cread F ^ k = L.complexEmbedding b • cread F ^ j := by
      unfold cread
      rw [← map_pow_complex, ← map_pow_complex, hb]
      ext y x
      simp
    rw [smul_pow, smul_pow, e1, smul_smul, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [show k = (k - j) + j by omega, pow_add]
    ring_nf
    rw [show k - j + j - j = k - j by omega]
    ring
  obtain ⟨δ, hδ, hsq⟩ := psd_mul_self_of_pow_eq psd hjk hpow
  by_cases h0 : δ = 0
  · refine ⟨0, 0, le_rfl, by simp, by simp, ?_⟩
    rw [h0] at hsq
    have herm := psd.1
    have : (a • cread F)ᴴ * (a • cread F) = 0 := by
      rw [herm.eq, hsq]; simp
    rw [Matrix.conjTranspose_mul_self_eq_zero] at this
    rw [this]; simp
  · refine ⟨δ, ((δ : ℂ)⁻¹) • (a • cread F), hδ, ?_, ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      have : (δ : ℂ) ≠ 0 := by exact_mod_cast h0
      field_simp
    · rw [conjTranspose_smul, psd.1.eq]
      congr 1
      simp
    · rw [smul_smul]
      have : (δ : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [mul_inv_cancel₀ this, one_smul]

/-- A nonzero idempotent member has algebraic entries. -/
theorem algebraic_of_idem {Q : Matrix (WordSiteIdx S X) (WordSiteIdx S X) ℂ} (hQ : Q ∈ CActual C X X)
    (idem : Q * Q = Q) (ne : Q ≠ 0) : ∀ y x, IsAlgebraic ℚ (Q y x) := by
  obtain ⟨F, -, a, ha, rfl⟩ := hQ
  have hF2 : a • cread (F * F) = cread F := by
    rw [cread_mul]
    have := idem
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
    have h2 : (a * a) • (cread F * cread F) = a • cread F := this
    rw [show a * a = a * a from rfl, mul_smul] at h2
    exact smul_right_injective _ ha h2
  have hFne : cread F ≠ 0 := by
    intro h; apply ne; rw [h, smul_zero]
  obtain ⟨y0, x0, hyx⟩ : ∃ y x, cread F y x ≠ 0 := by
    by_contra h
    push Not at h
    exact hFne (Matrix.ext h)
  have e := congrFun (congrFun hF2 y0) x0
  simp only [Matrix.smul_apply, smul_eq_mul] at e
  have hm : cread (F * F) y0 x0 ≠ 0 := by
    intro h; rw [h, mul_zero] at e; exact hyx e.symm
  have ha' : a = cread F y0 x0 / cread (F * F) y0 x0 := by
    field_simp; exact e
  intro y x
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [ha']
  have : cread F y0 x0 / cread (F * F) y0 x0 * cread F y x =
      L.complexEmbedding (F y0 x0 / (F * F) y0 x0 * F y x) := by
    simp [cread, map_div₀]
  rw [this]
  exact L.isAlgebraic_complexEmbedding _

end CActual

end Structure

end SymPlGH.Evaluation.Odd.Overlap
