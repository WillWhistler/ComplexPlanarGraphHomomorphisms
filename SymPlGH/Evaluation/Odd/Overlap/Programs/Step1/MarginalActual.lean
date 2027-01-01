module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ConditionedMarginal
public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChainLaws
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WithZero
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ActualPositive

/-!
# The one-site marginals of actual densities are actual

See Section 15.

The marginal of a block density at a slot is the controlled marginal map of the density evaluated at
the product of the units of the sites: the units form a one-term resolution of every site of positive
dimension (`isResolution_unit`). Hence the marginal, read as a vector of its site, is a member of the
collection with zero admitted (`marginalVec_mem`), its complex reading is positive (`isGram_marginal`),
and Lemma 15.21 for its left multiplication gives `M M = λ M` (`marginal_mul_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Refine Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The number of terms of the unit resolution: one for a site of positive dimension. -/
def unitCount (S : SiteAlphabet) (t : Fin S.types) : ℕ := if 0 < S.spin t then 1 else 0

/-- The points of the unit resolution. -/
def unitPt (L : ExactFieldPresentation) (S : SiteAlphabet) (t : Fin S.types) :
    Fin (unitCount S t) → SiteTensor L S [] [t] :=
  fun _ => siteUnit t

/-- **The unit resolution** of every site. -/
theorem isResolution_unit (C : ActualCollection L S conj) (t : Fin S.types) :
    IsResolution C t (unitCount S t) (unitPt L S t) := by
  unfold unitPt
  by_cases h : 0 < S.spin t
  · have e : unitCount S t = 1 := by simp [unitCount, h]
    rw [e]
    exact isResolution_one C t h
  · have e : unitCount S t = 0 := by simp [unitCount, h]
    rw [e]
    have h0 : S.spin t = 0 := by omega
    have hf : (fun _ : Fin 0 => (siteUnit t : SiteTensor L S [] [t])) = fun d => d.elim0 :=
      funext fun d => d.elim0
    rw [hf]
    exact isResolution_zero C t h0

/-- The tuple of units on a word of sites of positive dimension. -/
def unitCode : ∀ w : List (Fin S.types), (∀ t ∈ w, 0 < S.spin t) → CodeIdx (unitCount S) w
  | [], _ => ()
  | t :: w, h => (⟨0, by simp [unitCount, h t List.mem_cons_self]⟩,
      unitCode w fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- The entries of the site unit form the identity matrix. -/
theorem ent_unit {t : Fin S.types} (x y : Fin (S.spin t)) :
    ent (siteUnit t : SiteTensor L S [] [t]) x y = if x = y then 1 else 0 := rfl

/-- The pair coefficients of the unit resolution are Kronecker deltas. -/
theorem pairCoeff_unit : ∀ (w : List (Fin S.types)) (ζ : CodeIdx (unitCount S) w) (a b : SpinIdx S w),
    pairCoeff (unitPt L S) w ζ a b = if a = b then 1 else 0
  | [], _, _, _ => by simp [pairCoeff]
  | t :: w, ζ, a, b => by
    change ent (siteUnit t : SiteTensor L S [] [t]) b.1 a.1 * pairCoeff (unitPt L S) w ζ.2 a.2 b.2 = _
    rw [ent_unit, pairCoeff_unit w ζ.2 a.2 b.2]
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2
    · simp [h1, h2, Prod.ext_iff]
    · simp [h1, h2, Prod.ext_iff]
    · simp [Ne.symm h1, Prod.ext_iff, h1]
    · simp [Ne.symm h1, Prod.ext_iff, h1]

/-- The marginal coefficients of the unit resolution are deltas at the site and agreement
    elsewhere. -/
theorem margCoeff_unit : ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx (unitCount S) w)
    (a b : SpinIdx S w) (s s' : Fin (S.spin w[i])),
    margCoeff (unitPt L S) w i ζ a b s s' =
      (if spinAt w i a = s then 1 else 0) * (if spinAt w i b = s' then 1 else 0) * eqExcept L w i a b
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s' => by
    change ent (siteUnit t : SiteTensor L S [] [t]) s a.1 * ent (siteUnit t : SiteTensor L S [] [t]) b.1 s' *
      pairCoeff (unitPt L S) w ζ.2 a.2 b.2 =
      (if a.1 = s then 1 else 0) * (if b.1 = s' then 1 else 0) * (if a.2 = b.2 then 1 else 0)
    rw [ent_unit, ent_unit, pairCoeff_unit]
    by_cases h : s = a.1
    · simp [h]
    · simp [h, Ne.symm h]
  | t :: w, ⟨i + 1, hi⟩, ζ, a, b, s, s' => by
    change ent (siteUnit t : SiteTensor L S [] [t]) b.1 a.1 *
      margCoeff (unitPt L S) w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s' =
      (if spinAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2 = s then 1 else 0) *
        (if spinAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ b.2 = s' then 1 else 0) *
        ((if a.1 = b.1 then 1 else 0) * eqExcept L w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a.2 b.2)
    rw [ent_unit, margCoeff_unit w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s']
    by_cases h : a.1 = b.1
    · simp [h]
    · simp [h, Ne.symm h]

/-- The projected marginal of the unit resolution is the marginal matrix. -/
theorem projMarg_unit (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K)
    (ζ : CodeIdx (unitCount S) w) :
    projMarg (unitPt L S) conj w i f ζ = margMat conj w i f := by
  ext s s'
  simp only [projMarg, margMat, Matrix.of_apply, margCoeff_unit]

/-- The trace coefficients of the unit resolution are nonzero. -/
theorem traceCoeff_ne_zero {C : ActualCollection L S conj}
    (hr : ∀ t, IsResolution C t (unitCount S t) (unitPt L S t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx (unitCount S) w),
      traceCoeff (unitPt L S) w i ζ ≠ 0
  | _ :: w, ⟨0, _⟩, ζ => codeNorm_ne_zero hr w ζ.2
  | t :: w, ⟨i + 1, h⟩, ζ => by
    change tr (unitPt L S t ζ.1) * traceCoeff (unitPt L S) w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 ≠ 0
    exact mul_ne_zero (tr_ne_zero (hr t) ζ.1) (traceCoeff_ne_zero hr w _ ζ.2)

/-- The code points of an actual resolution are actual. -/
theorem codePt_mem {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
    {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]} (hr : ∀ t d, r t d ∈ C.actual [] [t]) :
    ∀ (w : List (Fin S.types)) (ζ : CodeIdx m w), codePt r w ζ ∈ C.actual [] w
  | [], _ => C.id_mem []
  | t :: w, ζ => C.tensor_mem _ _ (hr t ζ.1) (codePt_mem hr w ζ.2)

/-- A matrix of one site read as a vector of the site. -/
def siteVec {t : Fin S.types} (M : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) : SiteTensor L S [] [t] :=
  Matrix.of fun y _ => M y.1.1 y.1.2

/-- A word containing a site of spin zero has no spin indices. -/
theorem isEmpty_spinIdx : ∀ (w : List (Fin S.types)), (∃ t ∈ w, S.spin t = 0) → IsEmpty (SpinIdx S w)
  | [], h => by simp at h
  | t :: w, h => by
    obtain ⟨u, hu, h0⟩ := h
    rcases List.mem_cons.mp hu with rfl | hu
    · refine ⟨fun a => ?_⟩
      have := a.1.isLt
      omega
    · have := isEmpty_spinIdx w ⟨u, hu, h0⟩
      exact ⟨fun a => IsEmpty.false a.2⟩

/-- The marginal matrix vanishes when some site has spin zero. -/
theorem margMat_of_empty (w : List (Fin S.types)) (i : Fin w.length) (f : List ℕ → L.K)
    (h : ∃ t ∈ w, S.spin t = 0) : margMat conj w i f = 0 := by
  have := isEmpty_spinIdx w h
  ext s s'
  simp [margMat]

section Actual

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
  (k : Fin spinors.size) (i : Fin (spinors.sites k).length)

include hsp

/-- **The one-site marginal of an actual density is actual**, as a vector of its site, in the
collection with zero admitted. -/
theorem marginalVec_mem :
    siteVec (blockMarginal spinors conj k i (S.spin (spinors.sites k)[i])) ∈
      (ActualCollection.withZero C).actual [] [(spinors.sites k)[i]] := by
  classical
  rw [blockMarginal_eq_margMat]
  by_cases hpos : ∀ t ∈ spinors.sites k, 0 < S.spin t
  · have hr : ∀ t, IsResolution (ActualCollection.withZero C) t (unitCount S t) (unitPt L S t) :=
      fun t => isResolution_unit _ t
    have hρ : Doubling.densityOf (spinors.sites k) (spinors.coeff k) conj ∈
        (ActualCollection.withZero C).actual [] (spinors.sites k) := Or.inl (densityOf_mem hsp k)
    have hX := (ActualCollection.withZero C).comp_mem _ _
      (codePt_mem (C := ActualCollection.withZero C) (fun t _ => (ActualCollection.withZero C).unit_mem t)
        (spinors.sites k) (unitCode _ hpos))
      (marginalMap_mem hr hρ i)
    have hc : codeNorm (unitPt L S) (spinors.sites k) (unitCode _ hpos) *
        traceCoeff (unitPt L S) (spinors.sites k) i (unitCode _ hpos) ≠ 0 :=
      mul_ne_zero (codeNorm_ne_zero hr _ _) (traceCoeff_ne_zero hr _ i _)
    have hY := (ActualCollection.withZero C).smul_mem _ _ (inv_ne_zero hc) hX
    have e : siteVec (margMat conj (spinors.sites k) i (spinors.coeff k)) =
        (codeNorm (unitPt L S) (spinors.sites k) (unitCode _ hpos) *
          traceCoeff (unitPt L S) (spinors.sites k) i (unitCode _ hpos))⁻¹ •
        (marginalMap (unitPt L S) conj (Doubling.densityOf (spinors.sites k) (spinors.coeff k) conj) i *
          codePt (unitPt L S) (spinors.sites k) (unitCode _ hpos)) := by
      ext ⟨⟨s, s'⟩, ⟨⟩⟩ ⟨⟩
      rw [Matrix.smul_apply, smul_eq_mul]
      erw [marginalMap_densityOf hr (homogeneousOn_of_spinorsActual hsp k) i (unitCode _ hpos) s s']
      rw [projMarg_unit, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rfl
    rw [e]
    exact hY
  · push Not at hpos
    obtain ⟨t, ht, h0⟩ := hpos
    rw [margMat_of_empty _ i _ ⟨t, ht, by omega⟩]
    right
    ext y u
    simp [siteVec]

end Actual

/-- **The one-site marginal of an actual density is positive.** -/
theorem isGram_marginal (C : ActualCollection L S conj) (spinors : SpinorList L S) (k : Fin spinors.size)
    (i : Fin (spinors.sites k).length) :
    IsGram ((blockMarginal spinors conj k i (S.spin (spinors.sites k)[i])).map L.complexEmbedding) := by
  classical
  rw [blockMarginal_eq_margMat]
  by_cases hpos : ∀ t ∈ spinors.sites k, 0 < S.spin t
  · have hr : ∀ t, IsResolution C t (unitCount S t) (unitPt L S t) := fun t => isResolution_unit C t
    have := isGram_projMarg hr (spinors.sites k) i (spinors.coeff k) (unitCode _ hpos)
    rwa [projMarg_unit] at this
  · push Not at hpos
    obtain ⟨t, ht, h0⟩ := hpos
    rw [margMat_of_empty _ i _ ⟨t, ht, by omega⟩]
    simpa using IsGram.zero

/-! ### Left multiplication -/

/-- The left multiplication by a vector of one site. -/
def lmul {t : Fin S.types} (v : SiteTensor L S [] [t]) : SiteTensor L S [t] [t] :=
  mulT (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron v (1 : SiteTensor L S [t] [t]))

/-- The entry of the left multiplication by the vector of `M` at `((a, b), (a', b'))` is `M a a'`
    when `b = b'`, and `0` otherwise. -/
theorem lmul_apply {t : Fin S.types} (M : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K)
    (a b a' b' : Fin (S.spin t)) :
    lmul (siteVec M) ((a, b), ()) ((a', b'), ()) = M a a' * (if b = b' then 1 else 0) := by
  unfold lmul mulT
  rw [Matrix.mul_apply]
  simp only [siteMul, siteKron, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    siteVec, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
  simp only [siteAppendEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  simp

/-- Left multiplication by an actual one-site vector is actual. -/
theorem lmul_mem {C : ActualCollection L S conj} {t : Fin S.types} {v : SiteTensor L S [] [t]}
    (hv : v ∈ C.actual [] [t]) : lmul v ∈ C.actual [t] [t] :=
  C.comp_mem _ _ (C.tensor_mem _ _ hv (C.id_mem [t])) (C.mul_mem t)

/-- The coordinates of one site as pairs of spin indices. -/
def pairEquiv (S : SiteAlphabet) (t : Fin S.types) : WordSiteIdx S [t] ≃ Fin (S.spin t) × Fin (S.spin t) where
  toFun y := (y.1.1, y.1.2)
  invFun p := ((p.1, p.2), ())
  left_inv := by rintro ⟨⟨a, b⟩, ⟨⟩⟩; rfl
  right_inv _ := rfl

/-- Left multiplication by the vector of `M` is `M ⊗ 1` reindexed. -/
theorem lmul_eq {𝕜 : Type} [Field 𝕜] {t : Fin S.types} (M : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    (lmul (siteVec M) : Matrix _ _ L.K) =
      (M ⊗ₖ (1 : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K)).submatrix (pairEquiv S t) (pairEquiv S t) := by
  ext ⟨⟨a, b⟩, ⟨⟩⟩ ⟨⟨a', b'⟩, ⟨⟩⟩
  rw [lmul_apply]
  simp [pairEquiv, Matrix.one_apply]

/-- Left multiplication by the vector of a positive semidefinite matrix is positive semidefinite. -/
theorem isGram_lmul {t : Fin S.types} (M : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K)
    (hM : IsGram (M.map L.complexEmbedding)) :
    IsGram ((lmul (siteVec M) : Matrix _ _ L.K).map L.complexEmbedding) := by
  have h1 : IsGram (1 : Matrix (Fin (S.spin t)) (Fin (S.spin t)) ℂ) :=
    Refine.IsGram.of_exists ⟨Fin (S.spin t), inferInstance, 1, by simp⟩
  have h := Refine.IsGram.submatrix (Refine.IsGram.kronecker hM h1) (pairEquiv S t)
  convert h using 1
  rw [lmul_eq (𝕜 := L.K)]
  ext x y
  simp [Matrix.one_apply, apply_ite L.complexEmbedding]

/-- **(Lemma 15.21) for a one-site marginal**: `M M = λ M`. -/
theorem marginal_mul_self (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) (k : Fin spinors.size) (i : Fin (spinors.sites k).length) :
    ∃ c : L.K, blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]) *
        blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]) =
      c • blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]) := by
  have hmem := lmul_mem (marginalVec_mem C spinors hsp k i)
  have hgram := isGram_lmul _ (isGram_marginal C spinors k i)
  obtain ⟨c, hc⟩ := ActualCollection.mul_self_of_gram (ActualCollection.withZero C) hmem hgram
  refine ⟨c, ?_⟩
  have hc' : (lmul (siteVec (blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]))) :
      Matrix _ _ L.K) * lmul (siteVec (blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]))) =
      c • lmul (siteVec (blockMarginal spinors conj k i (S.spin (spinors.sites k)[i]))) := hc
  rw [lmul_eq (𝕜 := L.K), Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hc'
  ext a a''
  have e := congrFun (congrFun hc' ((pairEquiv S _).symm (a, a))) ((pairEquiv S _).symm (a'', a))
  simpa [Matrix.kroneckerMap_apply] using e

end Step1

end SymPlGH.Evaluation.Odd.Overlap
