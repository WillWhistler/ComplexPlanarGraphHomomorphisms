module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Fullness

/-!
# Fullness after conditioning: the conditioned marginals are multiples of the points

See Lemma 12.7.

* `eq_smul_of_count`: let `D` be a finite family of nonzero matrices with `∑_{M ∈ D} M = μ 1`, each
  lying under some point `r_d` of a resolution (`r_d M = M`). If `D` has at most as many members as
  the resolution, then each `M ∈ D` is `μ r_d` for the point under which it lies. The points under
  which the members lie are unique (the points are orthogonal), every point has a member under it
  (`r_d = μ⁻¹ ∑_{M under r_d} M` and `r_d ≠ 0`), so this map is a bijection.
* `condMarginal_eq_smul`: Lemma 12.7 for the formal collection. With maximal resolutions every
  conditioned one-site marginal `condMarginal` is a multiple of the point at its slot. The distinct
  supports form a resolution in the collection itself (`refined_isResolution`), available by the
  trivial pin chain, so maximality bounds their number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
variable {C : ActualCollection L S conj}

/-- **Counting the refinement** (Theorem 15.22). -/
theorem eq_smul_of_count {t : Fin S.types} {q : ℕ} {r : Fin q → SiteTensor L S [] [t]}
    (hr : IsResolution C t q r) (D : Finset (Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K))
    {μ : L.K} (hμ0 : μ ≠ 0) (hsum : ∑ M ∈ D, M = μ • 1) (hne : ∀ M ∈ D, M ≠ 0)
    (hunder : ∀ M ∈ D, ∃ d, entMat (r d) * M = M) (hcard : D.card ≤ q)
    {M : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K} (hM : M ∈ D) {d : Fin q}
    (hd : entMat (r d) * M = M) : M = μ • entMat (r d) := by
  classical
  have idem : ∀ e, entMat (r e) * entMat (r e) = entMat (r e) := fun e => by
    ext x y
    simpa [entMat, Matrix.mul_apply] using prod_entries hr e e x y
  have orth : ∀ e e', e ≠ e' → entMat (r e) * entMat (r e') = 0 := fun e e' h => by
    ext x y
    simpa [entMat, Matrix.mul_apply, h] using prod_entries hr e e' x y
  have hRne : ∀ e, entMat (r e) ≠ 0 := fun e h0 => hr.ne_zero e (by
    rw [← siteVec_entMat (r e), h0, siteVec_zero])
  -- the point under a member is unique
  have uniq : ∀ M ∈ D, ∀ e e', entMat (r e) * M = M → entMat (r e') * M = M → e = e' := by
    intro M hM e e' he he'
    by_contra hee
    apply hne M hM
    rw [← he, ← he', ← Matrix.mul_assoc, orth e e' hee, Matrix.zero_mul]
  -- every point is the sum of the members under it
  have hfib : ∀ e, entMat (r e) = μ⁻¹ • ∑ M ∈ D.filter (fun M => entMat (r e) * M = M), M := by
    intro e
    have h1 : entMat (r e) = μ⁻¹ • ∑ M ∈ D, entMat (r e) * M := by
      rw [← Matrix.mul_sum, hsum, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hμ0,
        one_smul]
    conv_lhs => rw [h1]
    rw [Finset.sum_filter]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with h
    · exact h
    · obtain ⟨e', he'⟩ := hunder M hM
      have hee : e ≠ e' := fun h' => h (h' ▸ he')
      rw [← he', ← Matrix.mul_assoc, orth e e' hee, Matrix.zero_mul]
  have hnonempty : ∀ e, ∃ M ∈ D, entMat (r e) * M = M := by
    intro e
    by_contra hno
    push Not at hno
    apply hRne e
    rw [hfib e, Finset.filter_false_of_mem (fun M hM => hno M hM), Finset.sum_empty, smul_zero]
  choose g hgD hg using hnonempty
  have ginj : Function.Injective g := fun e e' h =>
    uniq (g e) (hgD e) e e' (hg e) (h ▸ hg e')
  -- g is a bijection onto D
  set G : Fin q → D := fun e => ⟨g e, hgD e⟩
  have Ginj : Function.Injective G := fun e e' h => ginj (congrArg Subtype.val h)
  have hcardle : Fintype.card D ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hcard
  have Gsurj : Function.Surjective G := by
    have hc : Fintype.card (Fin q) = Fintype.card D :=
      le_antisymm (Fintype.card_le_of_injective G Ginj) hcardle
    exact ((Fintype.bijective_iff_injective_and_card G).mpr ⟨Ginj, hc⟩).2
  have hgd : ∀ M ∈ D, ∀ e, entMat (r e) * M = M → M = g e := by
    intro M hM e he
    obtain ⟨e', he'⟩ := Gsurj ⟨M, hM⟩
    have hMe : M = g e' := (congrArg Subtype.val he').symm
    have : e' = e := uniq M hM e' e (hMe ▸ hg e') he
    rw [hMe, this]
  have hfilt : D.filter (fun M => entMat (r d) * M = M) = {M} := by
    ext M'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hM', h'⟩
      rw [hgd M' hM' d h', hgd M hM d hd]
    · rintro rfl
      exact ⟨hM, hd⟩
  rw [hfib d, hfilt, Finset.sum_singleton, smul_smul, mul_inv_cancel₀ hμ0, one_smul]

end Refine

open Refine Pins GradedDensity
open scoped BigOperators ComplexOrder

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The index list of a spin index gives valid letters for its word. -/
theorem validLetters_idxList : ∀ {w : List (Fin S.types)} (a : SpinIdx S w),
    Doubling.ValidLetters w (idxList a)
  | [], _ => List.Forall₂.nil
  | _ :: _, a => List.Forall₂.cons a.1.isLt (validLetters_idxList a.2)

/-- The coefficients of actual spinors are homogeneous on their sites. -/
theorem homogeneousOn_of_spinorsActual {C : ActualCollection L S conj} {spinors : SpinorList L S}
    (hsp : C.SpinorsActual spinors) (k : Fin spinors.size) :
    HomogeneousOn (spinors.sites k) (spinors.coeff k) := by
  intro a b ha hb
  have h := Doubling.homogeneous_of_spinorsActual C spinors hsp k (idxList a) (idxList b)
    (validLetters_idxList a) (validLetters_idxList b) ha hb
  rwa [Doubling.sum_letterParities, Doubling.sum_letterParities] at h

/-- The density of an actual spinor is actual. -/
theorem densityOf_mem {C : ActualCollection L S conj} {spinors : SpinorList L S}
    (hsp : C.SpinorsActual spinors) (k : Fin spinors.size) :
    Doubling.densityOf (spinors.sites k) (spinors.coeff k) conj ∈ C.actual [] (spinors.sites k) := by
  obtain ⟨c, hc, hmem⟩ := hsp k
  have := C.smul_mem _ _ (inv_ne_zero hc) hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **The projected marginal is a multiple of the point at its slot**, under maximal resolutions and
a scalar marginal. -/
theorem projMarg_eq_smul {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
    {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]} (hmax : MaximalResolutions C m r)
    {w : List (Fin S.types)} {f : List ℕ → L.K} (hf : HomogeneousOn w f)
    (hρ : Doubling.densityOf w f conj ∈ C.actual [] w) (i : Fin w.length) {c : L.K}
    (hc : margMat conj w i f = c • 1) (ζ0 : CodeIdx m w) :
    ∃ μ : L.K, projMarg r conj w i f ζ0 = μ • entMat (r w[i] (codeAt w i ζ0)) := by
  classical
  have hr := hmax.res
  choose τ hτ using fun t => tr_eq_of_resolution hr t
  have hτ' : EqualTraces r τ := hτ
  by_cases hempty : IsEmpty (Fin (S.spin w[i]))
  · exact ⟨0, by ext s; exact isEmptyElim s⟩
  have : Nonempty (Fin (S.spin w[i])) := not_isEmpty_iff.mp hempty
  by_cases hc0 : c = 0
  · -- every projected marginal vanishes
    refine ⟨0, ?_⟩
    rw [zero_smul]
    have hs := sum_projMarg_of_scalar hr w i f hc
    rw [hc0, zero_smul] at hs
    have htr : ∑ ζ, ((projMarg r conj w i f ζ).map L.complexEmbedding).trace = 0 := by
      rw [← Matrix.trace_sum, ← mapF_sum, hs]
      simp
    have hnn : ∀ ζ, 0 ≤ ((projMarg r conj w i f ζ).map L.complexEmbedding).trace := fun ζ => by
      obtain ⟨k', X, hX⟩ := isGram_projMarg hr w i f ζ (conj := conj)
      rw [hX]
      exact trace_conjTranspose_mul_self_nonneg' X
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ζ _ => hnn ζ).mp htr ζ0 (Finset.mem_univ _)
    by_contra hne
    exact (isGram_projMarg hr w i f ζ0 (conj := conj)).trace_ne_zero
      (fun h => hne (mapF_injective (by simpa using h))) h0
  obtain ⟨μ, hμpos, hμ⟩ := scale_facts hr hτ' hf hρ i ζ0 hc hc0
  have hμ0 : μ ≠ 0 := mu_ne_zero hμpos
  by_cases hz : projMarg r conj w i f ζ0 = 0
  · exact ⟨0, by rw [hz, zero_smul]⟩
  refine ⟨μ, ?_⟩
  have hres := refined_isResolution hr hτ' hf hρ i ζ0 hc hc0 hμpos hμ
  have havail : Available C w[i] (supports r conj w i f).card :=
    ⟨L, conj, RingHom.id L.K, C, PinChain.refl C, _, hres⟩
  have hcard := hmax.max w[i] _ havail
  refine eq_smul_of_count (hr w[i]) (supports r conj w i f) hμ0
    (sum_supports hr hτ' hf hρ i ζ0 hc hc0 hμpos hμ) ?_ ?_ hcard
    ((mem_supports i).mpr ⟨ζ0, hz, rfl⟩) (entMat_mul_projMarg hr w i f ζ0)
  · intro M hM
    obtain ⟨ζ, hζ, rfl⟩ := (mem_supports i).mp hM
    exact hζ
  · intro M hM
    obtain ⟨ζ, _, rfl⟩ := (mem_supports i).mp hM
    exact ⟨_, entMat_mul_projMarg hr w i f ζ⟩

/-- **Fullness after conditioning** (Lemma 12.7): with maximal resolutions, every
conditioned one-site marginal is a multiple of the point at its slot. -/
theorem condMarginal_eq_smul {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
    {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]} (hmax : MaximalResolutions C m r)
    (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) (hfull : FullMarginals spinors conj)
    (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
    (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])) :
    ∃ c : L.K, condMarginal spinors conj r k i z =
      c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val := by
  obtain ⟨c, hc⟩ := hfull k i
  rw [blockMarginal_eq_margMat] at hc
  obtain ⟨μ, hμ⟩ := projMarg_eq_smul hmax (homogeneousOn_of_spinorsActual hsp k) (densityOf_mem hsp k)
    i hc (toCode _ z)
  refine ⟨μ, ?_⟩
  rw [condMarginal_eq_projMarg, hμ, codeAt_toCode]
  congr 1
  ext s s'
  simp [entMat, siteEntry_val]

end SymPlGH.Evaluation.Odd.Overlap
