module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.FactorTools

/-!
# Splitting a graded-simple factor (Theorem 15.22)

See Section 15.

For actual graded-simple `U ⊆ X` with actual projections, `V = U' ∩ X` (`commutantIn U X`):

* has an actual projection (`commutantIn_proj`, the averaging times the projection onto `X`);
* `X` is spanned by the products `u v` (`span_mul`), the reconstruction `avg_reconstruct`;
* `dim X = dim U · dim V` (`finrank_split`), by the independence `eq_zero_of_sum_mul`;
* `V` is graded-simple (`commutantIn_simple`): an element of the graded centre of `V`
  supercommutes with `U` and `V`, hence with `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- The graded commutant of `U` inside `X`. -/
def commutantIn {t : Fin S.types} (U X : Algebra.Super.GradedStarSub (sitePar S t)) :
    Algebra.Super.GradedStarSub (sitePar S t) :=
  infSub (Algebra.Super.gradedCommutantSub U) X

/-- Membership in the commutant of `U` within `X`. -/
theorem mem_commutantIn {t : Fin S.types} {U X : Algebra.Super.GradedStarSub (sitePar S t)}
    {x : SiteMat S t} :
    x ∈ (commutantIn U X).carrier ↔
      x ∈ Algebra.Super.gradedCommutant (sitePar S t) U.carrier ∧ x ∈ X.carrier := Iff.rfl

section

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
  {t : Fin S.types} {U X : Algebra.Super.GradedStarSub (sitePar S t)}
  {Q QX : SiteMatrix ℂ S [t] [t]}

/-- The span of the graded commutant is the graded commutant subalgebra. -/
theorem span_gC_eq (U : Algebra.Super.GradedStarSub (sitePar S t)) :
    Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t) U.carrier) =
      Subalgebra.toSubmodule (Algebra.Super.gradedCommutantSub U).carrier :=
  Submodule.span_eq (Subalgebra.toSubmodule (Algebra.Super.gradedCommutantSub U).carrier)

/-- **The commutant inside a factor has an actual projection.** -/
theorem commutantIn_proj (hU : Algebra.Super.GradedSimple U) (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hQX : QX ∈ CActual C [t] [t])
    (hPX : ProjectsOnto QX (Subalgebra.toSubmodule X.carrier)) (hUX : U.carrier ≤ X.carrier) :
    ∃ Q' ∈ CActual C [t] [t], ProjectsOnto Q' (Subalgebra.toSubmodule (commutantIn U X).carrier) := by
  obtain ⟨c, hc, hmem, hproj⟩ := commutant_projection_avg C U hU hQ hP
  rw [span_gC_eq] at hproj
  refine ⟨c • avgOp Q * QX, CActual.mul_mem C hmem hQX, ?_⟩
  have pres : ∀ x ∈ Subalgebra.toSubmodule X.carrier, actOn (c • avgOp Q) x ∈
      Subalgebra.toSubmodule X.carrier := by
    intro x hx
    rw [actOn_smul_left]
    exact Submodule.smul_mem _ _ (avgOp_mem C hQ hP X hUX hx)
  have := projectsOnto_mul hproj hPX pres
  convert this using 1
  ext x
  exact Iff.rfl

end
/-- **The split of a factor**: `X` is spanned by the products `u v`, and `dim X = dim U · dim V`. -/
theorem split_facts {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {U X : Algebra.Super.GradedStarSub (sitePar S t)} {Q : SiteMatrix ℂ S [t] [t]}
    (hU : Algebra.Super.GradedSimple U) (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hUX : U.carrier ≤ X.carrier)
    (hn : 0 < S.spin t) :
    (∀ x ∈ X.carrier, x ∈ Submodule.span ℂ
        {y | ∃ u ∈ U.carrier, ∃ v ∈ (commutantIn U X).carrier, y = u * v}) ∧
      Module.finrank ℂ X.carrier =
        Module.finrank ℂ U.carrier * Module.finrank ℂ (commutantIn U X).carrier := by
  classical
  obtain ⟨k0, k1, b, pv, orth, hom, hsum, hv, hpv, horth, hspan⟩ := exists_basis_of_proj C U hQ hP
  set v : Fin k0 ⊕ Fin k1 → SiteMat S t := fun i => matOf (b i) with hv_def
  have a0 : Fin (S.spin t) := ⟨0, hn⟩
  set V := commutantIn U X with hV
  have avgEq : ∀ y, Algebra.Super.avgL (sitePar S t) v pv y = actOn (avgOp Q) y :=
    fun y => (actOn_avgOp b pv hom hsum y).symm
  have wmem : ∀ x ∈ X.carrier, ∀ j,
      Algebra.Super.avgL (sitePar S t) v pv ((v j)ᴴ * x) ∈ V.carrier := by
    intro x hx j
    refine ⟨Algebra.Super.avgL_mem U v pv hv hpv horth hspan _, ?_⟩
    rw [avgEq]
    exact avgOp_mem C hQ hP X hUX (X.carrier.mul_mem (X.star_mem _ (hUX (hv j))) hx)
  have hcard : Fintype.card (Fin k0 ⊕ Fin k1) ≠ 0 := by
    intro h0
    have hemp : IsEmpty (Fin k0 ⊕ Fin k1) := Fintype.card_eq_zero_iff.mp h0
    have h1 : (1 : SiteMat S t) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]; exact U.carrier.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    have := congrFun (congrFun h1 a0) a0
    simp at this
  set κ : ℂ := (Fintype.card (Fin k0 ⊕ Fin k1) : ℂ) / (Fintype.card (Fin (S.spin t)) : ℂ) ^ 2
    with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero (by exact_mod_cast hcard)
    (pow_ne_zero 2 (by rw [Fintype.card_fin]; exact_mod_cast hn.ne'))
  have recon : ∀ x, ∑ j, v j * Algebra.Super.avgL (sitePar S t) v pv ((v j)ᴴ * x) = κ • x :=
    fun x => Algebra.Super.avg_reconstruct U v pv hv hpv horth hspan hU a0 x
  -- the linear map `(w_j) ↦ ∑ v_j w_j`
  let Φ : (Fin k0 ⊕ Fin k1 → Subalgebra.toSubmodule V.carrier) →ₗ[ℂ] SiteMat S t :=
    { toFun := fun w => ∑ j, v j * (w j : SiteMat S t)
      map_add' := by intro w w'; simp [Matrix.mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c w; simp [Finset.smul_sum] }
  have Φinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    funext γ
    apply Subtype.ext
    exact Algebra.Super.eq_zero_of_sum_mul U v pv hv hpv horth hspan hU a0 (by exact_mod_cast hcard)
      (fun j => (w j : SiteMat S t)) (fun j => (w j).2.1) hw γ
  have Φrange : LinearMap.range Φ = Subalgebra.toSubmodule X.carrier := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      change ∑ j, v j * (w j : SiteMat S t) ∈ X.carrier
      exact X.carrier.sum_mem fun j _ => X.carrier.mul_mem (hUX (hv j)) (w j).2.2
    · intro x hx
      refine ⟨fun j => κ⁻¹ • ⟨_, wmem x hx j⟩, ?_⟩
      change ∑ j, v j * (κ⁻¹ • Algebra.Super.avgL (sitePar S t) v pv ((v j)ᴴ * x)) = x
      simp only [Matrix.mul_smul, ← Finset.smul_sum, recon, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : x = κ⁻¹ • (κ • x) := by rw [smul_smul, inv_mul_cancel₀ hκ0, one_smul]
    rw [hx', ← recon, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨v j, hv j, _, wmem x hx j, rfl⟩
  · have h1 : Module.finrank ℂ X.carrier = Module.finrank ℂ (LinearMap.range Φ) := by
      rw [Φrange, Subalgebra.finrank_toSubmodule]
    have h2 := LinearMap.finrank_range_of_inj Φinj
    have h3 : Module.finrank ℂ (Fin k0 ⊕ Fin k1 → Subalgebra.toSubmodule V.carrier) =
        Fintype.card (Fin k0 ⊕ Fin k1) * Module.finrank ℂ V.carrier := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Subalgebra.finrank_toSubmodule]
    have hind : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have := congrArg (fun M => ((v j)ᴴ * M).trace) hg
      simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
        Matrix.mul_zero, trace_zero] at this
      have horth' : ∀ i k, ((v i)ᴴ * v k).trace = if i = k then 1 else 0 := horth
      rw [Finset.sum_eq_single j, horth'] at this
      · simpa using this
      · intro i _ hi; rw [horth']; simp [Ne.symm hi]
      · simp
    have h4 : Module.finrank ℂ U.carrier = Fintype.card (Fin k0 ⊕ Fin k1) := by
      rw [← Subalgebra.finrank_toSubmodule, ← hspan, finrank_span_eq_card hind]
    rw [h1, h2, h3, h4]
/-- **The graded commutant of `U` inside a graded-simple `X` is graded-simple.** -/
theorem commutantIn_simple {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U X : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hX : Algebra.Super.GradedSimple X)
    (hU : Algebra.Super.GradedSimple U) (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hUX : U.carrier ≤ X.carrier)
    (hn : 0 < S.spin t) : Algebra.Super.GradedSimple (commutantIn U X) := by
  intro z hz hzc
  set V := commutantIn U X with hV
  set T := infSub (Algebra.Super.gradedCommutantSub V) V with hT
  have zT : z ∈ T.carrier := ⟨hzc, hz⟩
  have hUT : ∀ u ∈ U.carrier, u ∈ Algebra.Super.gradedCommutant (sitePar S t) T.carrier :=
    gC_symm (A := U) (B := T) fun y hy => (mem_commutantIn.mp hy.2).1
  have hVT : ∀ w ∈ V.carrier, w ∈ Algebra.Super.gradedCommutant (sitePar S t) T.carrier :=
    gC_symm (A := V) (B := T) fun y hy => hy.1
  have hXT : ∀ x ∈ X.carrier, x ∈ Algebra.Super.gradedCommutant (sitePar S t) T.carrier := by
    intro x hx
    have hspan := (split_facts C hU hQ hP hUX hn).1 x hx
    clear hx
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, w, hw, rfl⟩ := hy
      exact Algebra.Super.gC_mul (hUT u hu) (hVT w hw)
    | zero => simpa using Algebra.Super.gC_smul (S := T) Algebra.Super.gC_one 0
    | add a b _ _ ha hb => exact Algebra.Super.gC_add ha hb
    | smul c a _ ha => exact Algebra.Super.gC_smul ha c
  have hzX : z ∈ Algebra.Super.gradedCommutant (sitePar S t) X.carrier :=
    gC_symm (A := T) (B := X) hXT z zT
  exact hX z (mem_commutantIn.mp hz).2 hzX

end Structure

end SymPlGH.Evaluation.Odd.Overlap
