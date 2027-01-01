module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.BlockAlgebraic
public import SymPlGH.Evaluation.Parity.EvenField
public import SymPlGH.Algebra.Super.Blocks

/-!
# Several blocks give a resolution: actual unital ranges of unresolved sites are graded-simple

Lemma 15.21, Step 2 (a resolution, read over an overfield).

The block units `z_d` of an actual unital range `U` are algebraic (`blockUnits_algebraic`) and their
transported COPY tensor is actual (`blockSpider_actual`). In a number field `L'` holding their
entries (`exists_commonConjugateField`) they form a resolution of the site for the
collection read in `L'` (`isResolution_of_blocks`); geometric unresolvedness then bounds their number
by one (`blocks_le_one`), so `U` is graded-simple (`gradedSimple_of_unresolved`).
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

/-- The complex reading of site tensors is injective. -/
theorem cread_injective {E : ExactFieldPresentation} {X Y : List (Fin S.types)}
    {f g : SiteTensor E S X Y} (h : cread f = cread g) : f = g := by
  ext y x
  exact E.complexEmbedding.injective (congrFun (congrFun h y) x)

/-- Reading an endomorphism as a two-site vector is injective. -/
theorem ofEnd_injective {t : Fin S.types} {m m' : SiteMat S t} (h : ofEnd m = ofEnd m') : m = m' := by
  rw [← toEnd_ofEnd m, ← toEnd_ofEnd m', h]

/-- The site product of the vectors of two endomorphisms is the vector of their product. -/
theorem ofEnd_mul {t : Fin S.types} (m m' : SiteMat S t) :
    mulW (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (ofEnd m) (ofEnd m')) = ofEnd (m * m') := by
  have := toEnd_siteProd (ofEnd m) (ofEnd m')
  rw [toEnd_ofEnd, toEnd_ofEnd] at this
  rw [← this, ofEnd_toEnd]; rfl

/-- Reading endomorphisms as vectors is additive. -/
theorem ofEnd_sum {t : Fin S.types} {ι : Type} (s : Finset ι) (m : ι → SiteMat S t) :
    ∑ i ∈ s, ofEnd (m i) = ofEnd (∑ i ∈ s, m i) := by
  ext y u; simp [ofEnd, Matrix.sum_apply]

/-- The vector of the zero endomorphism is zero. -/
theorem ofEnd_zero {t : Fin S.types} : ofEnd (0 : SiteMat S t) = 0 := by
  ext y u; simp [ofEnd]

/-- The vector of the identity is the site unit. -/
theorem ofEnd_one {t : Fin S.types} : ofEnd (1 : SiteMat S t) = siteUnit t := by
  rw [← toEnd_unit t, ofEnd_toEnd]

/-- The transported COPY tensor of a nonzero family of block units is nonzero. -/
theorem blockSpider_ne {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)} {r : ℕ}
    {z : Fin r → SiteMat S t} (hz : IsBlocks U z) (hr : 0 < r) : blockSpider z ≠ 0 := by
  classical
  have d0 : Fin r := ⟨0, hr⟩
  intro h
  have key : mulW (B := WordSiteIdx S [t]) (blockSpider z) (ofEnd (z d0)) =
      (blockRank z d0 : ℂ) • siteKron (ofEnd (z d0)) (ofEnd (z d0)) := by
    unfold blockSpider
    have hsum : mulW (B := WordSiteIdx S [t]) (∑ d, mulW (B := WordSiteIdx S [])
        (siteKron (ofEnd (z d)) (ofEnd (z d))) (ofEnd (z d))ᴴ) (ofEnd (z d0)) =
        ∑ d, mulW (B := Unit) (mulW (B := Unit) (siteKron (ofEnd (z d)) (ofEnd (z d)))
          (mulW (B := WordSiteIdx S [t]) (ofEnd (z d))ᴴ (ofEnd (z d0)))) (1 : Matrix Unit Unit ℂ) := by
      unfold mulW; simp [Matrix.sum_mul, Matrix.mul_assoc]
    have sc : ∀ {A : Type} (k : Matrix A Unit ℂ) (N : Matrix Unit Unit ℂ),
        mulW (B := Unit) (mulW (B := Unit) k N) (1 : Matrix Unit Unit ℂ) = N () () • k := by
      intro A k N; ext a u; cases u; simp [mulW, Matrix.mul_apply, mul_comm]
    rw [hsum, Finset.sum_eq_single d0]
    · rw [sc, inner_toEnd, toEnd_ofEnd, hz.herm, hz.idem, hz.trace_eq]
    · intro d _ hd
      rw [sc, inner_toEnd, toEnd_ofEnd, toEnd_ofEnd, hz.herm, hz.orth d d0 hd,
        trace_zero, zero_smul]
    · simp
  rw [h] at key
  have h0 : siteKron (ofEnd (z d0)) (ofEnd (z d0)) = 0 := by
    have hρ : (blockRank z d0 : ℂ) ≠ 0 := by exact_mod_cast (hz.rank_pos d0).ne'
    have := key.symm
    unfold mulW at this
    rw [Matrix.zero_mul, smul_eq_zero, or_iff_right hρ] at this
    exact this
  obtain ⟨a, b, hab⟩ : ∃ a b, z d0 a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz.ne d0 (Matrix.ext hc)
  have := congrFun (congrFun h0 ((a, b), ((a, b), ()))) ()
  simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, ofEnd] at this
  exact hab this
/-- The complex reading is additive. -/
theorem cread_sum {E : ExactFieldPresentation} {X Y : List (Fin S.types)} {ι : Type} (s : Finset ι)
    (f : ι → SiteTensor E S X Y) : cread (∑ i ∈ s, f i) = ∑ i ∈ s, cread (f i) := by
  ext y x; simp [cread, Matrix.sum_apply]

/-- **Several actual blocks contradict geometric unresolvedness**: the block units, read in a
number field holding their entries, form a resolution of the site. -/
theorem blocks_le_one {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (hunres : GeometricallyUnresolved C t)
    {U : Algebra.Super.GradedStarSub (sitePar S t)} {r : ℕ} {z : Fin r → SiteMat S t}
    (hz : IsBlocks U z) (alg : ∀ d a b, IsAlgebraic ℚ (z d a b))
    (hsp : blockSpider z ∈ CActual C [t] [t, t]) : r ≤ 1 := by
  classical
  by_contra hr
  push Not at hr
  obtain ⟨E, ι₁, -, w, conj', h1, -, hw, hconj⟩ :=
    Parity.exists_commonConjugateField L L (A := Fin r × Fin (S.spin t) × Fin (S.spin t))
      (fun p => z p.1 p.2.1 p.2.2) (fun p => alg _ _ _)
  let ι : L.K →+* E.K := ι₁.toRingHom
  have hemb : ∀ x, E.complexEmbedding (ι x) = L.complexEmbedding x := h1
  have hconj' : ∀ x, E.complexEmbedding (conj' x) = starRingEnd ℂ (E.complexEmbedding x) :=
    fun x => hconj x
  have hι : ∀ x, ι (conj x) = conj' (ι x) := fun x =>
    E.complexEmbedding.injective (by rw [hconj', hemb, hemb, C.conj_embedding])
  have unres := hunres E ι conj' hι hconj' hemb
  set C' := C.map ι conj' hι hconj' with hC'
  let rE : Fin r → SiteTensor E S [] [t] := fun d => Matrix.of fun y _ => w (d, y.1.1, y.1.2)
  have hrE : ∀ d, cread (rE d) = ofEnd (z d) := by
    intro d; ext y u; simp [cread, rE, ofEnd, hw]
  have creadZero : cread (0 : SiteTensor E S [] [t]) = 0 := by ext y u; simp [cread]
  have res : IsResolution C' t r rE := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d h
      apply hz.ne d
      apply ofEnd_injective
      rw [← hrE d, h, creadZero, ofEnd_zero]
    · intro d
      apply cread_injective
      unfold mulT
      rw [cread_mul, cread_siteMul, cread_siteKron, hrE]
      exact (ofEnd_mul _ _).trans (by rw [hz.idem])
    · intro d e hde
      apply cread_injective
      unfold mulT
      rw [cread_mul, cread_siteMul, cread_siteKron, hrE, hrE, creadZero]
      exact (ofEnd_mul _ _).trans (by rw [hz.orth d e hde, ofEnd_zero])
    · apply cread_injective
      rw [cread_sum, cread_siteUnit]
      simp only [hrE]
      rw [ofEnd_sum, hz.sum, ofEnd_one]
    · intro d a b
      apply E.complexEmbedding.injective
      rw [hconj']
      simp only [rE, Matrix.of_apply, hw]
      have := congrFun (congrFun (hz.herm d) a) b
      rw [conjTranspose_apply] at this
      rw [← this]; rfl
    · intro d
      apply ActualCollection.even_of_entry
      rintro ⟨⟨a, b⟩, u⟩ v
      cases u; cases v
      apply E.complexEmbedding.injective
      simp only [map_mul, cread_sgn, rE, Matrix.of_apply, hw]
      simp only [wordParity, siteParity, add_zero, sgn, ite_true, mul_one]
      have ev := congrFun (congrFun (hz.even d) a) b
      simp only [Algebra.Super.gradingOp, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Algebra.Super.sgn, sitePar] at ev
      have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases two (S.parity t a.val) with ha | ha <;> rcases two (S.parity t b.val) with hb | hb <;>
        simp only [ha, hb, ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false,
          show (1 + 1 : ZMod 2) = 0 by decide, add_zero, zero_add] at ev ⊢
      · ring
      · linear_combination ev
      · linear_combination -ev
      · ring
    · obtain ⟨f, hf, a, ha, hfeq⟩ := hsp
      set spE := ∑ d, mulT (B := Unit) (siteKron (rE d) (rE d)) (siteAdj conj' (rE d)) with hspE
      have hcs : cread spE = blockSpider z := by
        rw [hspE, cread_sum, blockSpider]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold mulT
        rw [cread_mul, cread_siteKron, cread_siteAdj C', hrE]
        rfl
      obtain ⟨y0, x0, hyx⟩ : ∃ y x, cread f y x ≠ 0 := by
        by_contra hc
        push Not at hc
        apply blockSpider_ne hz (by omega)
        rw [hfeq]
        ext y x; simp [hc y x]
      have hfι : f.map ι y0 x0 ≠ 0 := by
        intro h0
        apply hyx
        have := congrArg E.complexEmbedding h0
        rw [Matrix.map_apply, hemb, map_zero] at this
        exact this
      set c' := spE y0 x0 / f.map ι y0 x0 with hc'
      have hc'emb : E.complexEmbedding c' = a := by
        rw [hc', map_div₀]
        have e1 : E.complexEmbedding (spE y0 x0) = blockSpider z y0 x0 := by
          rw [← hcs]; rfl
        have e2 : E.complexEmbedding (f.map ι y0 x0) = cread f y0 x0 := by
          rw [Matrix.map_apply, hemb]; rfl
        rw [e1, e2, hfeq, Matrix.smul_apply, smul_eq_mul]
        field_simp
      have hc'0 : c' ≠ 0 := by
        intro h0; apply ha; rw [← hc'emb, h0, map_zero]
      have hspE : spE = c' • f.map ι := by
        apply cread_injective
        rw [hcs, hfeq, cread_smul]
        congr 1
        · exact hc'emb.symm
        · ext y x; simp [cread, hemb]
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, hspE]
      exact ⟨c', hc'0, f, hf, rfl⟩
  have := unres r rE res
  omega
/-- **The range of an actual unital projection of a geometrically unresolved site is graded-simple**
(for Lemma 15.21). -/
theorem gradedSimple_of_unresolved {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (hunres : GeometricallyUnresolved C t)
    (U : Algebra.Super.GradedStarSub (sitePar S t)) {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : Q ∈ CActual C [t] [t]) (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) :
    Algebra.Super.GradedSimple U := by
  classical
  obtain ⟨r, z, hprops, horth, hsum, hspan⟩ := Algebra.Super.gradedBlocks (sitePar S t) U
  have hz : IsBlocks U z :=
    { mem := fun d => (hprops d).1
      ne := fun d => (hprops d).2.1
      idem := fun d => (hprops d).2.2.1
      herm := fun d => (hprops d).2.2.2.1
      even := fun d => (hprops d).2.2.2.2.1
      central := fun d => (hprops d).2.2.2.2.2
      orth := horth
      sum := hsum
      span := hspan }
  have hr : r ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (blocks_le_one C hunres hz (blockUnits_algebraic C hQ hP hz)
      (blockSpider_actual C hQ hP hz (by omega))) (by omega)
  intro w hw hwc
  obtain ⟨c, rfl⟩ := hspan w hw hwc
  rcases Nat.lt_or_ge r 1 with h0 | h1
  · have : r = 0 := by omega
    subst this
    exact ⟨0, by simp⟩
  · have : r = 1 := by omega
    subst this
    refine ⟨c 0, ?_⟩
    have h1 : z 0 = 1 := by rw [← hsum]; simp
    simp [h1]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
