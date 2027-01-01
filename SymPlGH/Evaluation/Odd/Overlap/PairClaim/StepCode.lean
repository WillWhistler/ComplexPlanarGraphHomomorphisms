module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.StepSpan
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesFinal

/-!
# Lines of a factor from a code-controlled actual map

See Lemma 15.21.

Let `u_t` be line families on the sites of a word `w` with actual codes, `Ŵ_g` the block line
vectors on the doubled word and `rowV g`, `colV g` the tensors of the site lines and of their
adjoints. For an actual tensor `K` from `w` to a site `t`, the actual tensor

  `W = (K ⊗ 1_w) · interleaveᴴ · Δᴴ Δ : dbl w → [t] ++ w`

(`Δ` the copy of the block code, so `Δᴴ Δ = Σ_g |Ŵ_g⟩⟨Ŵ_g|`) sends `Ŵ_g` to a nonzero multiple of
`f_g = K(rowV g) ⊗ colV g` (`ctrlW_bW`); the `colV g` are pairwise orthogonal. Its range
projection `E` (Lemma 13.1) is actual and its range is spanned by the `f_g`. If `K` takes values in a
factor `X` of the site, `K(rowV g₀)` is a nonzero multiple of the unit, and the `K(rowV g)` span
`X`, then the matching decomposition of `E` (Lemma 15.21) has rank-one summands which are the line
projections of a line code of `X` (`hasLineCode_of_ctrl`): the summand through `1 ⊗ colV g₀` is the
unit line, the sum of the summands is an actual projection onto a subspace of `X` fixing the unit,
and the minimality of `X` makes it the projection onto `X`, the unit line being excluded because
the `K(rowV g)` would then all be multiples of the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix Moves
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open LabelledProd (bIdx GoodLines rowV colV bW bΔ nprod ilvE pairV)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj}

section Ctrl

variable (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t) (deg : ∀ t, Fin (d t) → ZMod 2)
  (w : List (Fin S.types)) {t : Fin S.types}

/-- **The code-controlled map** `(K ⊗ 1_w) · interleaveᴴ · Δᴴ Δ`. -/
def ctrlW (K : SiteMatrix ℂ S w [t]) : SiteMatrix ℂ S (dbl w) ([t] ++ w) :=
  siteKron K (1 : SiteMatrix ℂ S w w) * (interleave w : SiteMatrix ℂ S _ _)ᴴ *
    ((bΔ d u w)ᴴ * bΔ d u w)

/-- When every letter of `w` has good lines, the controlled word map of an actual `K` is actual. -/
theorem ctrlW_mem (hw : ∀ t' ∈ w, GoodLines d u C deg t') {K : SiteMatrix ℂ S w [t]}
    (hK : K ∈ CActual C w [t]) : ctrlW d u w K ∈ CActual C (dbl w) ([t] ++ w) :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.kron_mem C hK (CActual.one_mem C w))
    (CActual.adj_mem C (LabelledProd.interleave_mem' C w)))
    (CActual.mul_mem C (CActual.adj_mem C (LabelledProd.bΔ_mem d u C deg w hw))
      (LabelledProd.bΔ_mem d u C deg w hw))

/-- `Δᴴ Δ` is the projection onto the block code. -/
theorem bΔ_gram (hw : ∀ t' ∈ w, GoodLines d u C deg t') :
    (bΔ d u w)ᴴ * bΔ d u w = ∑ g, vecMulVec (bW d u w g) (star (bW d u w g)) := by
  classical
  rw [LabelledProd.bΔ_eq d u C deg w hw, conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single h]
  · rw [conjTranspose_vecMulVec, star_star, LabelledProd.vecMulVec_mul_vecMulVec',
      LabelledProd.dot_vkron, LabelledProd.bW_orth d u C deg w hw, LabelledProd.if_true_of' rfl,
      one_mul, one_smul]
  · intro g _ hgh
    rw [conjTranspose_vecMulVec, star_star, LabelledProd.vecMulVec_mul_vecMulVec',
      LabelledProd.dot_vkron, LabelledProd.bW_orth d u C deg w hw,
      LabelledProd.if_false_of' (Ne.symm hgh), zero_mul, zero_smul]
  · intro h'; exact absurd (Finset.mem_univ h) h'

/-- The coefficient of the controlled map at a code vector. -/
def ctrlC (g : bIdx d w) : ℂ := (nprod w)⁻¹ * Algebra.Super.sgn (ilvE d deg w g)

/-- When every letter has good lines, each controlled coefficient is nonzero. -/
theorem ctrlC_ne_zero (hw : ∀ t' ∈ w, GoodLines d u C deg t') (g : bIdx d w) :
    ctrlC d deg w g ≠ 0 := by
  refine mul_ne_zero (inv_ne_zero (LabelledProd.nprod_ne_zero w fun t' ht' => (hw t' ht').ne)) ?_
  unfold Algebra.Super.sgn; split_ifs <;> norm_num

/-- The image of a code vector. -/
def ctrlF (K : SiteMatrix ℂ S w [t]) (g : bIdx d w) : WordSiteIdx S ([t] ++ w) → ℂ :=
  LabelledProd.vkron (K *ᵥ rowV d u w g) (colV d u w g)

/-- When every letter has good lines, the controlled word map of `K` is the sum over blocks of the
    controlled coefficient times the outer product of the controlled output with the block vector. -/
theorem ctrlW_eq (hw : ∀ t' ∈ w, GoodLines d u C deg t') (K : SiteMatrix ℂ S w [t]) :
    ctrlW d u w K = ∑ g, ctrlC d deg w g • vecMulVec (ctrlF d u w K g) (star (bW d u w g)) := by
  rw [ctrlW, bΔ_gram d u deg w hw, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LabelledProd.mul_vecMulVec', ← mulVec_mulVec, LabelledProd.bW_eq_pairV d u deg C w hw,
    mulVec_smul, LabelledProd.interleave_adj_pairV d u deg C w hw, smul_smul, mulVec_smul,
    LabelledProd.siteKron_mulVec_vkron, one_mulVec, LabelledProd.vecMulVec_smul']
  rfl

/-- When every letter has good lines, the controlled word map applied to `v` is the sum of the
    controlled outputs weighted by the coefficients and the overlaps of `v` with the block vectors. -/
theorem ctrlW_mulVec (hw : ∀ t' ∈ w, GoodLines d u C deg t') (K : SiteMatrix ℂ S w [t])
    (v : WordSiteIdx S (dbl w) → ℂ) :
    ctrlW d u w K *ᵥ v = ∑ g, (ctrlC d deg w g * (star (bW d u w g) ⬝ᵥ v)) • ctrlF d u w K g := by
  rw [ctrlW_eq d u deg w hw, sum_mulVec]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- When every letter has good lines, the controlled word map sends the block vector of `h` to the
    controlled coefficient times the controlled output of `h`. -/
theorem ctrlW_bW (hw : ∀ t' ∈ w, GoodLines d u C deg t') (K : SiteMatrix ℂ S w [t]) (h : bIdx d w) :
    ctrlW d u w K *ᵥ bW d u w h = ctrlC d deg w h • ctrlF d u w K h := by
  classical
  rw [ctrlW_mulVec d u deg w hw, Finset.sum_eq_single h]
  · rw [LabelledProd.bW_orth d u C deg w hw, LabelledProd.if_true_of' rfl, mul_one]
  · intro g _ hgh
    rw [LabelledProd.bW_orth d u C deg w hw, LabelledProd.if_false_of' hgh, mul_zero, zero_smul]
  · intro h'; exact absurd (Finset.mem_univ h) h'

/-- Entry formula for the controlled output: `K` applied to the row vector, times the column
    vector. -/
theorem ctrlF_apply (K : SiteMatrix ℂ S w [t]) (g : bIdx d w) (x : SiteIdx S t)
    (y : WordSiteIdx S w) :
    ctrlF d u w K g ((x, y) : WordSiteIdx S (t :: w)) = (K *ᵥ rowV d u w g) (x, ()) * colV d u w g y :=
  rfl

end Ctrl

/-! ## The lines -/

section Lines

variable (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t) (deg : ∀ t, Fin (d t) → ZMod 2)

/-- When every letter has good lines, each column vector is nonzero. -/
theorem colV_ne_zero (w : List (Fin S.types)) (hw : ∀ t' ∈ w, GoodLines d u C deg t')
    (g : bIdx d w) : colV d u w g ≠ 0 := by
  intro h0
  have := colV_dot C d u deg w hw g g
  rw [h0, LabelledProd.if_true_of' rfl] at this
  simp only [star_zero, zero_dotProduct] at this
  exact LabelledProd.nprod_ne_zero w (fun t' ht' => (hw t' ht').ne) this.symm

/-- The site unit vector is nonzero when the spin space is nonempty. -/
theorem unitX_ne_zero {t : Fin S.types} (hn : Nonempty (Fin (S.spin t))) : unitX t ≠ 0 := by
  obtain ⟨a⟩ := hn
  intro h0
  have := congrFun h0 (a, a)
  simp [unitX] at this

/-- The vectorised identity is the site unit vector. -/
theorem vecOf_one_apply {t : Fin S.types} (x : SiteIdx S t) :
    vecOf (1 : SiteMat S t) (x, ()) = unitX t x := by
  simp [vecOf, unitX, Matrix.one_apply]

/-- **A line code from a code-controlled actual map** (Lemma 15.21). -/
theorem hasLineCode_of_ctrl (F : ∀ t, SiteFactorization C t) {t : Fin S.types} (i : Fin (F t).m)
    (hn : Nonempty (Fin (S.spin t))) (w : List (Fin S.types))
    (hw : ∀ t' ∈ w, GoodLines d u C deg t') {K : SiteMatrix ℂ S w [t]}
    (hKmem : K ∈ CActual C w [t])
    (hK : ∀ v, ∃ x ∈ ((F t).factor i).carrier, K *ᵥ v = vecOf x)
    {g0 : bIdx d w} {κ : ℂ} (hκ : κ ≠ 0) (h0 : K *ᵥ rowV d u w g0 = κ • vecOf (1 : SiteMat S t))
    (hspan : ∀ x ∈ ((F t).factor i).carrier,
      vecOf x ∈ Submodule.span ℂ (Set.range fun g => K *ᵥ rowV d u w g)) :
    HasLineCode C t ((F t).factor i) := by
  classical
  set W := ctrlW d u w K with hWdef
  have hWmem : W ∈ CActual C (dbl w) ([t] ++ w) := ctrlW_mem d u deg w hw hKmem
  set f := ctrlF d u w K with hfdef
  have hx0 : unitX t ≠ 0 := unitX_ne_zero hn
  have hy0 : colV d u w g0 ≠ 0 := colV_ne_zero d u deg w hw g0
  -- the image of the unit code vector
  have hf0 : ∀ (x : SiteIdx S t) (y : WordSiteIdx S w),
      f g0 ((x, y) : WordSiteIdx S (t :: w)) = κ * (unitX t x * colV d u w g0 y) := by
    intro x y
    rw [hfdef, ctrlF_apply, h0, Pi.smul_apply, smul_eq_mul, vecOf_one_apply, mul_assoc]
  have hf0ne : f g0 ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx0
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hy0
    have := hf0 a y
    rw [h] at this
    exact mul_ne_zero hκ (mul_ne_zero ha hy) this.symm
  have hWne : W ≠ 0 := by
    intro h
    have e := ctrlW_bW d u deg w hw K g0
    rw [← hWdef, h, zero_mulVec] at e
    exact hf0ne (smul_eq_zero.1 e.symm |>.resolve_left (ctrlC_ne_zero d u deg w hw g0))
  obtain ⟨c, E, hc, hWW, hEmem, hEE, hEh, hEW⟩ := exists_rangeProj C hWmem hWne
  -- the images of the code vectors lie in the range
  have hEf : ∀ g, E *ᵥ f g = f g := by
    intro g
    have e := congrArg (fun M => M *ᵥ bW d u w g) hEW
    rw [← mulVec_mulVec, hWdef, ctrlW_bW d u deg w hw K g, mulVec_smul] at e
    exact smul_right_injective _ (ctrlC_ne_zero d u deg w hw g) e
  -- every vector of the range is a combination of the images
  have hEspan : ∀ v, ∃ β : bIdx d w → ℂ, E *ᵥ v = ∑ g, β g • f g := by
    intro v
    have hE : E = c⁻¹ • (W * Wᴴ) := by rw [hWW, smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine ⟨fun g => c⁻¹ * (ctrlC d deg w g * (star (bW d u w g) ⬝ᵥ (Wᴴ *ᵥ v))), ?_⟩
    rw [hE, smul_mulVec, ← mulVec_mulVec, hWdef, ctrlW_mulVec d u deg w hw K, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul]
  -- the coordinates of a site and a word
  obtain ⟨E2, hE2⟩ : ∃ E2 : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ,
      E2 = E := ⟨E, rfl⟩
  have hE2mem : E2 ∈ CActual C (t :: w) (t :: w) := by rw [hE2]; exact hEmem
  have hE2E : E2 * E2 = E2 := by rw [hE2]; exact hEE
  have hE2h : E2ᴴ = E2 := by rw [hE2]; exact hEh
  have hfix : E2 *ᵥ (fun b : SiteIdx S t × WordSiteIdx S w => unitX t b.1 * colV d u w g0 b.2) =
      fun b => unitX t b.1 * colV d u w g0 b.2 := by
    have e : (fun b : SiteIdx S t × WordSiteIdx S w => unitX t b.1 * colV d u w g0 b.2) =
        κ⁻¹ • f g0 := by
      funext ⟨x, y⟩
      rw [Pi.smul_apply, smul_eq_mul, hf0 x y, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [e, hE2, mulVec_smul, hEf]
  have hpx : ∀ x, unitX t x ≠ 0 → siteParity S x = 0 := by
    intro x hx
    simp only [unitX, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
    simp only [siteParity, hx]
    generalize S.parity t x.2.val = a
    have : ∀ b : ZMod 2, b + b = 0 := by decide
    exact this a
  obtain ⟨hpar, SQ, PQ, hsum⟩ := actual_summands hE2mem hE2E hE2h hx0 hy0 hpx hfix
  -- only the unit code vector reaches the unit line of the word leg
  have hkill : ((1 - Matching.lineProj (unitX t)) ⊗ₖ Matching.lineProj (colV d u w g0)) * E2 = 0 := by
    apply Matching.eq_of_mulVec
    intro v
    rw [← mulVec_mulVec, zero_mulVec]
    obtain ⟨β, hβ⟩ := hEspan v
    rw [hE2, hβ]
    apply Matching.kill_of_contract hx0
    refine ⟨β g0 * κ * nprod w, fun x => ?_⟩
    have e : ∀ y : WordSiteIdx S w, (∑ g, β g • f g) ((x, y) : WordSiteIdx S (t :: w)) =
        ∑ g, β g * (K *ᵥ rowV d u w g) (x, ()) * colV d u w g y := by
      intro y
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hfdef, ctrlF_apply, mul_assoc]
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ g, ∑ y, star (colV d u w g0 y) * (β g * (K *ᵥ rowV d u w g) (x, ()) * colV d u w g y) =
        β g * (K *ᵥ rowV d u w g) (x, ()) * (star (colV d u w g0) ⬝ᵥ colV d u w g) := by
      intro g
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.star_apply]; ring
    simp only [e2, colV_dot C d u deg w hw]
    rw [Finset.sum_eq_single g0]
    · rw [LabelledProd.if_true_of' rfl, h0, Pi.smul_apply, smul_eq_mul, vecOf_one_apply]; ring
    · intro g _ hg
      rw [LabelledProd.if_false_of' (Ne.symm hg), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ g0) h'
  obtain ⟨Q0', hQ0'S, hQ0'ne, -, hP0⟩ := Matching.base_line hsum hx0 hy0 hfix hkill
  obtain ⟨hrank, hpsum_mem⟩ := stage_traces (L := L) hE2mem hE2E hE2h hsum hQ0'S hQ0'ne hP0 hx0
  -- the summands lie in the factor
  obtain ⟨Q, hQmem, hQ⟩ := (F t).proj i
  have hQK : ∀ v, Q *ᵥ (K *ᵥ v) = K *ᵥ v := by
    intro v
    obtain ⟨x, hx, e⟩ := hK v
    rw [e]
    have h1 := actOn_eq_matOf Q x
    rw [hQ.2.2.2 x hx] at h1
    have h2 := congrArg vecOf h1
    rw [vecOf_matOf] at h2
    exact h2.symm
  have hleftE : (ofSite Q ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)) * E2 = E2 := by
    apply Matching.eq_of_mulVec
    intro v
    rw [← mulVec_mulVec, ← siteKron_eq_kron, hE2]
    obtain ⟨β, hβ⟩ := hEspan v
    rw [hβ, mulVec_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mulVec_smul, hfdef, ctrlF, LabelledProd.siteKron_mulVec_vkron, one_mulVec, hQK]
  have D : LineData E2 SQ PQ (unitX t) (ofSite Q) (parX t) :=
    ⟨hsum, ⟨Q0', hQ0'S, hQ0'ne, hP0⟩, hrank, Matching.psum_left hsum hleftE,
      Matching.psum_fix hsum hx0 hQ0'S hQ0'ne hP0,
      fun Q' hQ' h1 => Matching.comm_summand hsum (parX_comm hpar) hQ' h1⟩
  have hQP : Q * toSite (Matching.psum SQ PQ) = toSite (Matching.psum SQ PQ) := by
    rw [← toSite_ofSite Q, ← toSite_mul, D.left]
  have hact : ∀ (x : SiteMat S t) (a : SiteIdx S t),
      actOn (toSite (Matching.psum SQ PQ)) x a.1 a.2 = (Matching.psum SQ PQ *ᵥ fun c => x c.1 c.2) a :=
    fun x a => actOn_toSite_mulVec _ x a
  have hone : (fun c : SiteIdx S t => (1 : SiteMat S t) c.1 c.2) = unitX t := by
    funext c; simp [unitX, Matrix.one_apply]
  rcases (F t).minimal i (toSite (Matching.psum SQ PQ)) hpsum_mem
      (by rw [← toSite_mul, Matching.psum_idem D.summ])
      (by rw [← toSite_conjTranspose, Matching.psum_herm D.summ])
      (fun x => by rw [← hQP, actOn_mul']; exact hQ.2.2.1 _)
      (by
        ext a b
        have := hact 1 (a, b)
        rw [hone, D.fix] at this
        rw [this]; simp [unitX, Matrix.one_apply]) with hunit | hid
  · -- the unit line: every `K(rowV g)` would be a multiple of the unit
    exfalso
    have hunitv : ∀ v, ∃ μ : ℂ, Matching.psum SQ PQ *ᵥ v = μ • unitX t := by
      intro v
      obtain ⟨c', hc'⟩ := hunit (matV v)
      refine ⟨c', funext fun a => ?_⟩
      have := hact (matV v) a
      rw [hc'] at this
      change _ = (Matching.psum SQ PQ *ᵥ v) a at this
      rw [← this]
      simp [unitX, Matrix.one_apply]
    have hKone : ∀ g, K *ᵥ rowV d u w g ∈ Submodule.span ℂ {vecOf (1 : SiteMat S t)} := by
      intro g
      obtain ⟨g', hg'⟩ := Matching.only_base D.summ hx0 hQ0'S hP0 hunitv (f g)
      rw [hE2, hEf] at hg'
      obtain ⟨y, hy⟩ := Function.ne_iff.1 (colV_ne_zero d u deg w hw g)
      refine Submodule.mem_span_singleton.2 ⟨g' y / colV d u w g y, ?_⟩
      funext ⟨x, ⟨⟩⟩
      have := congrFun hg' (x, y)
      rw [hfdef, ctrlF_apply] at this
      rw [Pi.smul_apply, smul_eq_mul, vecOf_one_apply, div_mul_eq_mul_div, div_eq_iff hy, this]
      ring
    have hle : Submodule.span ℂ (Set.range fun g => K *ᵥ rowV d u w g) ≤
        Submodule.span ℂ {vecOf (1 : SiteMat S t)} :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hKone)
    have hsc : Subalgebra.toSubmodule ((F t).factor i).carrier ≤
        Submodule.span ℂ {(1 : SiteMat S t)} := by
      intro x hx
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle (hspan x hx))
      have : x = a • 1 := by
        apply LabelledProd.vecOf_injective
        rw [LabelledProd.vecOf_smul]; exact ha.symm
      rw [this]
      exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
    have h1ne : (1 : SiteMat S t) ≠ 0 := by
      obtain ⟨a⟩ := hn
      intro h0
      have := congrFun (congrFun h0 a) a
      simp at this
    have hfr := Submodule.finrank_mono hsc
    rw [finrank_span_singleton h1ne] at hfr
    have hnt := (F t).nontrivial i
    have e : Module.finrank ℂ ((F t).factor i).carrier =
        Module.finrank ℂ (Subalgebra.toSubmodule ((F t).factor i).carrier) := rfl
    omega
  · -- the whole factor: lines
    refine hasLineCode_of_lines _ hE2mem hE2E D hx0 (fun v hv => ?_) (fun x hx => ?_)
    · have e : actOn (toSite (Matching.psum SQ PQ)) (matV v) = matV v := by
        ext a b
        have := hact (matV v) (a, b)
        rw [show (fun c : SiteIdx S t => matV v c.1 c.2) = v from rfl, hv] at this
        exact this
      rw [← e, ← hQP, actOn_mul']
      exact hQ.2.2.1 _
    · funext c
      have := hact x c
      rw [hid x hx] at this
      exact this.symm

end Lines

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
