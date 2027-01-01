module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesCode
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Transport

/-!
# (Lemma 15.21): a factor with lines

See Lemma 15.21.

When the summands of the split flattening have rank one and their sum is the projection onto the
factor, the adjoints of the line vectors are a line code of the factor (`hasLineCode_of_lines`): they lie
in the factor, are pairwise trace orthogonal, span it, contain the unit, are homogeneous, have
algebraic entries, and their code projection is the range projection of the bent coefficients
(`code_actual`).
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
open Algebra.Super (dens ntr)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj}

/-- The site matrix of a vector of coordinates. -/
def matV {t : Fin S.types} (v : SiteIdx S t → ℂ) : SiteMat S t := Matrix.of fun a b => v (a, b)

/-- The trace pairing of the matrices of `v` and `v'` is the overlap of `v'` with `v`. -/
theorem trace_matV {t : Fin S.types} (v v' : SiteIdx S t → ℂ) :
    trace (((matV v)ᴴ)ᴴ * (matV v')ᴴ) = star v' ⬝ᵥ v := by
  rw [conjTranspose_conjTranspose]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, matV, Matrix.of_apply, dotProduct,
    Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The matrix of a nonzero vector is nonzero. -/
theorem matV_ne_zero {t : Fin S.types} {v : SiteIdx S t → ℂ} (hv : v ≠ 0) : (matV v)ᴴ ≠ 0 := by
  intro h0
  rw [conjTranspose_eq_zero] at h0
  apply hv; funext c
  have := congrFun (congrFun h0 c.1) c.2
  simpa [matV] using this

/-- The matrix of the unit vector is the identity. -/
theorem matV_unitX (t : Fin S.types) : matV (unitX t) = 1 := by
  ext a b; simp [matV, unitX, Matrix.one_apply]

/-- The entry of the line vector of the adjoint matrix of `v` at `y` is `star (v (trC y.1)) * v
    y.2.1`. -/
theorem lineVec_conjMat {t : Fin S.types} (v : SiteIdx S t → ℂ) (y : WordSiteIdx S [t, t]) :
    Structure.lineVec (matV v)ᴴ y = star (v (trC y.1)) * v y.2.1 := by
  simp [Structure.lineVec, matV, conjTranspose_apply, trC]

/-- The entry of the bent line of the line projection of `v` at `y` is `(v* v)⁻¹ * (v y.2.1 * star
    (v (trC y.1)))`. -/
theorem bentLine_lineProj {t : Fin S.types} (v : SiteIdx S t → ℂ) (y : WordSiteIdx S [t, t]) :
    bentLine (Matching.lineProj v) y = (star v ⬝ᵥ v)⁻¹ * (v y.2.1 * star (v (trC y.1))) := by
  simp [bentLine, Matching.lineProj, vecMulVec_apply]

/-- The squared norm `v* v` is real. -/
theorem star_dot_self_real {Z : Type} [Fintype Z] (v : Z → ℂ) : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]

/-- **The code entry of one line.** -/
theorem code_term {t : Fin S.types} {v : SiteIdx S t → ℂ} (y z : WordSiteIdx S [t, t]) :
    Structure.lineVec (matV v)ᴴ y * star (Structure.lineVec (matV v)ᴴ z) /
        trace (((matV v)ᴴ)ᴴ * (matV v)ᴴ) ^ 2 =
      bentLine (Matching.lineProj v) y * star (bentLine (Matching.lineProj v) z) := by
  rw [lineVec_conjMat, lineVec_conjMat, bentLine_lineProj, bentLine_lineProj, trace_matV]
  set sv := star v ⬝ᵥ v
  have hs : star sv = sv := star_dot_self_real v
  simp only [star_mul', star_inv₀, hs, star_star]
  by_cases h0 : sv = 0
  · simp [h0]
  · field_simp

/-- **The line code of a factor** (Lemma 15.21). -/
theorem hasLineCode_of_lines {t : Fin S.types} {w : List (Fin S.types)}
    (A : Algebra.Super.GradedStarSub (sitePar S t))
    {E : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ}
    (hEmem : E ∈ CActual C (t :: w) (t :: w)) (hEE : E * E = E)
    {SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)}
    {PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S t) (SiteIdx S t) ℂ}
    {A' : Matrix (SiteIdx S t) (SiteIdx S t) ℂ} (D : LineData E SQ PQ (unitX t) A' (parX t))
    (hx0 : unitX t ≠ 0)
    (hrange : ∀ v, Matching.psum SQ PQ *ᵥ v = v → matV v ∈ A.carrier)
    (hfixA : ∀ x ∈ A.carrier, Matching.psum SQ PQ *ᵥ (fun c => x c.1 c.2) = fun c => x c.1 c.2) :
    HasLineCode C t A := by
  classical
  obtain ⟨Q0, hQ0S, hQ0ne, hP0⟩ := D.base
  have hP0ne : PQ Q0 ≠ 0 := by
    rw [hP0]; intro h0
    have := Matching.lineProj_mulVec_self hx0
    rw [h0, zero_mulVec] at this; exact hx0 this.symm
  set G := Matching.good SQ PQ
  have hQ0G : Q0 ∈ G := Matching.mem_good.2 ⟨hQ0S, hQ0ne, hP0ne⟩
  set e := G.equivFin
  set v : Fin G.card → SiteIdx S t → ℂ := fun a => Matching.lineVec PQ Q0 (unitX t) (e.symm a)
  have hG : ∀ a, (e.symm a : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) ∈ SQ ∧ (e.symm a : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) ≠ 0 ∧ PQ (e.symm a) ≠ 0 :=
    fun a => Matching.mem_good.1 (e.symm a).2
  have htr : ∀ a, (PQ (e.symm a)).trace = 1 := fun a => D.rank _ (hG a).1 (hG a).2.1 (hG a).2.2
  have hvne : ∀ a, v a ≠ 0 := fun a => Matching.lineVec_ne_zero hx0 (htr a)
  have hvfix : ∀ a, PQ (e.symm a) *ᵥ v a = v a := fun a => Matching.lineVec_fix D.summ hx0 hP0 (hG a).1
  have hpsv : ∀ a, Matching.psum SQ PQ *ᵥ v a = v a := by
    intro a
    rw [← hvfix a, mulVec_mulVec, Matching.psum_mul_summand D.summ (hG a).1 (hG a).2.1]
  have hEalg : ∀ y x, IsAlgebraic ℚ (E y x) := by
    by_cases h0 : E = 0
    · intro y x; rw [h0]; exact isAlgebraic_zero
    · exact CActual.algebraic_of_idem C hEmem hEE h0
  have hx0alg : ∀ c, IsAlgebraic ℚ (unitX t c) := by
    intro c; unfold unitX; split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  refine ⟨G.card, fun a => (matV (v a))ᴴ, fun a => A.star_mem _ (hrange _ (hpsv a)),
    fun a => matV_ne_zero (hvne a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- orthogonality
    intro a b hab
    rw [trace_matV]
    exact Matching.lineVec_orth D.summ hx0 hP0 (hG b).1 (hG a).1
      (fun h => hab (e.symm.injective (Subtype.ext h)).symm)
  · -- the span
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact A.star_mem _ (hrange _ (hpsv a))
    · intro x hx
      have hxs : xᴴ ∈ A.carrier := A.star_mem x hx
      have key := hfixA _ hxs
      rw [Matching.psum_eq_lines D.summ hx0 hP0 D.rank, sum_mulVec] at key
      set u : SiteIdx S t → ℂ := fun c => xᴴ c.1 c.2
      have hsum : u = ∑ a, ((star (v a) ⬝ᵥ v a)⁻¹ * (star (v a) ⬝ᵥ u)) • v a := by
        conv_lhs => rw [← key]
        simp only [Matching.lineProj_mulVec]
        rw [← Finset.sum_coe_sort G, ← e.symm.sum_comp]
      have hx' : x = ∑ a, star ((star (v a) ⬝ᵥ v a)⁻¹ * (star (v a) ⬝ᵥ u)) • (matV (v a))ᴴ := by
        ext i j
        have := congrFun hsum (j, i)
        simp only [u, conjTranspose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        have e2 : x i j = star (star (x i j)) := (star_star _).symm
        rw [e2, this, star_sum]
        simp only [Matrix.sum_apply, Matrix.smul_apply, conjTranspose_apply, matV, Matrix.of_apply,
          smul_eq_mul, star_mul']
        rfl
      rw [hx']
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · -- the unit
    refine ⟨e ⟨Q0, hQ0G⟩, ?_⟩
    simp only [v, Equiv.symm_apply_apply]
    have : Matching.lineVec PQ Q0 (unitX t) Q0 = unitX t := by simp [Matching.lineVec]
    rw [this, matV_unitX, conjTranspose_one]
  · -- homogeneity
    intro a
    obtain ⟨ev, hev⟩ := Matching.lineVec_hom (PQ := PQ) (pX := siteParity S) (Q0 := Q0)
      (x0 := unitX t) (fun c hc => by
        simp only [unitX, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hc
        simp only [siteParity, hc]
        generalize S.parity t c.2.val = q
        have : ∀ r : ZMod 2, r + r = 0 := by decide
        exact this q) (Q := e.symm a) (D.par _ (hG a).1 (hG a).2.1)
    refine ⟨ev, fun i j hij => ?_⟩
    have h1 : v a (j, i) ≠ 0 := by
      intro h0; apply hij; simp [matV, conjTranspose_apply, h0]
    have := hev (j, i) h1
    simp only [siteParity] at this
    simp only [sitePar]
    rw [← this, add_comm]
  · -- algebraic entries
    intro a i j
    simp only [matV, conjTranspose_apply, Matrix.of_apply]
    exact Algebra.Super.GoodField.isAlgebraic_star
      (Matching.lineVec_algebraic D.summ hEalg hx0alg (hG a).1 (hG a).2.1 (hG a).2.2 _)
  · -- the code
    have hcode := code_actual hEmem D.summ D.rank ⟨Q0, hQ0G⟩
    convert hcode using 1
    ext y z
    simp only [Matrix.of_apply]
    rw [← Finset.sum_coe_sort G, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matching.summand_eq_line D.summ hx0 hP0 (hG a).1 (htr a)]
    exact code_term y z

variable (F : ∀ t, SiteFactorization C t)

/-- **(Lemma 15.21)**: an inclusion-minimal non-scalar marginal on at least three factors labels every
factor of it. -/
theorem lines_word (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    (hψ : ψ ≠ 0) (hcol : colOf w (vecOfC (dens ψ)) ∈ CActual C [] w)
    (T : Finset (Fin (wordFact F w).m)) (hns : ¬ Algebra.Super.IsScalar ((wordFact F w).marg ψ T))
    (hsub : ∀ T' ⊂ T, Algebra.Super.IsScalar ((wordFact F w).marg ψ T')) (h3 : 3 ≤ T.card)
    (j : Fin (wordFact F w).m) (hj : j ∈ T) : Wlab F w j := by
  classical
  -- the second factor and the remaining set
  obtain ⟨i0, hi0⟩ : (T.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
  have hi0j : i0 ≠ j := (Finset.mem_erase.1 hi0).1
  have hi0T : i0 ∈ T := (Finset.mem_erase.1 hi0).2
  have hjM : j ∈ T.erase i0 := Finset.mem_erase.2 ⟨Ne.symm hi0j, hj⟩
  have hi0M : i0 ∉ T.erase i0 := Finset.notMem_erase i0 T
  have hMs := hsub (T.erase i0) (Finset.erase_ssubset hi0T)
  have hpair : Algebra.Super.IsScalar ((wordFact F w).marg ψ {j, i0}) := by
    apply hsub
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · have := congrArg Finset.card h
      rw [Finset.card_pair (Ne.symm hi0j)] at this; omega
  obtain ⟨κ3, hκ3⟩ : Algebra.Super.IsScalar ((wordFact F w).marg ψ (insert i0 ((T.erase i0).erase j))) := by
    apply hsub
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_erase] at hk
      rcases hk with rfl | ⟨-, -, hk⟩ <;> assumption
    · have : j ∈ insert i0 ((T.erase i0).erase j) := by rw [h]; exact hj
      simp only [Finset.mem_insert, Finset.mem_erase] at this
      rcases this with h1 | ⟨h1, -⟩
      · exact hi0j h1.symm
      · exact h1 rfl
  -- the slots and the actual projections
  obtain ⟨⟨p, i⟩, hs⟩ : ∃ q, slotEquiv F w j = q := ⟨_, rfl⟩
  obtain ⟨⟨p0, k0⟩, hs0⟩ : ∃ q, slotEquiv F w i0 = q := ⟨_, rfl⟩
  change Labelled F w (slotEquiv F w j)
  rw [hs]
  change HasLineCode C w[p] ((F w[p]).factor i)
  obtain ⟨Q, hQmem, hQ⟩ := (F w[p]).proj i
  obtain ⟨Q0, hQ0mem, hQ0⟩ := (F w[p0]).proj k0
  obtain ⟨PB, hPBmem, hPB⟩ := exists_expect_actual F w (T.erase i0)
  obtain ⟨PC, hPCmem, hPC⟩ := exists_expect_actual F w (Finset.univ.erase j)
  obtain ⟨E, SQ, PQ, D, hpsum_mem, hEmem, hEE, hrangeW⟩ := line_stage F w ψ hψ hcol (Ne.symm hi0j) hjM
    hMs hpair hs hs0 hQmem hQ hQ0mem hQ0 hPBmem hPB hPCmem hPC
  have a0 : SpinIdx S w := Classical.arbitrary _
  have hx0 : unitX w[p] ≠ 0 := by
    intro h0
    have a1 : Fin (S.spin w[p]) := spinComp w a0 p
    have := congrFun h0 (a1, a1)
    simp [unitX] at this
  obtain ⟨Q0', hQ0'S, -, hP0⟩ := D.base
  -- the sum of the summands is an actual projection of the site onto a part of the factor
  have hQP : Q * toSite (Matching.psum SQ PQ) = toSite (Matching.psum SQ PQ) := by
    rw [← toSite_ofSite Q, ← toSite_mul, D.left]
  have hact : ∀ (x : SiteMat S w[p]) (a : SiteIdx S w[p]),
      actOn (toSite (Matching.psum SQ PQ)) x a.1 a.2 = (Matching.psum SQ PQ *ᵥ fun c => x c.1 c.2) a :=
    fun x a => actOn_toSite_mulVec _ x a
  have hone : (fun c : SiteIdx S w[p] => (1 : SiteMat S w[p]) c.1 c.2) = unitX w[p] := by
    funext c; simp [unitX, Matrix.one_apply]
  rcases (F w[p]).minimal i (toSite (Matching.psum SQ PQ)) hpsum_mem
      (by rw [← toSite_mul, Matching.psum_idem D.summ])
      (by rw [← toSite_conjTranspose, Matching.psum_herm D.summ])
      (fun x => by rw [← hQP, actOn_mul']; exact hQ.2.2.1 _)
      (by
        ext a b
        have := hact 1 (a, b)
        rw [hone, D.fix] at this
        rw [this]; simp [unitX, Matrix.one_apply]) with hunit | hid
  · -- the unit line: the flattening would be of unit type
    exfalso
    have hunitv : ∀ v, ∃ μ : ℂ, Matching.psum SQ PQ *ᵥ v = μ • unitX w[p] := by
      intro v
      obtain ⟨c, hc⟩ := hunit (matV v)
      refine ⟨c, funext fun a => ?_⟩
      have := hact (matV v) a
      rw [hc] at this
      change _ = (Matching.psum SQ PQ *ᵥ v) a at this
      rw [← this]
      simp [unitX, Matrix.one_apply]
    have hflat : ∀ x : SiteMat S w[p0], x ∈ ((F w[p0]).factor k0).carrier →
        (wordFact F w).flat ψ (T.erase i0) (embedAt w p0 x) = (κ3 * ntr x) • 1 := by
      intro x hx
      have hW : isoM (L := L) w p Q PC *ᵥ (flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ vecOf x) =
          isoM (L := L) w p Q PC *ᵥ vecOfC ((wordFact F w).flat ψ (T.erase i0) (embedAt w p0 x)) := by
        rw [flatMat_mulVec F w p0 Q0 _ hPB, matOf_vecOf, hQ0.2.2.2 x hx]
      obtain ⟨g, hg⟩ := Matching.only_base D.summ hx0 hQ0'S hP0 hunitv
        (isoM (L := L) w p Q PC *ᵥ (flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ vecOf x))
      rw [hrangeW, hW] at hg
      exact flat_unit_of_range F w ψ hi0M hs hs0 hQ hPC hκ3 hx hg
    have hm := marg_scalar_of_unit F w ψ hi0M hs0 hflat
    rw [Finset.insert_erase hi0T] at hm
    exact hns ⟨κ3, hm⟩
  · -- the whole factor: lines
    refine hasLineCode_of_lines _ hEmem hEE D hx0 (fun v hv => ?_) (fun x hx => ?_)
    · have e : actOn (toSite (Matching.psum SQ PQ)) (matV v) = matV v := by
        ext a b
        have := hact (matV v) (a, b)
        rw [show (fun c : SiteIdx S w[p] => matV v c.1 c.2) = v from rfl, hv] at this
        exact this
      rw [← e, ← hQP, actOn_mul']
      exact hQ.2.2.1 _
    · funext c
      have := hact x c
      rw [hid x hx] at this
      exact this.symm

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
