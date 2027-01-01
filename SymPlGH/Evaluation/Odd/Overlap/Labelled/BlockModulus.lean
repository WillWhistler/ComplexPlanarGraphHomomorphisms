module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.BlockSign

/-!
# The block moduli (Theorem 15.22)

See Section 15.

For a block spinor `ψ` with actual graded density `τ` and the line bases of its sites, the
expectation `e(g) = ⟨ψ, U_g ψ⟩` of the ordered product `U_g` of the graded embeddings is
`⟨τ, ⊗_p u_p⟩` (`dot_rowV`), and its conjugate, up to a sign, is `⟨τ, ⊗_p u_p^*⟩`
(`dot_colV`). The graded shuffle of `τ ⊗ τ` is an actual vector `V` of the doubled word, and its
weight at the block line vector is `⟨V, Ŵ_g⟩ = n⁻¹ conj(γ)² |e(g)|²` (`weight_eq`). (R1) on the
block code (`block_r1`) makes these weights agree where they are nonzero, so `|e(g)|` takes one
nonzero value (`blockModulusStatement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix Moves
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open GradedDensity (SpinIdx tot unitOf rowsOf colsOf tauI)

variable {S : SiteAlphabet}

/-- The coordinates of a word as pairs of index tuples. -/
def unitEquiv (w : List (Fin S.types)) : SpinIdx S w × SpinIdx S w ≃ WordSiteIdx S w where
  toFun p := unitOf p.1 p.2
  invFun y := (rowsOf y, colsOf y)
  left_inv p := Prod.ext (GradedDensity.rowsOf_unitOf p.1 p.2) (GradedDensity.colsOf_unitOf p.1 p.2)
  right_inv y := GradedDensity.unitOf_rowsOf_colsOf y

/-- A sum over site indices of a word is a double sum over the two spin coordinates. -/
theorem sum_unitOf (w : List (Fin S.types)) (f : WordSiteIdx S w → ℂ) :
    ∑ y, f y = ∑ a, ∑ b, f (unitOf a b) := by
  rw [← (unitEquiv w).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Each parity sign is real. -/
alias sgn_star' := SymPlGH.Algebra.Super.star_sgn

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)

/-- The matrix read of the interleave tensor is the interleave matrix. -/
theorem cread_interleave (X : List (Fin S.types)) :
    cread (interleave X : SiteTensor L S _ _) = (interleave X : SiteMatrix ℂ S _ _) := by
  ext y x
  simp only [cread, interleave, signedPerm, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact cread_sgn _
  · exact map_zero _

/-- The interleaving of a word with itself is actual. -/
theorem interleave_mem' (X : List (Fin S.types)) :
    (interleave X : SiteMatrix ℂ S _ _) ∈ CActual C (X ++ X) (dbl X) := by
  rw [← cread_interleave (L := L)]
  exact CActual.of_actual C (C.interleave_mem X)

/-! ## The block core -/

section Core

variable (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t) (deg : ∀ t, Fin (d t) → ZMod 2)
  (w : List (Fin S.types)) (hw : ∀ t ∈ w, GoodLines d u C deg t)
  (ψ : SpinIdx S w → ℂ) (γ : ℂ) (τ : WordSiteIdx S w → ℂ)
  (hτψ : ∀ a b, τ (unitOf a b) = γ * (ψ a * star (ψ b) * Algebra.Super.sgn (tauI a b)))

/-- The expectation of the ordered product of the embedded lines. -/
def expect (g : bIdx d w) : ℂ := star ψ ⬝ᵥ (mexp d u deg w g *ᵥ ψ)

include hw hτψ

/-- The overlap of `τ` with each row vector is `star γ` times the block expectation. -/
theorem dot_rowV (g : bIdx d w) :
    star τ ⬝ᵥ rowV d u w g = star γ * expect d u deg w ψ g := by
  rw [expect, dotProduct, sum_unitOf]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, hτψ, rowV_unitOf, mexp_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : prodE d u w g a b = 0
  · rw [h]; ring
  rw [tauI_eq_sig d u deg C w hw g a b h, star_mul', star_mul', star_mul', star_star, sgn_star']
  ring

/-- The overlap of `τ` with each column vector is `star γ` times the interleave sign times the
    conjugate block expectation. -/
theorem dot_colV (g : bIdx d w) :
    star τ ⬝ᵥ colV d u w g =
      star γ * Algebra.Super.sgn (ilvE d deg w g) * star (expect d u deg w ψ g) := by
  rw [expect, dotProduct, sum_unitOf, Finset.sum_comm]
  simp only [dotProduct, mulVec, Finset.mul_sum, star_sum, Pi.star_apply, hτψ, colV_unitOf,
    mexp_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : prodE d u w g a b = 0
  · rw [h]; simp
  rw [tauI_swap_eq_sig d u deg C w hw g a b h, sig_swap d u deg C w hw g a b h,
    Algebra.Super.sgn_add]
  simp only [star_mul', star_star, sgn_star']
  ring

/-- The weight of a block vector is a fixed scalar times the squared modulus of the block
    expectation (Theorem 15.22). -/
theorem weight_eq (g : bIdx d w) :
    star (interleave w *ᵥ vkron τ τ) ⬝ᵥ bW d u w g =
      ((nprod w)⁻¹ * star γ ^ 2) * ((Complex.normSq (expect d u deg w ψ g) : ℝ) : ℂ) := by
  rw [← dot_adj_mulVec, bW_eq_pairV d u deg C w hw, mulVec_smul,
    interleave_adj_pairV d u deg C w hw, dotProduct_smul, dotProduct_smul, dot_vkron,
    dot_rowV C d u deg w hw ψ γ τ hτψ, dot_colV C d u deg w hw ψ γ τ hτψ, Complex.normSq_eq_conj_mul_self]
  simp only [smul_eq_mul, Complex.star_def]
  have hs : Algebra.Super.sgn (ilvE d deg w g) * Algebra.Super.sgn (ilvE d deg w g) = 1 :=
    Algebra.Super.sgn_mul_self _
  linear_combination ((nprod w)⁻¹ * (starRingEnd ℂ) γ ^ 2 * expect d u deg w ψ g *
    (starRingEnd ℂ) (expect d u deg w ψ g)) * hs

/-- **(R1) for the expectations**: `|e(g)|` takes one value where it is nonzero. -/
theorem expect_norm_eq (hγ : γ ≠ 0) (hτ : colOf τ ∈ CActual C [] w)
    (hn : nprod w ≠ 0) (g g' : bIdx d w) (hg : expect d u deg w ψ g ≠ 0)
    (hg' : expect d u deg w ψ g' ≠ 0) :
    ‖expect d u deg w ψ g‖ = ‖expect d u deg w ψ g'‖ := by
  set V := interleave w *ᵥ vkron τ τ
  have hV : colOf V ∈ CActual C [] (dbl w) := by
    have e : colOf V = mulW (B := WordSiteIdx S (w ++ w)) (interleave w : SiteMatrix ℂ S _ _)
        (siteKron (colOf τ) (colOf τ)) := by
      ext y z
      simp only [colOf, Matrix.of_apply, mulW, Matrix.mul_apply, V, mulVec, dotProduct, siteKron,
        submatrix_apply, kroneckerMap_apply, vkron]
    rw [e]
    exact CActual.mul_mem C (interleave_mem' C w) (CActual.kron_mem C hτ hτ)
  have hA : (nprod w)⁻¹ * star γ ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hn) (pow_ne_zero 2 (star_ne_zero.mpr hγ))
  have hk : ∀ h : bIdx d w, expect d u deg w ψ h ≠ 0 → star V ⬝ᵥ bW d u w h ≠ 0 := by
    intro h hh
    rw [weight_eq C d u deg w hw ψ γ τ hτψ]
    exact mul_ne_zero hA (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hh).ne')
  have key := block_r1 d u C deg w hw V hV g g' (hk g hg) (hk g' hg')
  rw [weight_eq C d u deg w hw ψ γ τ hτψ, weight_eq C d u deg w hw ψ γ τ hτψ] at key
  have hA' : 0 < Complex.normSq ((nprod w)⁻¹ * star γ ^ 2) := Complex.normSq_pos.mpr hA
  generalize (nprod w)⁻¹ * star γ ^ 2 = A at key hA'
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal] at key
  have h2 := mul_left_cancel₀ hA'.ne' key
  have h3 : Complex.normSq (expect d u deg w ψ g) = Complex.normSq (expect d u deg w ψ g') := by
    have p1 := Complex.normSq_nonneg (expect d u deg w ψ g)
    have p2 := Complex.normSq_nonneg (expect d u deg w ψ g')
    nlinarith [mul_self_nonneg (Complex.normSq (expect d u deg w ψ g) -
      Complex.normSq (expect d u deg w ψ g'))]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

end Core

/-! ## The line bases of the sites -/

section Sites

variable {C}

/-- The number of ordered products of the line bases of a site type. -/
def lineDim {F : ∀ t, SiteFactorization C t} (SL : ∀ t, SiteLines (F t)) (t : Fin S.types) : ℕ :=
  Fintype.card ((i : Fin (F t).m) → ((SL t).B i).D)

/-- The ordered products of the line bases of a site type, enumerated. -/
def lineU {F : ∀ t, SiteFactorization C t} (SL : ∀ t, SiteLines (F t)) (t : Fin S.types)
    (a : Fin (lineDim SL t)) : SiteMat S t :=
  prodU (SL t).B ((Fintype.equivFin _).symm a)

/-- The parities of the ordered products. -/
def lineDeg {F : ∀ t, SiteFactorization C t} (SL : ∀ t, SiteLines (F t)) (t : Fin S.types)
    (a : Fin (lineDim SL t)) : ZMod 2 :=
  prodDeg (SL t).B ((Fintype.equivFin _).symm a)

/-- The site lines of a factorization on a nonempty spin space form good lines. -/
theorem goodLines_of {F : ∀ t, SiteFactorization C t} (SL : ∀ t, SiteLines (F t))
    (t : Fin S.types) (hn : Nonempty (Fin (S.spin t))) :
    GoodLines (lineDim SL) (lineU SL) C (lineDeg SL) t := by
  have basis := isProjectiveBasis_prod (SL t).B (F t).supercommute (F t).simple (F t).span
  have hnC : nC t ≠ 0 := by
    obtain ⟨i⟩ := hn
    rw [nC, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (fun h => by have := i.2; omega)).ne'
  refine ⟨hn, fun a => basis.unitary _, fun a b hab => basis.orth _ _ (fun e => hab
    ((Fintype.equivFin _).symm.injective e)), fun a => basis.homogeneous _, ?_⟩
  change codeP (prodU (SL t).B ∘ (Fintype.equivFin _).symm) ∈ CActual C [t, t] [t, t]
  rw [codeP_equiv]
  refine codeP_prodU_mem C hnC (F t).m (F t).factor (SL t).B fun i => ?_
  by_cases h : HasLineCode C t ((F t).factor i)
  · exact (SL t).code i h
  · have h1 := (SL t).triv i h
    have hcard := card_eq_one_of_trivial _ h1
    have e : ((SL t).B i).u = fun _ => 1 := funext h1
    rw [e]
    exact codeP_one_mem C hcard hnC

end Sites

/-- A word containing a site with empty spin space has no spin indices. -/
theorem isEmpty_spinIdx : ∀ (w : List (Fin S.types)) (t : Fin S.types), t ∈ w →
    ¬ Nonempty (Fin (S.spin t)) → IsEmpty (SpinIdx S w)
  | [], _, h, _ => absurd h List.not_mem_nil
  | t' :: w, t, h, hn => by
    rcases List.mem_cons.mp h with rfl | h'
    · have : IsEmpty (Fin (S.spin t)) := not_nonempty_iff.mp hn
      exact inferInstanceAs (IsEmpty (Fin (S.spin t) × SpinIdx S w))
    · have := isEmpty_spinIdx w t h' hn
      exact inferInstanceAs (IsEmpty (Fin (S.spin t') × SpinIdx S w))

/-- **The block moduli of Theorem 15.22.** -/
theorem blockModulusStatement : BlockModulusStatement := by
  intro L S conj C spinors hsp _ F SL k
  classical
  by_cases hne : ∀ t ∈ spinors.sites k, Nonempty (Fin (S.spin t))
  · have hw : ∀ t ∈ spinors.sites k, GoodLines (lineDim SL) (lineU SL) C (lineDeg SL) t :=
      fun t ht => goodLines_of SL t (hne t ht)
    obtain ⟨c, hc, hmem⟩ := hsp k
    set τ : WordSiteIdx S (spinors.sites k) → ℂ :=
      fun y => cread (c • densityVector spinors conj k) y ()
    have hτ : colOf τ ∈ CActual C [] (spinors.sites k) := by
      have e : colOf τ = cread (c • densityVector spinors conj k) := by
        ext y z
        rfl
      rw [e]
      exact CActual.of_actual C hmem
    have hτψ : ∀ a b, τ (unitOf a b) = L.complexEmbedding c *
        (cSpinor spinors k a * star (cSpinor spinors k b) * Algebra.Super.sgn (tauI a b)) := by
      intro a b
      simp only [τ, cread, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        GradedDensity.densityVector_unitOf, map_mul, C.conj_embedding, cSpinor]
      rw [show signOf L (tauI a b) = sgn L.K (tauI a b) from rfl, cread_sgn]
      rfl
    have hγ : L.complexEmbedding c ≠ 0 := (map_ne_zero _).mpr hc
    have hn := nprod_ne_zero (spinors.sites k) hne
    have hE : ∀ g : (p : Fin (spinors.sites k).length) →
        ((i : Fin (F (spinors.sites k)[p]).m) → ((SL (spinors.sites k)[p]).B i).D),
        (List.ofFn fun p => embedAt (spinors.sites k) p
          (prodU (SL (spinors.sites k)[p]).B (g p))).prod =
        mexp (lineDim SL) (lineU SL) (lineDeg SL) (spinors.sites k)
          (toB (lineDim SL) (spinors.sites k) fun p =>
            (Fintype.equivFin _ (g p) : Fin (lineDim SL (spinors.sites k)[p]))) := by
      intro g
      rw [← prodEmbed_eq (lineDim SL) (lineU SL) (lineDeg SL) C (spinors.sites k) hw
        (fun p => (Fintype.equivFin _ (g p) : Fin (lineDim SL (spinors.sites k)[p])))]
      refine congrArg List.prod ?_
      refine List.ofFn_inj.mpr (funext fun p => ?_)
      simp only [lineU, Equiv.symm_apply_apply]
    set ex := fun g : (p : Fin (spinors.sites k).length) →
        ((i : Fin (F (spinors.sites k)[p]).m) → ((SL (spinors.sites k)[p]).B i).D) =>
      expect (lineDim SL) (lineU SL) (lineDeg SL) (spinors.sites k) (cSpinor spinors k)
        (toB (lineDim SL) (spinors.sites k) fun p =>
          (Fintype.equivFin _ (g p) : Fin (lineDim SL (spinors.sites k)[p]))) with hex_def
    by_cases hex : ∃ g, ex g ≠ 0
    · obtain ⟨g₀, hg₀⟩ := hex
      refine ⟨‖ex g₀‖, fun g => ?_⟩
      rw [hE g]
      by_cases hg : ex g = 0
      · left; exact norm_eq_zero.mpr hg
      · right
        exact expect_norm_eq C _ _ _ _ hw _ _ τ hτψ hγ hτ hn _ _ hg hg₀
    · simp only [not_exists, not_not] at hex
      refine ⟨0, fun g => Or.inl ?_⟩
      rw [hE g]
      exact norm_eq_zero.mpr (hex g)
  · simp only [not_forall] at hne
    obtain ⟨t, ht, hnt⟩ := hne
    have := isEmpty_spinIdx (spinors.sites k) t ht hnt
    refine ⟨0, fun g => Or.inl ?_⟩
    simp [dotProduct]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
