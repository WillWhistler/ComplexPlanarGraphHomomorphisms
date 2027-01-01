module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.BlockCode
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordFactor

/-!
# The signs of a block: the graded shuffle and the graded embeddings

Theorem 15.22.

* `interleave_adj_pairV`: the adjoint of the graded shuffle `X X → dbl X` sends the tensor of the
  site line vectors `⊗_p (u_p ⊗ u_p^*)` to `± (⊗_p u_p) ⊗ (⊗_p u_p^*)`.
* `prodEmbed_eq`: the ordered product of the graded embeddings of homogeneous site operators
  `x_p` of parities `e_p` is `⊗_p x_p Γ^{e_{p+1} + …}`; its entry at `(a, b)` is
  `(-1)^{σ(b)} ∏_p x_p(a_p, b_p)` with `σ(b) = ∑_{q < p} p(b_q) e_p` (`mexp_apply`).
* On the support of `∏_p x_p(a_p, b_p)` the exponent `τ(a, b)` of the graded density is `σ(b)`,
  and `τ(b, a) = σ(a) = σ(b) + ∑_{q < p} e_q e_p` (`tauI_eq_sig`, `sig_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix Moves
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open GradedDensity (SpinIdx tot unitOf tauI)

variable {S : SiteAlphabet} (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t)
  (deg : ∀ t, Fin (d t) → ZMod 2)

/-! ## The vectors of a block -/

/-- The tensor of the line operators `⊗_p u_p` on the word. -/
def rowV : ∀ (w : List (Fin S.types)), bIdx d w → WordSiteIdx S w → ℂ
  | [], _ => fun _ => 1
  | t :: w, g => vkron (X := [t]) (X' := w) (vecOf (u t g.1)) (rowV w g.2)

/-- The tensor of the adjoint line operators `⊗_p u_p^*` on the word. -/
def colV : ∀ (w : List (Fin S.types)), bIdx d w → WordSiteIdx S w → ℂ
  | [], _ => fun _ => 1
  | t :: w, g => vkron (X := [t]) (X' := w) (vecOf (u t g.1)ᴴ) (colV w g.2)

/-- The tensor of the line vectors `⊗_p (u_p ⊗ u_p^*)` on the doubled word. -/
def pairV : ∀ (w : List (Fin S.types)), bIdx d w → WordSiteIdx S (dbl w) → ℂ
  | [], _ => fun _ => 1
  | t :: w, g => vkron (X := [t, t]) (X' := dbl w)
      (vkron (X := [t]) (X' := [t]) (vecOf (u t g.1)) (vecOf (u t g.1)ᴴ)) (pairV w g.2)

/-- The total parity of the lines at the positions `g`. -/
def dsum : ∀ (w : List (Fin S.types)), bIdx d w → ZMod 2
  | [], _ => 0
  | t :: w, g => deg t g.1 + dsum w g.2

/-- The exponent `∑_{q < p} e_q e_p` of the parities of the lines. -/
def ilvE : ∀ (w : List (Fin S.types)), bIdx d w → ZMod 2
  | [], _ => 0
  | t :: w, g => deg t g.1 * dsum d deg w g.2 + ilvE w g.2

/-- The product of the spin dimensions of a word. -/
def nprod : List (Fin S.types) → ℂ
  | [] => 1
  | t :: w => nC t * nprod w

/-- The normalization product of a word of nonempty sites is nonzero. -/
theorem nprod_ne_zero : ∀ (w : List (Fin S.types)), (∀ t ∈ w, Nonempty (Fin (S.spin t))) →
    nprod w ≠ 0
  | [], _ => one_ne_zero
  | t :: w, hw => by
    obtain ⟨i⟩ := hw t List.mem_cons_self
    refine mul_ne_zero ?_ (nprod_ne_zero w fun t' ht' => hw t' (List.mem_cons_of_mem t ht'))
    rw [nC, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (fun h => by
      have := i.2; omega)).ne'

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)

/-- The block vector is the normalized pair vector. -/
theorem bW_eq_pairV : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g : bIdx d w, bW d u w g = (nprod w)⁻¹ • pairV d u w g
  | [], _, _ => by
    funext z
    simp [bW, pairV, nprod]
  | t :: w, hw, g => by
    have ht := hw t List.mem_cons_self
    rw [bW, pairV, bW_eq_pairV w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2,
      ht.wv_eq d u C deg, vkron_smul_left, vkron_smul_right, smul_smul, nprod, mul_inv]

/-- When every letter has good lines, each row vector is homogeneous of the block degree sum. -/
theorem rowV_hom : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g : bIdx d w, IsHomW (dsum d deg w g) (rowV d u w g)
  | [], _, _ => fun _ _ => rfl
  | t :: w, hw, g => by
    intro z hz
    have ht := hw t List.mem_cons_self
    simp only [rowV, vkron] at hz
    have h1 := ht.hom g.1 z.1.1 z.1.2 (left_ne_zero_of_mul hz)
    have h2 := rowV_hom w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 _
      (right_ne_zero_of_mul hz)
    change siteParity S z.1 + wordParity S z.2 = deg t g.1 + dsum d deg w g.2
    change siteParity S z.1 = deg t g.1 at h1
    change wordParity S z.2 = dsum d deg w g.2 at h2
    rw [h1, h2]

/-- The adjoint of a site Kronecker product is the site Kronecker product of the adjoints. -/
theorem siteKron_conjTranspose {X X' Y Y' : List (Fin S.types)} (f : SiteMatrix ℂ S X Y)
    (g : SiteMatrix ℂ S X' Y') : (siteKron f g)ᴴ = siteKron fᴴ gᴴ := by
  ext p q
  simp only [siteKron, conjTranspose_apply, submatrix_apply, kroneckerMap_apply, star_mul']

/-- **The adjoint of the graded shuffle on the line vectors.** -/
theorem interleave_adj_pairV : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g : bIdx d w, (interleave w : SiteMatrix ℂ S _ _)ᴴ *ᵥ pairV d u w g =
      Algebra.Super.sgn (ilvE d deg w g) • vkron (rowV d u w g) (colV d u w g)
  | [], _, _ => by
    funext z
    simp only [interleave, signedPerm, ilvE, Algebra.Super.sgn_zero, one_smul]
    simp [mulVec, dotProduct, pairV, rowV, colV, vkron, ilvExp, sgn]
  | t :: w, hw, g => by
    have ht := hw t List.mem_cons_self
    have hw' : ∀ t' ∈ w, GoodLines d u C deg t' := fun t' ht' => hw t' (List.mem_cons_of_mem t ht')
    have ih := interleave_adj_pairV w hw' g.2
    have hy : IsHomV (deg t g.1) (vecOf (u t g.1)ᴴ) := isHomV_vecOf (ht.hom g.1).conjTranspose
    rw [interleave_cons, pairV, vkron_cons_assoc, siteKron_conjTranspose, conjTranspose_one,
      siteKron_mulVec_vkron, one_mulVec, mulM, conjTranspose_mul, ← mulVec_mulVec,
      siteKron_conjTranspose, conjTranspose_one, siteKron_mulVec_vkron, one_mulVec, ih,
      vkron_smul_right, mulVec_smul, moveLeft_adj_vkron w t w _ _ _ hy (rowV_hom d u deg C w hw' g.2),
      smul_smul, vkron_smul_right, ← vkron_cons_assoc, ilvE, Algebra.Super.sgn_add, mul_comm]
    rfl

/-! ## The ordered products of the graded embeddings -/

/-- The product `∏_p u_p(a_p, b_p)` of the entries of the lines. -/
def prodE : ∀ (w : List (Fin S.types)), bIdx d w → SpinIdx S w → SpinIdx S w → ℂ
  | [], _, _, _ => 1
  | t :: w, g, a, b => u t g.1 a.1 b.1 * prodE w g.2 a.2 b.2

/-- The exponent `σ(b) = ∑_{q < p} p(b_q) e_p` of the graded embeddings. -/
def sig : ∀ (w : List (Fin S.types)), bIdx d w → SpinIdx S w → ZMod 2
  | [], _, _ => 0
  | t :: w, g, b => dsum d deg w g.2 * S.parity t b.1.val + sig w g.2 b.2

/-- The ordered product of the graded embeddings: `⊗_p u_p Γ^{e_{p+1} + …}`. -/
def mexp : ∀ (w : List (Fin S.types)), bIdx d w → Matrix (SpinIdx S w) (SpinIdx S w) ℂ
  | [], _ => 1
  | t :: w, g => (u t g.1 * ShiftClock.gradPow t (dsum d deg w g.2)) ⊗ₖ mexp w g.2

/-- The positions of a word given position by position. -/
def toB : ∀ (w : List (Fin S.types)), ((p : Fin w.length) → Fin (d w[p])) → bIdx d w
  | [], _ => ()
  | _ :: w, h => (h 0, toB w fun p => h p.succ)

/-- When every letter has good lines, each block monomial is homogeneous of the block degree sum. -/
theorem mexp_hom : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g : bIdx d w, Algebra.Super.IsHom (PairWord.wpar w) (dsum d deg w g) (mexp d u deg w g)
  | [], _, _ => Algebra.Super.isHom_one
  | t :: w, hw, g => by
    have ht := hw t List.mem_cons_self
    have h1 := (ht.hom g.1).mul (PairWord.gradPow_isHom t (dsum d deg w g.2))
    rw [add_zero] at h1
    exact PairWord.isHom_kron h1 (mexp_hom w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2)

/-- **The ordered product of the graded embeddings of the lines.** -/
theorem prodEmbed_eq : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ h : (p : Fin w.length) → Fin (d w[p]),
    (List.ofFn fun p : Fin w.length => embedAt w p (u w[p] (h p))).prod = mexp d u deg w (toB d w h)
  | [], _, _ => by simp [mexp]
  | t :: w, hw, h => by
    have hw' : ∀ t' ∈ w, GoodLines d u C deg t' := fun t' ht' => hw t' (List.mem_cons_of_mem t ht')
    have hl : (List.ofFn fun p : Fin w.length =>
        embedAt (t :: w) p.succ (u (t :: w)[p.succ] (h p.succ))) =
        (List.ofFn fun p : Fin w.length => embedAt w p (u w[p] (h p.succ))).map
          (PairWord.twistUp t) := by
      rw [List.map_ofFn]
      congr 1
      funext p
      exact PairWord.embedAt_cons_succ t p _
    rw [List.ofFn_succ, List.prod_cons, hl, PairWord.list_prod_twistUp,
      prodEmbed_eq w hw' (fun p => h p.succ),
      PairWord.twistUp_hom t (mexp_hom d u deg C w hw' _)]
    change embedAt (t :: w) 0 (u t (h 0)) * _ = _
    rw [PairWord.embedAt_cons_zero, ← mul_kronecker_mul, Matrix.one_mul]
    rfl

/-- Entries of the block monomial: a sign times the product of entries. -/
theorem mexp_apply : ∀ (w : List (Fin S.types)) (g : bIdx d w) (a b : SpinIdx S w),
    mexp d u deg w g a b = Algebra.Super.sgn (sig d deg w g b) * prodE d u w g a b
  | [], _, _, _ => by
    simp [mexp, sig, prodE, Algebra.Super.sgn_zero]
  | t :: w, g, a, b => by
    have ih := mexp_apply w g.2 a.2 b.2
    change ((u t g.1 * ShiftClock.gradPow t (dsum d deg w g.2)) ⊗ₖ mexp d u deg w g.2) (a.1, a.2)
      (b.1, b.2) = _
    rw [kronecker_apply, ShiftClock.gradPow, mul_diagonal, ih, sig, prodE, Algebra.Super.sgn_add]
    ring

/-- When every letter has good lines, a nonzero entry of a block product joins spin indices whose
    total parities sum to the block degree. -/
theorem prodE_support : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ (g : bIdx d w) (a b : SpinIdx S w), prodE d u w g a b ≠ 0 → tot a + tot b = dsum d deg w g
  | [], _, _, _, _, _ => by simp [tot, dsum]
  | t :: w, hw, g, a, b, h => by
    have ht := hw t List.mem_cons_self
    have h1 := ht.hom g.1 a.1 b.1 (left_ne_zero_of_mul h)
    have h2 := prodE_support w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 a.2 b.2
      (right_ne_zero_of_mul h)
    change S.parity t a.1.val + tot a.2 + (S.parity t b.1.val + tot b.2) =
      deg t g.1 + dsum d deg w g.2
    change S.parity t a.1.val + S.parity t b.1.val = deg t g.1 at h1
    rw [← h1, ← h2]
    ring

/-- On the support of the block, the density sign is the block sign at `b`. -/
theorem tauI_eq_sig : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ (g : bIdx d w) (a b : SpinIdx S w), prodE d u w g a b ≠ 0 → tauI a b = sig d deg w g b
  | [], _, _, _, _, _ => rfl
  | t :: w, hw, g, a, b, h => by
    have hw' : ∀ t' ∈ w, GoodLines d u C deg t' := fun t' ht' => hw t' (List.mem_cons_of_mem t ht')
    have h2 := right_ne_zero_of_mul h
    change S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 =
      dsum d deg w g.2 * S.parity t b.1.val + sig d deg w g.2 b.2
    rw [prodE_support d u deg C w hw' g.2 a.2 b.2 h2, tauI_eq_sig w hw' g.2 a.2 b.2 h2, mul_comm]

/-- On the support of the block, the swapped density sign is the block sign at `a`. -/
theorem tauI_swap_eq_sig : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ (g : bIdx d w) (a b : SpinIdx S w), prodE d u w g a b ≠ 0 → tauI b a = sig d deg w g a
  | [], _, _, _, _, _ => rfl
  | t :: w, hw, g, a, b, h => by
    have hw' : ∀ t' ∈ w, GoodLines d u C deg t' := fun t' ht' => hw t' (List.mem_cons_of_mem t ht')
    have h2 := right_ne_zero_of_mul h
    change S.parity t a.1.val * (tot b.2 + tot a.2) + tauI b.2 a.2 =
      dsum d deg w g.2 * S.parity t a.1.val + sig d deg w g.2 a.2
    rw [add_comm (tot b.2), prodE_support d u deg C w hw' g.2 a.2 b.2 h2,
      tauI_swap_eq_sig w hw' g.2 a.2 b.2 h2, mul_comm]

/-- On the support of the block, the block signs at `a` and `b` differ by the interleaving
    exponent. -/
theorem sig_swap : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ (g : bIdx d w) (a b : SpinIdx S w), prodE d u w g a b ≠ 0 →
      sig d deg w g a = sig d deg w g b + ilvE d deg w g
  | [], _, _, _, _, _ => by simp [sig, ilvE]
  | t :: w, hw, g, a, b, h => by
    have ht := hw t List.mem_cons_self
    have hw' : ∀ t' ∈ w, GoodLines d u C deg t' := fun t' ht' => hw t' (List.mem_cons_of_mem t ht')
    have h1 := ht.hom g.1 a.1 b.1 (left_ne_zero_of_mul h)
    change S.parity t a.1.val + S.parity t b.1.val = deg t g.1 at h1
    have ha : S.parity t a.1.val = S.parity t b.1.val + deg t g.1 := by
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination h1 - S.parity t b.1.val * two
    change dsum d deg w g.2 * S.parity t a.1.val + sig d deg w g.2 a.2 =
      dsum d deg w g.2 * S.parity t b.1.val + sig d deg w g.2 b.2 +
        (deg t g.1 * dsum d deg w g.2 + ilvE d deg w g.2)
    rw [ha, sig_swap w hw' g.2 a.2 b.2 (right_ne_zero_of_mul h)]
    ring

/-- The row vector at the density index of `(a, b)` is the product of entries. -/
theorem rowV_unitOf : ∀ (w : List (Fin S.types)) (g : bIdx d w) (a b : SpinIdx S w),
    rowV d u w g (unitOf a b) = prodE d u w g a b
  | [], _, _, _ => rfl
  | t :: w, g, a, b => by
    change vecOf (u t g.1) ((a.1, b.1), ()) * rowV d u w g.2 (unitOf a.2 b.2) = _
    rw [rowV_unitOf w g.2 a.2 b.2]
    rfl

/-- The column vector at the density index of `(a, b)` is the conjugate product of entries. -/
theorem colV_unitOf : ∀ (w : List (Fin S.types)) (g : bIdx d w) (a b : SpinIdx S w),
    colV d u w g (unitOf a b) = star (prodE d u w g b a)
  | [], _, _, _ => by simp [colV, prodE]
  | t :: w, g, a, b => by
    change vecOf (u t g.1)ᴴ ((a.1, b.1), ()) * colV d u w g.2 (unitOf a.2 b.2) = _
    rw [colV_unitOf w g.2 a.2 b.2]
    change star (u t g.1 b.1 a.1) * star (prodE d u w g.2 b.2 a.2) =
      star (u t g.1 b.1 a.1 * prodE d u w g.2 b.2 a.2)
    rw [star_mul']

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
