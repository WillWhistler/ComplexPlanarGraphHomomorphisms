module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordExpect

/-!
# The product of the word algebra, read on operators

Theorem 15.22 (a site is a matrix superalgebra `H = End(S)` with its
positive standard trace and actual product).

The complex reading of the actual product `mulW` of the word algebra, applied to the tensor product
of two vectors, is the graded identification of the product of their operators (`mulW_read`). Hence
left multiplication by the operator of a vector is the reading of an actual endomorphism of the word
when the vector is actual (`leftMul`, `leftMul_mulVec`, `leftMul_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot unitOf rowsOf colsOf tauI kappaI gradedMul)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The basis column of a word coordinate. -/
def basisCol (w : List (Fin S.types)) (z : WordSiteIdx S w) : SiteTensor L S [] w :=
  Matrix.of fun z' _ => if z' = z then 1 else 0

/-- The entry of the Kronecker product of the basis columns at `z1` and `z2` is `1` at the joined
    index of `(z1, z2)`, and `0` elsewhere. -/
theorem siteKron_basis_apply (w : List (Fin S.types)) (z1 z2 : WordSiteIdx S w)
    (u : WordSiteIdx S (w ++ w)) :
    siteKron (basisCol (L := L) w z1) (basisCol w z2) u () =
      if u = (siteAppendEquiv S w w).symm (z1, z2) then 1 else 0 := by
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, basisCol, Matrix.of_apply]
  by_cases h : u = (siteAppendEquiv S w w).symm (z1, z2)
  · subst h; simp
  · have : ¬ ((siteAppendEquiv S w w u).1 = z1 ∧ (siteAppendEquiv S w w u).2 = z2) := by
      rintro ⟨h1, h2⟩
      apply h
      rw [← h1, ← h2, Prod.mk.eta, Equiv.symm_apply_apply]
    simp only [h, ite_false]
    by_cases h1 : (siteAppendEquiv S w w u).1 = z1
    · simp [h1, show ¬ (siteAppendEquiv S w w u).2 = z2 from fun h2 => this ⟨h1, h2⟩]
    · simp [h1]

/-- **The entries of the complex reading of the word product.** -/
theorem cread_mulW_apply (w : List (Fin S.types)) (y z1 z2 : WordSiteIdx S w) :
    cread (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) y ((siteAppendEquiv S w w).symm (z1, z2)) =
      ∑ b : SpinIdx S w, Algebra.Super.sgn (kappaI (rowsOf y) b (colsOf y)) *
        ((if unitOf (rowsOf y) b = z1 then 1 else 0) * (if unitOf b (colsOf y) = z2 then 1 else 0)) := by
  have h := WordAlgebra.mulW_apply (L := L) (basisCol w z1) (basisCol w z2) y
  unfold GradedDensity.gradedMul at h
  have lhs : (Moves.mulM (B := WordSiteIdx S (w ++ w)) (WordAlgebra.mulW w)
      (siteKron (basisCol (L := L) w z1) (basisCol w z2)) : SiteTensor L S [] w) y () =
      (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) y ((siteAppendEquiv S w w).symm (z1, z2)) := by
    unfold Moves.mulM
    rw [Matrix.mul_apply, Finset.sum_eq_single ((siteAppendEquiv S w w).symm (z1, z2))]
    · simp [siteKron_basis_apply]
    · intro u _ hu; simp [siteKron_basis_apply, hu]
    · simp
  rw [lhs] at h
  rw [cread, Matrix.map_apply, h, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [basisCol, Matrix.of_apply]
  split_ifs <;> simp [cread_sgn, sgn_eq_super]

/-- The parity signs satisfy the cocycle relation `sgn τ(a,d) sgn τ(a,b) sgn τ(b,d) = sgn
    κ(a,b,d)`. -/
theorem sgn_tau_mul {w : List (Fin S.types)} (a b d : SpinIdx S w) :
    Algebra.Super.sgn (tauI a d) * (Algebra.Super.sgn (tauI a b) * Algebra.Super.sgn (tauI b d)) =
      Algebra.Super.sgn (kappaI a b d) := by
  rw [← GradedDensity.tauI_add_tauI_add_kappaI a b d, Algebra.Super.sgn_add, Algebra.Super.sgn_add]
  have h1 := Algebra.Super.sgn_mul_self (tauI a b)
  have h2 := Algebra.Super.sgn_mul_self (tauI b d)
  linear_combination (Algebra.Super.sgn (kappaI a b d)) * (Algebra.Super.sgn (tauI b d) *
    Algebra.Super.sgn (tauI b d) * h1 + h2)

/-- The column of a vector. -/
def colOf (w : List (Fin S.types)) (v : WordSiteIdx S w → ℂ) : SiteMatrix ℂ S [] w :=
  Matrix.of fun z _ => v z

/-- **The word product on operators.** -/
theorem mulW_read (w : List (Fin S.types)) (v u : WordSiteIdx S w → ℂ) (y : WordSiteIdx S w) :
    ∑ z : WordSiteIdx S (w ++ w), cread (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) y z *
        (v (siteAppendEquiv S w w z).1 * u (siteAppendEquiv S w w z).2) =
      vecOfC (opOf v * opOf u) y := by
  rw [Fintype.sum_equiv (siteAppendEquiv S w w) _
    (fun p => cread (L := L) (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) y
      ((siteAppendEquiv S w w).symm p) * (v p.1 * u p.2)) (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  simp only [cread_mulW_apply]
  set a := rowsOf y
  set d := colsOf y
  have step : ∀ z1 z2 : WordSiteIdx S w,
      (∑ b : SpinIdx S w, Algebra.Super.sgn (kappaI a b d) *
        ((if unitOf a b = z1 then 1 else 0) * (if unitOf b d = z2 then 1 else 0))) * (v z1 * u z2) =
      ∑ b : SpinIdx S w, (if unitOf a b = z1 then
        (if unitOf b d = z2 then Algebra.Super.sgn (kappaI a b d) * (v z1 * u z2) else 0) else 0) := by
    intro z1 z2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  simp only [step]
  have step2 : ∀ z1 : WordSiteIdx S w, ∑ z2 : WordSiteIdx S w, ∑ b : SpinIdx S w,
      (if unitOf a b = z1 then
        (if unitOf b d = z2 then Algebra.Super.sgn (kappaI a b d) * (v z1 * u z2) else 0) else 0) =
      ∑ b : SpinIdx S w, (if unitOf a b = z1 then
        Algebra.Super.sgn (kappaI a b d) * (v z1 * u (unitOf b d)) else 0) := by
    intro z1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [Finset.sum_ite_eq]; simp
    · simp
  simp only [step2]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [vecOfC, Matrix.mul_apply, Finset.mul_sum, opOf]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sgn_tau_mul a b d]
  ring

/-- **Left multiplication by the operator of a vector**, on the word coordinates. -/
def leftMul (w : List (Fin S.types)) (v : WordSiteIdx S w → ℂ) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ :=
  cread (L := L) (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) *
    siteKron (colOf w v) (1 : SiteMatrix ℂ S w w)

/-- Applying the column of `v` tensored with the identity to `u` gives the product of entries of
    `v` and `u` on the two halves. -/
theorem kronCol_mulVec (w : List (Fin S.types)) (v u : WordSiteIdx S w → ℂ)
    (z : WordSiteIdx S (w ++ w)) :
    (siteKron (colOf w v) (1 : SiteMatrix ℂ S w w) *ᵥ u) z =
      v (siteAppendEquiv S w w z).1 * u (siteAppendEquiv S w w z).2 := by
  simp only [mulVec, dotProduct, siteKron, submatrix_apply, kroneckerMap_apply, colOf, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fintype.sum_eq_single (show WordSiteIdx S ([] ++ w) from (siteAppendEquiv S w w z).2)]
  · have : (siteAppendEquiv S [] w (siteAppendEquiv S w w z).2).2 = (siteAppendEquiv S w w z).2 := rfl
    simp [this]
  · intro x hx
    have : (siteAppendEquiv S [] w x).2 = x := rfl
    simp [this, Ne.symm hx]

/-- The left multiplication matrix of `v` acts as multiplication of operators. -/
theorem leftMul_mulVec (w : List (Fin S.types)) (v u : WordSiteIdx S w → ℂ) :
    leftMul (L := L) w v *ᵥ u = vecOfC (opOf v * opOf u) := by
  funext y
  rw [leftMul, ← mulVec_mulVec, ← mulW_read (L := L) w v u y]
  simp only [mulVec, dotProduct] at *
  refine Finset.sum_congr rfl fun z _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have := kronCol_mulVec w v u z
  simp only [mulVec, dotProduct] at this
  exact this

/-- The left multiplication by an actual vector is actual. -/
theorem leftMul_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (w : List (Fin S.types))
    {v : WordSiteIdx S w → ℂ} (hv : colOf w v ∈ CActual C [] w) :
    leftMul (L := L) w v ∈ CActual C w w := by
  have hm : cread (L := L) (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) ∈ CActual C (w ++ w) w :=
    CActual.of_actual C (WordAlgebra.mulW_mem C w)
  exact CActual.mul_mem C hm (CActual.kron_mem C hv (CActual.one_mem C w))

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
