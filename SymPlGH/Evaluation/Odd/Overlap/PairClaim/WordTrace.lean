module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordMul
public import SymPlGH.Evaluation.Odd.Overlap.Programs.SiteKronLaws

/-!
# The trace pairing of a word and actual partial traces

See Lemma 15.21.

The trace pairing `capW w : x ⊗ y ↦ Tr(x y)` of the word algebra is the composite of the actual
product and trace (`capW_mem`). On the coordinates of the graded identification its matrix is a
signed permutation, so it is unitary (`capW_unitary`), and bending with it and its adjoint is the
ordinary partial trace over the last legs (`ptraceW_apply`), an actual operation (`ptraceW_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot unitOf rowsOf colsOf tauI)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The trace pairing `x ⊗ y ↦ Tr(x y)` of the word algebra. -/
def capW (w : List (Fin S.types)) : Matrix (WordSiteIdx S []) (WordSiteIdx S (w ++ w)) ℂ :=
  cread (WordAlgebra.trW w : SiteTensor L S w []) * cread (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w)

/-- The cap of a word is actual. -/
theorem capW_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (w : List (Fin S.types)) :
    capW (L := L) w ∈ CActual C (w ++ w) [] :=
  CActual.mul_mem C (CActual.of_actual C (WordAlgebra.trW_mem C w))
    (CActual.of_actual C (WordAlgebra.mulW_mem C w))

open Classical in
/-- The matrix read of the word trace is the indicator of indices whose rows equal their columns. -/
theorem cread_trW_apply (w : List (Fin S.types)) (y : WordSiteIdx S w) :
    cread (WordAlgebra.trW w : SiteTensor L S w []) () y = if rowsOf y = colsOf y then 1 else 0 := by
  simp only [cread, Matrix.map_apply, WordAlgebra.trW_apply]
  split_ifs <;> simp

/-- **The actual trace reads the matrix trace.** -/
theorem trW_read (w : List (Fin S.types)) (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    ∑ y, cread (WordAlgebra.trW w : SiteTensor L S w []) () y * vecOfC X y = X.trace := by
  classical
  rw [sum_wordSiteIdx]
  simp only [cread_trW_apply, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf, ite_mul,
    one_mul, zero_mul]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, vecOfC, GradedDensity.rowsOf_unitOf,
    GradedDensity.colsOf_unitOf, WordAlgebra.tauI_self, diag_apply]
  simp [Algebra.Super.sgn]

/-- The basis vector of a coordinate. -/
def basisV {w : List (Fin S.types)} (y : WordSiteIdx S w) : WordSiteIdx S w → ℂ := Pi.single y 1

/-- The matrix read of the word multiplication on basis vectors is the vectorised product of the
    two basis operators. -/
theorem cread_mulW_basis (w : List (Fin S.types)) (y : WordSiteIdx S w) (z : WordSiteIdx S (w ++ w)) :
    cread (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) y z =
      vecOfC (opOf (basisV (siteAppendEquiv S w w z).1) * opOf (basisV (siteAppendEquiv S w w z).2)) y := by
  rw [← mulW_read (L := L)]
  rw [Finset.sum_eq_single z]
  · simp [basisV]
  · intro z' _ hz'
    have : siteAppendEquiv S w w z' ≠ siteAppendEquiv S w w z := fun h =>
      hz' ((siteAppendEquiv S w w).injective h)
    rcases Prod.ext_iff.not.1 this |> not_and_or.1 with h | h
    · simp [basisV, Pi.single_apply, h]
    · simp [basisV, Pi.single_apply, h]
  · simp

/-- **The entries of the trace pairing.** -/
theorem capW_apply (w : List (Fin S.types)) (z : WordSiteIdx S (w ++ w)) :
    capW (L := L) w () z =
      (opOf (basisV (siteAppendEquiv S w w z).1) * opOf (basisV (siteAppendEquiv S w w z).2)).trace := by
  rw [capW, Matrix.mul_apply]
  simp only [cread_mulW_basis (L := L)]
  exact trW_read (L := L) w _

/-- The trace of the product of two vectorised operators is the overlap of the vectorised adjoint
    of the first with the second. -/
theorem trace_opOf_mul (w : List (Fin S.types)) (u v : WordSiteIdx S w → ℂ) :
    (opOf u * opOf v).trace = star (vecOfC (opOf u)ᴴ) ⬝ᵥ v := by
  conv_rhs => rw [← vecOfC_opOf v, dot_vecOfC, conjTranspose_conjTranspose]

/-- **The trace pairing is unitary** on the coordinates. -/
theorem capW_unitary (w : List (Fin S.types)) (y1 y3 : WordSiteIdx S w) :
    ∑ y2, capW (L := L) w () ((siteAppendEquiv S w w).symm (y1, y2)) *
        star (capW (L := L) w () ((siteAppendEquiv S w w).symm (y3, y2))) =
      if y1 = y3 then 1 else 0 := by
  classical
  simp only [capW_apply, Equiv.apply_symm_apply, trace_opOf_mul]
  have e : ∀ (a : WordSiteIdx S w → ℂ) (y2 : WordSiteIdx S w), star a ⬝ᵥ basisV y2 = star (a y2) := by
    intro a y2; simp [basisV, dotProduct, Pi.single_apply]
  simp only [e, star_star]
  have e2 : ∑ y2, star (vecOfC (opOf (basisV y1))ᴴ y2) * vecOfC (opOf (basisV y3))ᴴ y2 =
      star (vecOfC (opOf (basisV y1))ᴴ) ⬝ᵥ vecOfC (opOf (basisV y3))ᴴ := rfl
  rw [e2, dot_vecOfC, conjTranspose_conjTranspose, trace_mul_comm, ← dot_vecOfC, vecOfC_opOf,
    vecOfC_opOf]
  simp [basisV, dotProduct, Pi.single_apply, eq_comm]

/-- **The partial trace over the last legs**, by the trace pairing and its adjoint. -/
def ptraceW (X w : List (Fin S.types)) (O : Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ w)) ℂ) :
    Matrix (WordSiteIdx S (X ++ [])) (WordSiteIdx S (X ++ [])) ℂ :=
  siteKron (1 : SiteMatrix ℂ S X X) (capW (L := L) w) *
    (siteKron O (1 : SiteMatrix ℂ S w w)).submatrix (KronLaws.reassoc X w w) (KronLaws.reassoc X w w) *
    siteKron (1 : SiteMatrix ℂ S X X) (capW (L := L) w)ᴴ

/-- Actual maps are preserved by casting along an equality of words. -/
theorem cactual_cast {conj : L.K →+* L.K} (C : ActualCollection L S conj) {U V : List (Fin S.types)}
    (h : U = V) {f : Matrix (WordSiteIdx S U) (WordSiteIdx S U) ℂ} (hf : f ∈ CActual C U U) :
    f.submatrix (cast (congrArg (WordSiteIdx S) h.symm)) (cast (congrArg (WordSiteIdx S) h.symm)) ∈
      CActual C V V := by
  subst h
  have e : f.submatrix (cast (congrArg (WordSiteIdx S) (rfl : U = U))) (cast (congrArg (WordSiteIdx S) rfl)) = f := by
    ext a b; rfl
  rw [e]; exact hf

/-- The partial trace over a word of an actual map is actual. -/
theorem ptraceW_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (X w : List (Fin S.types))
    {O : Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ w)) ℂ} (hO : O ∈ CActual C (X ++ w) (X ++ w)) :
    ptraceW (L := L) X w O ∈ CActual C (X ++ []) (X ++ []) := by
  have hk := CActual.kron_mem C hO (CActual.one_mem C w)
  have hr : (siteKron O (1 : SiteMatrix ℂ S w w)).submatrix (KronLaws.reassoc X w w)
      (KronLaws.reassoc X w w) ∈ CActual C (X ++ (w ++ w)) (X ++ (w ++ w)) := by
    have e : KronLaws.reassoc (S := S) X w w =
        cast (congrArg (WordSiteIdx S) (List.append_assoc X w w).symm) := by
      funext y; exact KronLaws.reassoc_eq_cast X w w y
    rw [e]
    exact cactual_cast C (List.append_assoc X w w) hk
  exact CActual.mul_mem C (CActual.mul_mem C (CActual.kron_mem C (CActual.one_mem C X)
    (capW_mem C w)) hr) (CActual.kron_mem C (CActual.one_mem C X) (CActual.adj_mem C (capW_mem C w)))

/-- A sum over the indices of `X ++ (w ++ w)` splits as a triple sum. -/
theorem sum_split3 (X w : List (Fin S.types)) (f : WordSiteIdx S (X ++ (w ++ w)) → ℂ) :
    ∑ m, f m = ∑ a, ∑ y1, ∑ y2, f ((siteAppendEquiv S X (w ++ w)).symm (a, (siteAppendEquiv S w w).symm (y1, y2))) := by
  rw [← (siteAppendEquiv S X (w ++ w)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (siteAppendEquiv S w w).symm.sum_comp, Fintype.sum_prod_type]

/-- **The partial trace on coordinates.** -/
theorem ptraceW_apply (X w : List (Fin S.types))
    (O : Matrix (WordSiteIdx S (X ++ w)) (WordSiteIdx S (X ++ w)) ℂ) (x x' : WordSiteIdx S (X ++ [])) :
    ptraceW (L := L) X w O x x' = ∑ y : WordSiteIdx S w,
      O ((siteAppendEquiv S X w).symm ((siteAppendEquiv S X [] x).1, y))
        ((siteAppendEquiv S X w).symm ((siteAppendEquiv S X [] x').1, y)) := by
  classical
  have hU := capW_unitary (L := L) w
  simp only [ptraceW, Matrix.mul_apply, submatrix_apply, Finset.sum_mul]
  rw [sum_split3]
  simp_rw [sum_split3 X w]
  simp only [siteKron, kroneckerMap_apply, submatrix_apply, conjTranspose_apply, Equiv.apply_symm_apply,
    KronLaws.reassoc, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hu : ∀ u : WordSiteIdx S [], u = () := fun u => Subsingleton.elim _ _
  rw [hu ((siteAppendEquiv S X []) x).2]
  set a := ((siteAppendEquiv S X []) x).1
  set a' := ((siteAppendEquiv S X []) x').1
  set g : WordSiteIdx S w → WordSiteIdx S w → ℂ := fun y1 y3 =>
    O ((siteAppendEquiv S X w).symm (a, y1)) ((siteAppendEquiv S X w).symm (a', y3))
  set c : WordSiteIdx S w → WordSiteIdx S w → ℂ := fun y1 y2 =>
    capW (L := L) w () ((siteAppendEquiv S w w).symm (y1, y2))
  change ∑ x1, ∑ x2, ∑ x3, c x3 x2 * (g x3 x1 * 1) * star (c x1 x2) = ∑ y, g y y
  calc ∑ x1, ∑ x2, ∑ x3, c x3 x2 * (g x3 x1 * 1) * star (c x1 x2)
      = ∑ x1, ∑ x3, ∑ x2, c x3 x2 * (g x3 x1 * 1) * star (c x1 x2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x3, ∑ x1, ∑ x2, c x3 x2 * (g x3 x1 * 1) * star (c x1 x2) := Finset.sum_comm
    _ = ∑ x3, ∑ x1, g x3 x1 * (if x3 = x1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x1 _ => ?_
        rw [← hU x3 x1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        ring
    _ = ∑ y, g y y := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
