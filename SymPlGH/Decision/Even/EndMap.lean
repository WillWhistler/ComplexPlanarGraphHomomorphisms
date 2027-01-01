module

public import SymPlGH.Decision.Even.EndState

@[expose] public section

attribute [local simp] Function.swap

/-!
# Renaming the mark colours of an end reading

The interval calculation of Section 42 reads its outputs on the colours of the marks. The
pieces of a certificate carry their own colour type for the mark kind; the soundness theorem reads
the tables on the colours of the replica. An equivalence `σ : M' ≃ M` of mark colours transports the
frame (`IntervalFrame.comapMarks`) and the end readings (`EndReading.comapMarks`), with tables
renamed by `σ` on both marks.
-/

noncomputable section

namespace SymPlGH.Decision.Even

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']

/-- **The frame read on renamed mark colours.** -/
def IntervalFrame.comapMarks (F : IntervalFrame (K := K) M Hc) (σ : M' ≃ M) : IntervalFrame (K := K) M' Hc where
  τ := F.τ
  V := F.V
  r := F.r
  rr := F.rr
  readR i := (reindexLinearEquiv K K σ.symm (Equiv.refl _)).toLinearMap ∘ₗ F.readR i
  readRR i j := (reindexLinearEquiv K K (Equiv.prodCongr σ.symm (Equiv.refl _))
    (Equiv.prodCongr σ.symm (Equiv.refl _))).toLinearMap ∘ₗ F.readRR i j

/-- An entry of `(1 ⊗ g) X` is the sum over `y` of `g u y X (m, y) z`. -/
theorem markKron_mul_apply {Y U Z : Type} [Fintype Y] (g : Matrix U Y K) (X : Matrix (M × Y) Z K)
    (m : M) (u : U) (z : Z) :
    (((1 : Matrix M M K) ⊗ₖ g) * X) (m, u) z = ∑ y, g u y * X (m, y) z := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- An entry of `X (1 ⊗ g')ᵀ` is the sum over `y'` of `X z (m, y') g' u' y'`. -/
theorem mul_markKron_transpose_apply {Y' U' Z : Type} [Fintype Y'] (X : Matrix Z (M × Y') K)
    (g' : Matrix U' Y' K) (z : Z) (m : M) (u' : U') :
    (X * ((1 : Matrix M M K) ⊗ₖ g')ᵀ) z (m, u') = ∑ y', X z (m, y') * g' u' y' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, kronecker_apply, Matrix.one_apply, mul_ite,
    ite_mul, one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- Renaming the mark colours commutes with multiplying by `1 ⊗ g` on both sides. -/
theorem markKron_submatrix {Y Y' U U' : Type} [Fintype Y] [Fintype Y'] (σ : M' ≃ M)
    (g : Matrix U Y K) (g' : Matrix U' Y' K) (X : Matrix (M × Y) (M × Y') K) :
    (((1 : Matrix M M K) ⊗ₖ g) * X * ((1 : Matrix M M K) ⊗ₖ g')ᵀ).submatrix (Prod.map σ id) (Prod.map σ id) =
      ((1 : Matrix M' M' K) ⊗ₖ g) * X.submatrix (Prod.map σ id) (Prod.map σ id) *
        ((1 : Matrix M' M' K) ⊗ₖ g')ᵀ := by
  ext ⟨m, u⟩ ⟨m', u'⟩
  simp only [submatrix_apply, Prod.map_apply, id_eq, mul_markKron_transpose_apply, markKron_mul_apply]

/-- **End readings on renamed mark colours.** -/
theorem EndReading.comapMarks {N : NameData (K := K) Hc} {F : IntervalFrame (K := K) M Hc}
    {R : ∀ t, Set (Rule K F.V t)} (σ : M' ≃ M) {τ : Matrix M M K} (h : EndReading N F R τ) :
    EndReading N (F.comapMarks σ) R (τ.submatrix σ σ) := by
  cases h with
  | oneTree Δ₁ Δ₂ S g₁ g₂ hS hg₁ hg₂ =>
    have e := EndReading.oneTree (N := N) (F := F.comapMarks σ) (R := R) Δ₁ Δ₂
      (S.submatrix (Prod.map σ id) (Prod.map σ id)) g₁ g₂ (fun b c => ?_) hg₁ hg₂
    · convert e using 1
      ext m m'
      have := congrFun (congrFun (markKron_submatrix σ g₁ g₂ S) (m, ())) (m', ())
      simpa using this
    · obtain ⟨v, hv, hvS⟩ := hS b c
      refine ⟨v, hv, ?_⟩
      show reindex _ _ (F.readRR _ _ v) = _
      rw [hvS]
      simp only [comp₂]
      rw [← markKron_submatrix]
      ext; simp
  | twoTrees Δ₁ Δ₂ S₁ S₂ g h₁ h₂ hg =>
    have e := EndReading.twoTrees (N := N) (F := F.comapMarks σ) (R := R) Δ₁ Δ₂
      (S₁.submatrix σ id) (S₂.submatrix σ id) g (fun b => ?_) (fun c => ?_) hg
    · convert e using 1
      ext m m'
      simp [Matrix.mul_apply]
    · obtain ⟨v, hv, hvS⟩ := h₁ b
      exact ⟨v, hv, by show reindex _ _ (F.readR _ v) = _; rw [hvS]; ext; simp [Matrix.mul_apply]⟩
    · obtain ⟨v, hv, hvS⟩ := h₂ c
      exact ⟨v, hv, by show reindex _ _ (F.readR _ v) = _; rw [hvS]; ext; simp [Matrix.mul_apply]⟩
  | twoTreesSwap Δ₁ Δ₂ S₁ S₂ g h₁ h₂ hg =>
    have e := EndReading.twoTreesSwap (N := N) (F := F.comapMarks σ) (R := R) Δ₁ Δ₂
      (S₁.submatrix σ id) (S₂.submatrix σ id) g (fun b => ?_) (fun c => ?_) hg
    · convert e using 1
      ext m m'
      simp [Matrix.mul_apply]
    · obtain ⟨v, hv, hvS⟩ := h₁ b
      exact ⟨v, hv, by show reindex _ _ (F.readR _ v) = _; rw [hvS]; ext; simp [Matrix.mul_apply]⟩
    · obtain ⟨v, hv, hvS⟩ := h₂ c
      exact ⟨v, hv, by show reindex _ _ (F.readR _ v) = _; rw [hvS]; ext; simp [Matrix.mul_apply]⟩

end SymPlGH.Decision.Even
