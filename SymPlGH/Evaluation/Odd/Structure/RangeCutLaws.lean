module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# The laws of a range algebra cut by a commuting projection (Lemma 15.17)

The ordinary end cuts select the diagonal part: multiplication on either side by a block unit preserves loops,
so on opened copies these are commuting orthogonal projections, their product is one actual orthogonal projection,
and the product restricts to `J` (Lemma 15.17).

Let `e` be a self-adjoint idempotent with a product `M = s ((e ⊗ e) r e)` that is associative with a two-sided unit `u`
on the range of `e`, and let `P` be a self-adjoint idempotent commuting with `e` and fixing `u`. The cut range
`J = P e` is a self-adjoint idempotent (`cut_idem`, `cut_adj`) holding `u` (`cut_unit`). When the range of `J` is
closed under `r` (`(J ⊗ J) r J = (J ⊗ J) r e`), the cut product `s ((J ⊗ J) r J)` is `(J ⊗ J) M`
(`cutMul_eq`), supported on `J` (`cutMul_supp`), associative (`cutMul_assoc`) with the two-sided unit `u`
(`cutMul_unit_left`, `cutMul_unit_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {Dg : SymPlGH.MonoidalDagger K} {H : K} {e P J : H ⟶ H}

section Proj

variable (hJ : J = P ≫ e) (he : e ≫ e = e) (hP : P ≫ P = P) (hPe : P ≫ e = e ≫ P)
include hJ he hP hPe

/-- The cut range is idempotent. -/
theorem cut_idem : J ≫ J = J := by
  subst hJ
  calc (P ≫ e) ≫ (P ≫ e) = P ≫ ((e ≫ P) ≫ e) := by simp only [Category.assoc]
    _ = P ≫ ((P ≫ e) ≫ e) := by rw [hPe]
    _ = (P ≫ P) ≫ (e ≫ e) := by simp only [Category.assoc]
    _ = P ≫ e := by rw [hP, he]

/-- The cut range absorbs `e` on the right. -/
theorem cut_e : J ≫ e = J := by
  subst hJ
  rw [Category.assoc, he]

/-- The cut range absorbs `e` on the left. -/
theorem e_cut : e ≫ J = J := by
  subst hJ
  rw [← Category.assoc, ← hPe, Category.assoc, he]

end Proj

/-- The cut range is self-adjoint. -/
theorem cut_adj (hJ : J = P ≫ e) (hea : Dg.adjoint e = e) (hPa : Dg.adjoint P = P) (hPe : P ≫ e = e ≫ P) :
    Dg.adjoint J = J := by
  subst hJ
  rw [Dg.adjoint_comp, hea, hPa, hPe]

/-- The cut range holds a unit fixed by `e` and by `P`. -/
theorem cut_unit (hJ : J = P ≫ e) {u : 𝟙_ K ⟶ H} (hu : u ≫ e = u) (huP : u ≫ P = u) : u ≫ J = u := by
  subst hJ
  rw [← Category.assoc, huP, hu]

section Mul

variable {r : H ⊗ H ⟶ H} {s : ℂ}
  (hJ : J = P ≫ e) (he : e ≫ e = e) (hP : P ≫ P = P) (hPe : P ≫ e = e ≫ P)
  (hclose : (J ⊗ₘ J) ≫ r ≫ J = (J ⊗ₘ J) ≫ r ≫ e)
include hJ he hP hPe hclose

/-- **The cut product is the product after the cut on both inputs**: `s ((J ⊗ J) r J) = (J ⊗ J) M`. -/
theorem cutMul_eq : s • ((J ⊗ₘ J) ≫ r ≫ J) = (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
  have hJe := cut_e hJ he hP hPe
  rw [Linear.comp_smul, hclose, ← Category.assoc (J ⊗ₘ J) (e ⊗ₘ e), tensorHom_comp_tensorHom, hJe]

/-- The cut product followed by the cut is the cut product. -/
theorem cutMul_cut : ((J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e))) ≫ J = (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
  have hJJ := cut_idem hJ he hP hPe
  rw [← cutMul_eq hJ he hP hPe hclose, Linear.smul_comp, Category.assoc, Category.assoc, hJJ]

/-- **The cut product is associative.** -/
theorem cutMul_assoc
    (hassoc : ((s • ((e ⊗ₘ e) ≫ r ≫ e)) ▷ H) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) =
      (α_ H H H).hom ≫ (H ◁ (s • ((e ⊗ₘ e) ≫ r ≫ e))) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e))) :
    (((J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e))) ▷ H) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) =
      (α_ H H H).hom ≫ (H ◁ ((J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)))) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
  set M := s • ((e ⊗ₘ e) ≫ r ≫ e) with hM
  have hMJ := cutMul_cut hJ he hP hPe hclose (s := s)
  rw [← hM] at hMJ
  have hL : (((J ⊗ₘ J) ≫ M) ▷ H) ≫ (J ⊗ₘ J) = ((J ⊗ₘ J) ⊗ₘ J) ≫ (M ▷ H) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hMJ, Category.id_comp,
      Category.comp_id]
  have hR : (H ◁ ((J ⊗ₘ J) ≫ M)) ≫ (J ⊗ₘ J) = (J ⊗ₘ (J ⊗ₘ J)) ≫ (H ◁ M) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hMJ, Category.id_comp,
      Category.comp_id]
  calc (((J ⊗ₘ J) ≫ M) ▷ H) ≫ (J ⊗ₘ J) ≫ M = ((J ⊗ₘ J) ⊗ₘ J) ≫ (M ▷ H) ≫ M := by
        rw [← Category.assoc, hL, Category.assoc]
    _ = ((J ⊗ₘ J) ⊗ₘ J) ≫ (α_ H H H).hom ≫ (H ◁ M) ≫ M := by rw [hassoc]
    _ = (α_ H H H).hom ≫ (J ⊗ₘ (J ⊗ₘ J)) ≫ (H ◁ M) ≫ M := by
        rw [← Category.assoc, associator_naturality, Category.assoc]
    _ = (α_ H H H).hom ≫ (H ◁ ((J ⊗ₘ J) ≫ M)) ≫ (J ⊗ₘ J) ≫ M := by
        rw [← Category.assoc (H ◁ _), hR, Category.assoc]

/-- **The unit is a left unit of the cut product on the cut range.** -/
theorem cutMul_unit_left {u : 𝟙_ K ⟶ H} (huJ : u ≫ J = u)
    (hunit : (λ_ H).inv ≫ (u ▷ H) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) = e) :
    (λ_ H).inv ≫ (u ▷ H) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) = J := by
  have hJe := e_cut hJ he hP hPe
  have h1 : (u ▷ H) ≫ (J ⊗ₘ J) = (𝟙_ K ◁ J) ≫ (u ▷ H) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← comp_whiskerRight, huJ, whisker_exchange]
  calc (λ_ H).inv ≫ (u ▷ H) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e))
      = ((λ_ H).inv ≫ (𝟙_ K ◁ J)) ≫ (u ▷ H) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
        rw [← Category.assoc (u ▷ H), h1]
        simp only [Category.assoc]
    _ = J ≫ (λ_ H).inv ≫ (u ▷ H) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
        rw [← leftUnitor_inv_naturality, Category.assoc]
    _ = J := by rw [hunit, cut_e hJ he hP hPe]

/-- **The unit is a right unit of the cut product on the cut range.** -/
theorem cutMul_unit_right {u : 𝟙_ K ⟶ H} (huJ : u ≫ J = u)
    (hunit : (ρ_ H).inv ≫ (H ◁ u) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) = e) :
    (ρ_ H).inv ≫ (H ◁ u) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) = J := by
  have h1 : (H ◁ u) ≫ (J ⊗ₘ J) = (J ▷ 𝟙_ K) ≫ (H ◁ u) := by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← whiskerLeft_comp, huJ, ← whisker_exchange]
  calc (ρ_ H).inv ≫ (H ◁ u) ≫ (J ⊗ₘ J) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e))
      = ((ρ_ H).inv ≫ (J ▷ 𝟙_ K)) ≫ (H ◁ u) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
        rw [← Category.assoc (H ◁ u), h1]
        simp only [Category.assoc]
    _ = J ≫ (ρ_ H).inv ≫ (H ◁ u) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) := by
        rw [← rightUnitor_inv_naturality, Category.assoc]
    _ = J := by rw [hunit, cut_e hJ he hP hPe]

end Mul

/-- The cut product is supported on the cut range. -/
theorem cutMul_supp {r : H ⊗ H ⟶ H} {s : ℂ} (hJJ : J ≫ J = J) :
    (J ⊗ₘ J) ≫ (s • ((J ⊗ₘ J) ≫ r ≫ J)) ≫ J = s • ((J ⊗ₘ J) ≫ r ≫ J) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, Category.assoc, hJJ, ← Category.assoc (J ⊗ₘ J),
    tensorHom_comp_tensorHom, hJJ]

section Named

variable {r : H ⊗ H ⟶ H} {s : ℂ} {Mc M : H ⊗ H ⟶ H}
  (hMc : Mc = s • ((J ⊗ₘ J) ≫ r ≫ J)) (hMd : M = s • ((e ⊗ₘ e) ≫ r ≫ e))
  (hJ : J = P ≫ e) (he : e ≫ e = e) (hP : P ≫ P = P) (hPe : P ≫ e = e ≫ P)
  (hclose : (J ⊗ₘ J) ≫ r ≫ J = (J ⊗ₘ J) ≫ r ≫ e)
include hMc hMd hJ he hP hPe hclose

/-- The cut product `Mc` is `(J ⊗ J) M` (named form of `cutMul_eq`). -/
theorem cutMul_eq' : Mc = (J ⊗ₘ J) ≫ M := by
  subst hMc hMd
  exact cutMul_eq hJ he hP hPe hclose

/-- The cut product is associative (named form of `cutMul_assoc`). -/
theorem cutMul_assoc' (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M) :
    (Mc ▷ H) ≫ Mc = (α_ H H H).hom ≫ (H ◁ Mc) ≫ Mc := by
  rw [cutMul_eq' hMc hMd hJ he hP hPe hclose]
  subst hMd
  exact cutMul_assoc hJ he hP hPe hclose hassoc

/-- The unit is a left unit of the cut product (named form). -/
theorem cutMul_unit_left' {u : 𝟙_ K ⟶ H} (huJ : u ≫ J = u) (hunit : (λ_ H).inv ≫ (u ▷ H) ≫ M = e) :
    (λ_ H).inv ≫ (u ▷ H) ≫ Mc = J := by
  rw [cutMul_eq' hMc hMd hJ he hP hPe hclose]
  subst hMd
  exact cutMul_unit_left hJ he hP hPe hclose huJ hunit

/-- The unit is a right unit of the cut product (named form). -/
theorem cutMul_unit_right' {u : 𝟙_ K ⟶ H} (huJ : u ≫ J = u) (hunit : (ρ_ H).inv ≫ (H ◁ u) ≫ M = e) :
    (ρ_ H).inv ≫ (H ◁ u) ≫ Mc = J := by
  rw [cutMul_eq' hMc hMd hJ he hP hPe hclose]
  subst hMd
  exact cutMul_unit_right hJ he hP hPe hclose huJ hunit

end Named

/-- The cut product is supported on the cut range (named form). -/
theorem cutMul_supp' {r : H ⊗ H ⟶ H} {s : ℂ} {Mc : H ⊗ H ⟶ H} (hMc : Mc = s • ((J ⊗ₘ J) ≫ r ≫ J))
    (hJJ : J ≫ J = J) : (J ⊗ₘ J) ≫ Mc ≫ J = Mc := by
  subst hMc
  exact cutMul_supp hJJ

/-- **A projection commuting with the range projection of an isometry cuts the conjugated map on the inside**:
`i† (i (P (i† Y i)) i†) i = P (i† Y i)` when `i i† = 1` and `P` commutes with `i† i`. -/
theorem conj_cut_eq {A U : K} (i : A ⟶ U) (hi : i ≫ Dg.adjoint i = 𝟙 A) (Y : A ⟶ A) (P : U ⟶ U)
    (hPQ : (Dg.adjoint i ≫ i) ≫ P = P ≫ Dg.adjoint i ≫ i) :
    Dg.adjoint i ≫ (i ≫ (P ≫ (Dg.adjoint i ≫ Y ≫ i)) ≫ Dg.adjoint i) ≫ i = P ≫ (Dg.adjoint i ≫ Y ≫ i) := by
  have h3 : ∀ {Z : K} (g : A ⟶ Z), i ≫ Dg.adjoint i ≫ g = g := fun g => by
    rw [← Category.assoc, hi, Category.id_comp]
  simp only [Category.assoc]
  rw [h3, reassoc_of% hPQ, h3]

end SymPlGH.Evaluation.Odd.Structure
