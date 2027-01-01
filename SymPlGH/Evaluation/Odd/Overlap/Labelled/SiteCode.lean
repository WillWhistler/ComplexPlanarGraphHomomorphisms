module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineBasis
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.ProductBasis

/-!
# The line code of the ordered products of a site

See Section 15.

For homogeneous unitaries the product of two lines is carried by `lineMul`
(`A ⊗ B ⊗ X ⊗ Y ↦ A X^Γ ⊗ Y^Γ B`) to the line of the product, the two grading signs cancelling
(`lineMul_lineVec`). So the code projection of the products `u_a v_b` is
`n² · lineMul (Q_u ⊗ Q_v) lineMul^*` (`codeP_mul`), and the code of the ordered products of the
line bases of the factors of a site is actual when the code of every factor is
(`codeP_prodU_mem`); a factor without lines contributes the unit line, whose code is actual
(`codeP_one_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet} {t : Fin S.types}

/-- The code projection of a family of lines indexed by a finite type. -/
def codeP {D : Type} [Fintype D] (u : D → SiteMat S t) : SiteMatrix ℂ S [t, t] [t, t] :=
  Matrix.of fun y z => ∑ a, lineVec (u a) y * star (lineVec (u a) z) / trace ((u a)ᴴ * u a) ^ 2

/-- The code projection is unchanged by reindexing the lines. -/
theorem codeP_equiv {D D' : Type} [Fintype D] [Fintype D'] (e : D' ≃ D) (u : D → SiteMat S t) :
    codeP (u ∘ e) = codeP u := by
  ext y z
  simp only [codeP, Matrix.of_apply, Function.comp_apply]
  exact e.sum_comp (fun a => lineVec (u a) y * star (lineVec (u a) z) / trace ((u a)ᴴ * u a) ^ 2)

/-- The spin dimension as a complex number. -/
abbrev nC (t : Fin S.types) : ℂ := (Fintype.card (Fin (S.spin t)) : ℂ)

/-- For a family of unitaries, the code projection is the normalised sum of the projections onto
    their line vectors. -/
theorem codeP_unitary {D : Type} [Fintype D] (u : D → SiteMat S t)
    (hu : ∀ a, (u a)ᴴ * u a = 1) :
    codeP u = (nC t ^ 2)⁻¹ • ∑ a, vecMulVec (lineVec (u a)) (star (lineVec (u a))) := by
  ext y z
  simp only [codeP, Matrix.of_apply, hu, trace_one, Matrix.smul_apply, Matrix.sum_apply,
    vecMulVec_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_eq_inv_mul]

/-- Conjugation commutes with the vector Kronecker product. -/
theorem star_vkron {X X' : List (Fin S.types)} (x : WordSiteIdx S X → ℂ)
    (y : WordSiteIdx S X' → ℂ) : star (vkron x y) = vkron (star x) (star y) := by
  funext z
  simp only [vkron, Pi.star_apply, star_mul']

/-- The site Kronecker product of rank-one maps is a rank-one map. -/
theorem siteKron_vecMulVec {X X' Y Y' : List (Fin S.types)} (x : WordSiteIdx S Y → ℂ)
    (y : WordSiteIdx S X → ℂ) (x' : WordSiteIdx S Y' → ℂ) (y' : WordSiteIdx S X' → ℂ) :
    siteKron (vecMulVec x y) (vecMulVec x' y') = vecMulVec (vkron x x') (vkron y y') := by
  ext p q
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, vecMulVec_apply, vkron]
  ring

/-- The site Kronecker product distributes over sums in the first factor. -/
theorem siteKron_sum_left {X X' Y Y' : List (Fin S.types)} {ι : Type} (s : Finset ι)
    (f : ι → SiteMatrix ℂ S X Y) (g : SiteMatrix ℂ S X' Y') :
    siteKron (∑ i ∈ s, f i) g = ∑ i ∈ s, siteKron (f i) g := by
  ext p q
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The site Kronecker product distributes over sums in the second factor. -/
theorem siteKron_sum_right {X X' Y Y' : List (Fin S.types)} {ι : Type} (s : Finset ι)
    (f : SiteMatrix ℂ S X Y) (g : ι → SiteMatrix ℂ S X' Y') :
    siteKron f (∑ i ∈ s, g i) = ∑ i ∈ s, siteKron f (g i) := by
  ext p q
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The site Kronecker product is homogeneous in the first factor. -/
theorem siteKron_smul_left {X X' Y Y' : List (Fin S.types)} (c : ℂ) (f : SiteMatrix ℂ S X Y)
    (g : SiteMatrix ℂ S X' Y') : siteKron (c • f) g = c • siteKron f g := by
  ext p q
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The site Kronecker product is homogeneous in the second factor. -/
theorem siteKron_smul_right {X X' Y Y' : List (Fin S.types)} (c : ℂ) (f : SiteMatrix ℂ S X Y)
    (g : SiteMatrix ℂ S X' Y') : siteKron f (c • g) = c • siteKron f g := by
  ext p q
  simp only [siteKron, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Conjugating the outer product `x x*` by `M` gives the outer product of `M x`. -/
theorem mul_vecMulVec_mul {m k : Type} [Fintype k] (M : Matrix m k ℂ) (x : k → ℂ) :
    M * vecMulVec x (star x) * Mᴴ = vecMulVec (M *ᵥ x) (star (M *ᵥ x)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

/-- **The product of two lines**: for homogeneous `x`, `y` the line of `x ⊗ y` goes to the line
of `x y`, the grading signs cancelling. -/
theorem lineMul_lineVec {e f : ZMod 2} {x y : SiteMat S t}
    (hx : Algebra.Super.IsHom (sitePar S t) e x) (hy : Algebra.Super.IsHom (sitePar S t) f y) :
    lineMul t *ᵥ vkron (X := [t, t]) (X' := [t, t]) (lineVec x) (lineVec y) = lineVec (x * y) := by
  rw [lineVec_eq, lineVec_eq, lineMul_apply _ _ _ _ hx.conjTranspose, gconj_hom hy,
    gconj_hom hy.conjTranspose, Matrix.mul_smul, Matrix.smul_mul, vecOf_smul, vecOf_smul,
    vkron_smul_left, vkron_smul_right, smul_smul, Algebra.Super.sgn_mul_self, one_smul,
    lineVec_eq, conjTranspose_mul]

/-- **The code of the products** of two families of homogeneous unitaries. -/
theorem codeP_mul {D E : Type} [Fintype D] [Fintype E] (u : D → SiteMat S t) (v : E → SiteMat S t)
    (hu : ∀ a, (u a)ᴴ * u a = 1) (hv : ∀ b, (v b)ᴴ * v b = 1) (du : D → ZMod 2)
    (dv : E → ZMod 2) (hdu : ∀ a, Algebra.Super.IsHom (sitePar S t) (du a) (u a))
    (hdv : ∀ b, Algebra.Super.IsHom (sitePar S t) (dv b) (v b)) (hn : nC t ≠ 0) :
    codeP (fun p : D × E => u p.1 * v p.2) = (nC t ^ 2) •
      mulW (B := WordSiteIdx S [t, t, t, t])
        (mulW (B := WordSiteIdx S [t, t, t, t]) (lineMul t) (siteKron (codeP u) (codeP v)))
        (lineMul t)ᴴ := by
  have huv : ∀ p : D × E, (u p.1 * v p.2)ᴴ * (u p.1 * v p.2) = 1 := fun p =>
    ShiftClock.unitary_mul (hu p.1) (hv p.2)
  have hk : siteKron (∑ a, vecMulVec (lineVec (u a)) (star (lineVec (u a))))
      (∑ b, vecMulVec (lineVec (v b)) (star (lineVec (v b)))) =
      ∑ a, ∑ b, vecMulVec (vkron (X := [t, t]) (X' := [t, t]) (lineVec (u a)) (lineVec (v b)))
        (star (vkron (X := [t, t]) (X' := [t, t]) (lineVec (u a)) (lineVec (v b)))) := by
    rw [siteKron_sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [siteKron_sum_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [siteKron_vecMulVec, star_vkron]
  rw [codeP_unitary _ huv, codeP_unitary u hu, codeP_unitary v hv, siteKron_smul_left,
    siteKron_smul_right, hk]
  rw [Fintype.sum_prod_type, mulW, mulW, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul, smul_smul]
  have hcoef : nC t ^ 2 * (nC t ^ 2)⁻¹ * (nC t ^ 2)⁻¹ = (nC t ^ 2)⁻¹ := by
    field_simp
  rw [hcoef]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_vecMulVec_mul, lineMul_lineVec (hdu a) (hdv b)]

/-- The vector of the unit line: the tensor of the two site units. -/
theorem lineVec_one (y : WordSiteIdx S [t, t]) :
    lineVec (1 : SiteMat S t) y = siteKron (siteUnit t : SiteMatrix ℂ S [] [t])
      (siteUnit t : SiteMatrix ℂ S [] [t]) y () := by
  simp only [lineVec, siteKron, submatrix_apply, kroneckerMap_apply, siteUnit, Matrix.of_apply,
    Matrix.one_apply]
  change (if y.1.1 = y.1.2 then (1 : ℂ) else 0) * star (if y.2.1.2 = y.2.1.1 then (1 : ℂ) else 0) =
    (if y.1.1 = y.1.2 then 1 else 0) * (if y.2.1.1 = y.2.1.2 then 1 else 0)
  by_cases h1 : y.1.1 = y.1.2 <;> by_cases h2 : y.2.1.1 = y.2.1.2 <;>
    simp [h1, h2, eq_comm]

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)

/-- Line multiplication is an actual map. -/
theorem lineMul_mem' : lineMul t ∈ CActual C [t, t, t, t] [t, t] := by
  have hA : swapA t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) (CActual.siteSwap_mem C t t))
      (CActual.one_mem C [t])
  have hB : swapB t ∈ CActual C [t, t, t, t] [t, t, t, t] :=
    CActual.kron_mem C (CActual.one_mem C [t, t]) (CActual.siteSwap_mem C t t)
  exact CActual.mul_mem C (CActual.kron_mem C (CActual.siteMul_mem C t) (CActual.siteMul_mem C t))
    (CActual.mul_mem C hB hA)

/-- **The code of the unit line is actual.** -/
theorem codeP_one_mem {D : Type} [Fintype D] (hD : Fintype.card D = 1) (hn : nC t ≠ 0) :
    codeP (fun _ : D => (1 : SiteMat S t)) ∈ CActual C [t, t] [t, t] := by
  obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp hD
  have hU : siteKron (siteUnit t : SiteMatrix ℂ S [] [t]) (siteUnit t : SiteMatrix ℂ S [] [t]) ∈
      CActual C [] [t, t] :=
    CActual.kron_mem C (CActual.siteUnit_mem C t) (CActual.siteUnit_mem C t)
  have hUU := CActual.mul_mem C hU (CActual.adj_mem C hU)
  have heq : codeP (fun _ : D => (1 : SiteMat S t)) = (nC t ^ 2)⁻¹ •
      mulW (B := WordSiteIdx S []) (siteKron (siteUnit t : SiteMatrix ℂ S [] [t])
        (siteUnit t : SiteMatrix ℂ S [] [t]))
        (siteKron (siteUnit t : SiteMatrix ℂ S [] [t]) (siteUnit t : SiteMatrix ℂ S [] [t]))ᴴ := by
    rw [codeP_unitary _ (fun _ => by rw [conjTranspose_one, Matrix.mul_one])]
    rw [Finset.sum_eq_single a₀ (fun b _ hb => absurd (ha₀ b) hb) (fun h => absurd
      (Finset.mem_univ a₀) h)]
    congr 1
    ext y z
    simp only [vecMulVec_apply, Pi.star_apply, mulW, Matrix.mul_apply, conjTranspose_apply, lineVec_one]
    show _ = ∑ j : Unit, _
    rw [Fintype.sum_unique]
  rw [heq]
  exact CActual.smul_mem C hUU (inv_ne_zero (pow_ne_zero 2 hn))

/-- **The code of the ordered products of factor bases is actual** when every factor code is. -/
theorem codeP_prodU_mem (hn : nC t ≠ 0) : ∀ (m : ℕ)
    (X : Fin m → Algebra.Super.GradedStarSub (sitePar S t)) (B : ∀ i, FactorBasis (X i)),
    (∀ i, codeP (B i).u ∈ CActual C [t, t] [t, t]) → codeP (prodU B) ∈ CActual C [t, t] [t, t]
  | 0, X, B, _ => by
    have h1 : prodU B = fun _ => 1 := by
      funext g; simp [prodU]
    rw [h1]
    exact codeP_one_mem C (by simp) hn
  | m + 1, X, B, h => by
    have hrest := codeP_prodU_mem hn m (fun i => X i.succ) (fun i => B i.succ)
      (fun i => h i.succ)
    have hcomp : prodU B ∘ Fin.consEquiv (fun i => (B i).D) =
        fun p : (B 0).D × ((i : Fin m) → (B i.succ).D) =>
          (B 0).u p.1 * prodU (fun i => B i.succ) p.2 := by
      funext p
      simp only [Function.comp_apply, prodU, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ,
        List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    rw [← codeP_equiv (Fin.consEquiv fun i => (B i).D), hcomp,
      codeP_mul (B 0).u (prodU fun i => B i.succ) (B 0).unitary (fun g => prod_unitary m _ fun i => (B i.succ).unitary (g i))
        (B 0).deg (prodDeg fun i => B i.succ) (B 0).homogeneous
        (fun g => prod_isHom m _ _ fun i => (B i.succ).homogeneous (g i)) hn]
    exact CActual.smul_mem C (CActual.mul_mem C (CActual.mul_mem C (lineMul_mem' C)
      (CActual.kron_mem C (h 0) hrest)) (CActual.adj_mem C (lineMul_mem' C)))
      (pow_ne_zero 2 hn)

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
