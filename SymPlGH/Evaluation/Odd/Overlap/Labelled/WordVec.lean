module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements
public import SymPlGH.Util.SharedFacts

/-!
# Product vectors on concatenated words of sites

Lemma 15.21 (the actual diagrams of (d) are evaluated on product vectors).

`vkron x y` is the vector of the concatenated word `X ++ X'` with coordinates `x(z₁) y(z₂)`. The
tensor product of tensors acts factorwise on it (`siteKron_mulVec_vkron`), the inner product
factorises (`dot_vkron`), and two tensors agreeing on product vectors are equal
(`ext_vkron`). On one site, `vecOf h` is the vector of the matrix `h`; the product, the unit and
the trace of the site act by matrix product, identity and trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open Structure

variable {S : SiteAlphabet}

/-- An `if` with a true condition is its first branch. -/
alias if_true_of' := SymPlGH.Shared.if_true_of'

/-- An `if` with a false condition is its second branch. -/
alias if_false_of' := SymPlGH.Shared.if_false_of'

/-- The product vector of two vectors on concatenated words. -/
def vkron {X X' : List (Fin S.types)} (x : WordSiteIdx S X → ℂ) (y : WordSiteIdx S X' → ℂ) :
    WordSiteIdx S (X ++ X') → ℂ :=
  fun z => x (siteAppendEquiv S X X' z).1 * y (siteAppendEquiv S X X' z).2

/-- The site Kronecker product acts factorwise on vector Kronecker products. -/
theorem siteKron_mulVec_vkron {X Y X' Y' : List (Fin S.types)} (f : SiteMatrix ℂ S X Y)
    (g : SiteMatrix ℂ S X' Y') (x : WordSiteIdx S X → ℂ) (y : WordSiteIdx S X' → ℂ) :
    siteKron f g *ᵥ vkron x y = vkron (f *ᵥ x) (g *ᵥ y) := by
  funext z
  simp only [mulVec, dotProduct, vkron, siteKron, submatrix_apply, kroneckerMap_apply]
  rw [← (siteAppendEquiv S X X').symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

/-- The inner product of vector Kronecker products is the product of the inner products. -/
theorem dot_vkron {X X' : List (Fin S.types)} (x x' : WordSiteIdx S X → ℂ)
    (y y' : WordSiteIdx S X' → ℂ) :
    star (vkron x y) ⬝ᵥ vkron x' y' = (star x ⬝ᵥ x') * (star y ⬝ᵥ y') := by
  simp only [dotProduct, vkron, Pi.star_apply, star_mul]
  rw [← (siteAppendEquiv S X X').symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

/-- A basis vector on a concatenated word is the Kronecker product of the basis vectors of its two
    parts. -/
theorem single_eq_vkron {X X' : List (Fin S.types)} (z : WordSiteIdx S (X ++ X')) :
    (Pi.single z 1 : WordSiteIdx S (X ++ X') → ℂ) =
      vkron (Pi.single (siteAppendEquiv S X X' z).1 1) (Pi.single (siteAppendEquiv S X X' z).2 1) := by
  funext z'
  simp only [vkron, Pi.single_apply]
  by_cases h : z' = z
  · subst h; simp
  · have : siteAppendEquiv S X X' z' ≠ siteAppendEquiv S X X' z := fun e =>
      h ((siteAppendEquiv S X X').injective e)
    simp only [h, ↓reduceIte]
    by_cases h1 : (siteAppendEquiv S X X' z').1 = (siteAppendEquiv S X X' z).1
    · have h2 : (siteAppendEquiv S X X' z').2 ≠ (siteAppendEquiv S X X' z).2 :=
        fun e => this (Prod.ext h1 e)
      simp [h2]
    · simp [h1]

/-- Matrices agreeing on all vector Kronecker products are equal. -/
theorem ext_vkron {X X' : List (Fin S.types)} {Y : Type} [Fintype Y]
    {A B : Matrix Y (WordSiteIdx S (X ++ X')) ℂ}
    (h : ∀ x y, A *ᵥ vkron x y = B *ᵥ vkron x y) : A = B := by
  ext i z
  have := congrFun (h (Pi.single (siteAppendEquiv S X X' z).1 1)
    (Pi.single (siteAppendEquiv S X X' z).2 1)) i
  rw [← single_eq_vkron] at this
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- The vector of a matrix of the site. -/
def vecOf {t : Fin S.types} (h : SiteMat S t) : WordSiteIdx S [t] → ℂ := fun y => h y.1.1 y.1.2

/-- The inner product of vectorized matrices is the trace pairing. -/
theorem dot_vecOf {t : Fin S.types} (h h' : SiteMat S t) :
    star (vecOf h) ⬝ᵥ vecOf h' = trace (hᴴ * h') := by
  simp only [dotProduct, vecOf, Pi.star_apply, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [show (Finset.univ : Finset (WordSiteIdx S [t])) = Finset.univ from rfl]
  change ∑ y : (Fin (S.spin t) × Fin (S.spin t)) × Unit, _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The vector Kronecker product is homogeneous in its first argument. -/
theorem vkron_smul_left {X X' : List (Fin S.types)} (c : ℂ) (x : WordSiteIdx S X → ℂ)
    (y : WordSiteIdx S X' → ℂ) : vkron (c • x) y = c • vkron x y := by
  funext z; simp [vkron, mul_assoc]

/-- The vector Kronecker product is homogeneous in its second argument. -/
theorem vkron_smul_right {X X' : List (Fin S.types)} (c : ℂ) (x : WordSiteIdx S X → ℂ)
    (y : WordSiteIdx S X' → ℂ) : vkron x (c • y) = c • vkron x y := by
  funext z; simp only [vkron, Pi.smul_apply, smul_eq_mul]; ring

/-- The vector Kronecker product distributes over sums in its first argument. -/
theorem vkron_sum_left {X X' : List (Fin S.types)} {ι : Type} (s : Finset ι)
    (x : ι → WordSiteIdx S X → ℂ) (y : WordSiteIdx S X' → ℂ) :
    vkron (∑ i ∈ s, x i) y = ∑ i ∈ s, vkron (x i) y := by
  funext z; simp [vkron, Finset.sum_apply, Finset.sum_mul]

/-- The vector Kronecker product distributes over sums in its second argument. -/
theorem vkron_sum_right {X X' : List (Fin S.types)} {ι : Type} (s : Finset ι)
    (x : WordSiteIdx S X → ℂ) (y : ι → WordSiteIdx S X' → ℂ) :
    vkron x (∑ i ∈ s, y i) = ∑ i ∈ s, vkron x (y i) := by
  funext z; simp [vkron, Finset.sum_apply, Finset.mul_sum]

/-- A product vector with a nonzero first factor determines its second factor. -/
theorem vkron_right_inj {X X' : List (Fin S.types)} {x : WordSiteIdx S X → ℂ}
    (hx : x ≠ 0) {y y' : WordSiteIdx S X' → ℂ} (h : vkron x y = vkron x y') : y = y' := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push Not at hc; exact hx (funext hc)
  funext q
  have := congrFun h ((siteAppendEquiv S X X').symm (p, q))
  simp only [vkron, Equiv.apply_symm_apply] at this
  exact mul_left_cancel₀ hp this

/-- Left multiplication on the site, as an endomorphism of the vector space of the site. -/
def Lmat {t : Fin S.types} (h : SiteMat S t) : SiteMatrix ℂ S [t] [t] :=
  Matrix.of fun y z => h y.1.1 z.1.1 * if y.1.2 = z.1.2 then 1 else 0

/-- The matrix of a vector of the site. -/
def matOfVec {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : SiteMat S t :=
  Matrix.of fun a b => v ((a, b), ())

/-- Vectorizing the matrix of a vector returns the vector. -/
theorem vecOf_matOfVec {t : Fin S.types} (v : WordSiteIdx S [t] → ℂ) : vecOf (matOfVec v) = v := by
  funext y; rfl

/-- A sum over site indices of a one-letter word is a double sum over the spin coordinates. -/
theorem sum_site {t : Fin S.types} {M : Type} [AddCommMonoid M] (f : WordSiteIdx S [t] → M) :
    ∑ y, f y = ∑ a, ∑ b, f ((a, b), ()) := by
  change ∑ y : (Fin (S.spin t) × Fin (S.spin t)) × Unit, f y = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp

/-- The left multiplication matrix of `h` acts on vectors as left multiplication by `h`. -/
theorem Lmat_mulVec {t : Fin S.types} (h : SiteMat S t) (v : WordSiteIdx S [t] → ℂ) :
    Lmat h *ᵥ v = vecOf (h * matOfVec v) := by
  funext y
  simp only [mulVec, dotProduct, Lmat, Matrix.of_apply, vecOf, Matrix.mul_apply, matOfVec]
  rw [sum_site]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y.1.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The adjoint of a left multiplication matrix is the left multiplication matrix of the adjoint. -/
theorem Lmat_conjTranspose {t : Fin S.types} (h : SiteMat S t) : (Lmat h)ᴴ = Lmat hᴴ := by
  ext y z
  simp only [Lmat, conjTranspose_apply, Matrix.of_apply, star_mul, conjTranspose_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Left multiplication matrices multiply as their arguments. -/
theorem Lmat_mul {t : Fin S.types} (h h' : SiteMat S t) : Lmat h * Lmat h' = Lmat (h * h') := by
  ext y z
  simp only [Matrix.mul_apply, Lmat, Matrix.of_apply]
  rw [sum_site]
  rw [Finset.sum_comm, Finset.sum_eq_single y.1.2]
  · simp only [ite_true, mul_one]
    split_ifs with hz
    · simp
    · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

/-- The site multiplication sends the tensor of two vectorized matrices to the vectorized product. -/
theorem siteMul_vkron {t : Fin S.types} (h h' : SiteMat S t) :
    (siteMul t : SiteMatrix ℂ S [t, t] [t]) *ᵥ vkron (vecOf h) (vecOf h') = vecOf (h * h') := by
  funext y
  simp only [mulVec, dotProduct]
  change ∑ z : ((Fin (S.spin t) × Fin (S.spin t)) × ((Fin (S.spin t) × Fin (S.spin t)) × Unit)),
    _ = _
  simp only [Fintype.sum_prod_type, vecOf, siteMul, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y.1.1]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c, Finset.sum_eq_single y.1.2]
    · simp only [and_self, ite_true, one_mul, Fintype.univ_unit, Finset.sum_singleton]
      rfl
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro e _; simp [hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro e _
    simp [Ne.symm ha]
  · simp

/-- The site trace sends a vectorised matrix to its trace. -/
theorem siteTrace_vecOf {t : Fin S.types} (h : SiteMat S t) :
    (siteTrace t : SiteMatrix ℂ S [t] []) *ᵥ vecOf h = fun _ => trace h := by
  funext u
  simp only [mulVec, dotProduct, siteTrace, Matrix.of_apply, vecOf, trace, diag_apply]
  rw [sum_site]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The line vector of `u` is the tensor of the vectorizations of `u` and `uᴴ`. -/
theorem lineVec_eq {t : Fin S.types} (u : SiteMat S t) :
    lineVec u = vkron (vecOf u) (vecOf uᴴ) := by
  funext y; rfl

/-! ## The contraction of the middle legs -/

/-- The Kronecker product of a one-letter vector with a scalar on the empty word is scalar
    multiplication. -/
theorem vkron_t_nil {t : Fin S.types} (x : WordSiteIdx S [t] → ℂ) (c : ℂ) :
    vkron (X := [t]) (X' := []) x (fun _ => c) = c • x := by
  funext ⟨y, ⟨⟩⟩
  change x (y, ()) * c = c * x (y, ())
  ring

/-- `Tr ∘ m` on two legs of the site. -/
def trm (t : Fin S.types) : SiteMatrix ℂ S [t, t] [] :=
  (siteTrace t : SiteMatrix ℂ S [t] []) * (siteMul t : SiteMatrix ℂ S [t, t] [t])

/-- The trace multiplication sends the Kronecker product of vectorised `x` and `y` to `tr (x y)`. -/
theorem trm_vkron {t : Fin S.types} (x y : SiteMat S t) :
    trm t *ᵥ vkron (vecOf x) (vecOf y) = fun _ => trace (x * y) := by
  rw [trm, ← mulVec_mulVec, siteMul_vkron, siteTrace_vecOf]

/-- The contraction `1 ⊗ (Tr ∘ m) ⊗ 1` of the middle legs of `[t, t, t, t]`. -/
def compM (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t] :=
  siteKron (siteKron (1 : SiteMatrix ℂ S [t] [t]) (trm t)) (1 : SiteMatrix ℂ S [t] [t])

/-- Reassociation of a four-fold vector Kronecker product. -/
theorem reassoc4 {t : Fin S.types} (p q r s : WordSiteIdx S [t] → ℂ) :
    vkron (X := [t, t]) (X' := [t, t]) (vkron p q) (vkron r s) =
      vkron (X := [t] ++ [t, t]) (X' := [t]) (vkron (X := [t]) (X' := [t, t]) p (vkron q r)) s := by
  funext ⟨y₁, y₂, y₃, y₄, ⟨⟩⟩
  change p (y₁, ()) * q (y₂, ()) * (r (y₃, ()) * s (y₄, ())) =
    p (y₁, ()) * (q (y₂, ()) * r (y₃, ())) * s (y₄, ())
  ring

/-- The composition matrix applied to a tensor of four vectorized matrices. -/
theorem compM_lines {t : Fin S.types} (a b c e : SiteMat S t) :
    compM t *ᵥ vkron (X := [t, t]) (X' := [t, t]) (vkron (vecOf a) (vecOf b))
      (vkron (vecOf c) (vecOf e)) = trace (b * c) • vkron (X := [t]) (X' := [t]) (vecOf a) (vecOf e) := by
  rw [reassoc4, compM, siteKron_mulVec_vkron, siteKron_mulVec_vkron, trm_vkron, one_mulVec,
    one_mulVec, vkron_t_nil, vkron_smul_left]


/-- `star e ⬝ (M^* y) = star (M e) ⬝ y`. -/
theorem dot_adj_mulVec {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ) (e : k → ℂ)
    (y : m → ℂ) : star e ⬝ᵥ (Mᴴ *ᵥ y) = star (M *ᵥ e) ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec]

/-- Vectorization is injective. -/
theorem vecOf_injective {t : Fin S.types} : Function.Injective (vecOf (S := S) (t := t)) := by
  intro h h' e
  ext i j
  exact congrFun e ((i, j), ())

/-- The matrix of a vectorized matrix is the matrix. -/
theorem matOfVec_vecOf {t : Fin S.types} (h : SiteMat S t) : matOfVec (vecOf h) = h := by
  ext i j; rfl

/-- Right multiplication on the site, as an endomorphism of the vector space of the site. -/
def Rmat {t : Fin S.types} (h : SiteMat S t) : SiteMatrix ℂ S [t] [t] :=
  Matrix.of fun y z => (if y.1.1 = z.1.1 then 1 else 0) * h z.1.2 y.1.2

/-- The right multiplication matrix of `h` acts on vectors as right multiplication by `h`. -/
theorem Rmat_mulVec {t : Fin S.types} (h : SiteMat S t) (v : WordSiteIdx S [t] → ℂ) :
    Rmat h *ᵥ v = vecOf (matOfVec v * h) := by
  funext y
  simp only [mulVec, dotProduct, Rmat, Matrix.of_apply, vecOf, Matrix.mul_apply, matOfVec]
  rw [sum_site, Finset.sum_eq_single y.1.1]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ite_true, one_mul]; ring
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    simp [Ne.symm ha]
  · simp

/-- Matrices agreeing on all nested vector Kronecker products are equal. -/
theorem ext_vkron_nested {X X₁ X₂ : List (Fin S.types)} {Y : Type} [Fintype Y]
    {A B : Matrix Y (WordSiteIdx S (X ++ (X₁ ++ X₂))) ℂ}
    (h : ∀ v x y, A *ᵥ vkron (X := X) (X' := X₁ ++ X₂) v (vkron x y) =
      B *ᵥ vkron (X := X) (X' := X₁ ++ X₂) v (vkron x y)) : A = B := by
  apply ext_vkron
  intro v z
  have hz : z = ∑ w, z w • (Pi.single w 1 : WordSiteIdx S (X₁ ++ X₂) → ℂ) := by
    funext w'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz, vkron_sum_right, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [vkron_smul_right, mulVec_smul, mulVec_smul, single_eq_vkron, h]

/-- Matrices agreeing on all vectors are equal. -/
theorem mat_ext_mulVec {m k : Type} [Fintype k] [DecidableEq k] {A B : Matrix m k ℂ}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
