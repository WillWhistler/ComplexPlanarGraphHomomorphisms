module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ComplexReading

/-!
# The complex site algebra and its frame operators

Theorem 15.22 (a site is a matrix superalgebra `H = End(S)` with its
positive standard trace and actual product, unit and adjoint), Lemma 15.21 (the
operators `m (P ⊗ I) m^*`, `m (I ⊗ P) m^*`).

An element of the complex site `H_t` is a vector `x : SiteMatrix ℂ S [] [t]`; its matrix `toEnd x`
has the entries `x(E_{ab})`. An endomorphism `Q` of the word `[t]` acts on matrices by
`actOn Q (toEnd x) = toEnd (Q x)` (`actOn_toEnd`).

* `toEnd_siteProd`: the site product is the matrix product; `toEnd_unit`: the unit is `1`.
* `toEnd_leftFrame`: `m (P ⊗ 1) m^*` is the left multiplication by the left partial trace of `P`;
  `toEnd_rightFrame`: `m (1 ⊗ P) m^*` is the right multiplication by its right partial trace.
* `siteKron_mul`, `siteKron_conjTranspose`, `siteKron_one`: the tensor product laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open scoped BigOperators

variable {S : SiteAlphabet}

/-- The product of two complex matrices with the middle index type given. -/
def mulW {A B C : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) : Matrix A C ℂ := M * N

/-! ## Tensor product laws -/

section Kron

variable {X Y Z X' Y' Z' : List (Fin S.types)}

/-- Site Kronecker products multiply factorwise. -/
theorem siteKron_mul (A : SiteMatrix ℂ S Y Z) (B : SiteMatrix ℂ S X Y) (A' : SiteMatrix ℂ S Y' Z')
    (B' : SiteMatrix ℂ S X' Y') :
    mulW (B := WordSiteIdx S (Y ++ Y')) (siteKron A A') (siteKron B B') =
      siteKron (mulW (B := WordSiteIdx S Y) A B) (mulW (B := WordSiteIdx S Y') A' B') := by
  unfold mulW siteKron
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- The adjoint of a site Kronecker product is the site Kronecker product of the adjoints. -/
theorem siteKron_conjTranspose (A : SiteMatrix ℂ S X Y) (B : SiteMatrix ℂ S X' Y') :
    (siteKron A B)ᴴ = siteKron Aᴴ Bᴴ := by
  unfold siteKron
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The site Kronecker product is homogeneous in the first factor. -/
theorem siteKron_smul_left (c : ℂ) (A : SiteMatrix ℂ S X Y) (B : SiteMatrix ℂ S X' Y') :
    siteKron (c • A) B = c • siteKron A B := by
  unfold siteKron
  rw [Matrix.smul_kronecker]; rfl

/-- The site Kronecker product is homogeneous in the second factor. -/
theorem siteKron_smul_right (c : ℂ) (A : SiteMatrix ℂ S X Y) (B : SiteMatrix ℂ S X' Y') :
    siteKron A (c • B) = c • siteKron A B := by
  unfold siteKron
  rw [Matrix.kronecker_smul]; rfl

end Kron

/-! ## Elements of the site -/

/-- The matrix of an element of the complex site `H_t`. -/
def toEnd {t : Fin S.types} (x : SiteMatrix ℂ S [] [t]) : SiteMat S t :=
  Matrix.of fun a b => x ((a, b), ()) ()

/-- The element of the complex site with a given matrix. -/
def ofEnd {t : Fin S.types} (m : SiteMat S t) : SiteMatrix ℂ S [] [t] :=
  Matrix.of fun y _ => m y.1.1 y.1.2

/-- Reading back an operator returns it. -/
theorem toEnd_ofEnd {t : Fin S.types} (m : SiteMat S t) : toEnd (ofEnd m) = m := by
  ext a b; rfl

/-- Reading back a site vector returns it. -/
theorem ofEnd_toEnd {t : Fin S.types} (x : SiteMatrix ℂ S [] [t]) : ofEnd (toEnd x) = x := by
  ext ⟨⟨a, b⟩, u⟩ v
  cases u; cases v; rfl

/-- The action of `Q` on an operator `m` is the operator of `Q` applied to the vector of `m`. -/
theorem actOn_eq {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (m : SiteMat S t) : actOn Q m = toEnd (mulW (B := WordSiteIdx S [t]) Q (ofEnd m)) := by
  ext a b
  simp [actOn, toEnd, ofEnd, mulW, Matrix.mul_apply]

/-- Acting by a product is acting twice. -/
theorem actOn_mul {t : Fin S.types} (Q Q' : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (m : SiteMat S t) : actOn (Q * Q') m = actOn Q (actOn Q' m) := by
  rw [actOn_eq, actOn_eq, actOn_eq, ofEnd_toEnd]
  unfold mulW
  rw [Matrix.mul_assoc]

/-- Acting by the identity does nothing. -/
theorem actOn_one {t : Fin S.types} (m : SiteMat S t) :
    actOn (1 : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ) m = m := by
  rw [actOn_eq]; unfold mulW; rw [Matrix.one_mul, toEnd_ofEnd]

/-- The action is additive in the operator. -/
theorem actOn_add {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (m m' : SiteMat S t) : actOn Q (m + m') = actOn Q m + actOn Q m' := by
  ext a b
  simp [actOn, mul_add, Finset.sum_add_distrib]

/-- The action is homogeneous in the operator. -/
theorem actOn_smul {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (c : ℂ) (m : SiteMat S t) : actOn Q (c • m) = c • actOn Q m := by
  ext a b
  simp [actOn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The action is homogeneous in the acting map. -/
theorem actOn_smul_left {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ)
    (c : ℂ) (m : SiteMat S t) : actOn (c • Q) m = c • actOn Q m := by
  ext a b
  simp [actOn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `actOn Q` as a linear map. -/
def actLin {t : Fin S.types} (Q : Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ) :
    Module.End ℂ (SiteMat S t) where
  toFun := actOn Q
  map_add' := actOn_add Q
  map_smul' := actOn_smul Q

/-- The product of two elements of the site. -/
def siteProd {t : Fin S.types} (x y : SiteMatrix ℂ S [] [t]) : SiteMatrix ℂ S [] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron x y)

/-- The operator of a site product is the product of the operators. -/
theorem toEnd_siteProd {t : Fin S.types} (x y : SiteMatrix ℂ S [] [t]) :
    toEnd (siteProd x y) = toEnd x * toEnd y := by
  ext a b
  simp only [toEnd, siteProd, mulW, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  simp [siteMul, siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, ite_and, Finset.sum_ite_eq,
    eq_comm]

/-- The operator of the site unit is the identity. -/
theorem toEnd_unit (t : Fin S.types) : toEnd (siteUnit (𝕜 := ℂ) t) = 1 := by
  ext a b
  simp [toEnd, siteUnit, Matrix.one_apply]

/-! ## Frame operators -/

/-- The left frame operator `m (P ⊗ 1) m^*` of an endomorphism of the site. -/
def leftFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (mulW (B := WordSiteIdx S [t, t]) (siteMul t)
    (siteKron P (1 : SiteMatrix ℂ S [t] [t]))) (siteMul (𝕜 := ℂ) t)ᴴ

/-- The right frame operator `m (1 ⊗ P) m^*`. -/
def rightFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (mulW (B := WordSiteIdx S [t, t]) (siteMul t)
    (siteKron (1 : SiteMatrix ℂ S [t] [t]) P)) (siteMul (𝕜 := ℂ) t)ᴴ

/-- The left frame of an actual site map is actual. -/
theorem leftFrame_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types}
    {P : SiteMatrix ℂ S [t] [t]} (hP : P ∈ CActual C [t] [t]) : leftFrame P ∈ CActual C [t] [t] :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.siteMul_mem C t)
    (CActual.kron_mem C hP (CActual.one_mem C [t]))) (CActual.adj_mem C (CActual.siteMul_mem C t))

/-- The right frame of an actual site map is actual. -/
theorem rightFrame_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types}
    {P : SiteMatrix ℂ S [t] [t]} (hP : P ∈ CActual C [t] [t]) : rightFrame P ∈ CActual C [t] [t] :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.siteMul_mem C t)
    (CActual.kron_mem C (CActual.one_mem C [t]) hP)) (CActual.adj_mem C (CActual.siteMul_mem C t))

/-- The left partial trace of an endomorphism of the site: `e(a, p) = ∑_c P(E_{ac}, E_{pc})`. -/
def ptraceL {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMat S t :=
  Matrix.of fun a p => ∑ c, P ((a, c), ()) ((p, c), ())

/-- The right partial trace: `e(q, b) = ∑_c P(E_{cb}, E_{cq})`. -/
def ptraceR {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMat S t :=
  Matrix.of fun q b => ∑ c, P ((c, b), ()) ((c, q), ())

/-- A sum over the indices of a one-site word is the sum over the site indices. -/
theorem sum_word1 {M : Type} [AddCommMonoid M] {t : Fin S.types} (f : WordSiteIdx S [t] → M) :
    ∑ y, f y = ∑ w : SiteIdx S t, f (w, ()) := by
  rw [Fintype.sum_prod_type]; simp

/-- A sum over the indices of a two-site word is the double sum over the site indices. -/
theorem sum_word2 {M : Type} [AddCommMonoid M] {t : Fin S.types} (f : WordSiteIdx S [t, t] → M) :
    ∑ y, f y = ∑ w : SiteIdx S t, ∑ w' : SiteIdx S t, f (w, (w', ())) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]; simp

/-- The entry of the adjoint site multiplication applied to `x` at `((p, q), ((r, s'), ()))` is `x
    ((p, s'), ())` when `q = r`, and `0` otherwise. -/
theorem mulAdj_apply {t : Fin S.types} (x : SiteMatrix ℂ S [] [t]) (p q r s' : Fin (S.spin t)) :
    mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ x ((p, q), ((r, s'), ())) () =
      if q = r then x ((p, s'), ()) () else 0 := by
  unfold mulW
  rw [Matrix.mul_apply, sum_word1, Finset.sum_eq_single (p, s')]
  · by_cases h : q = r <;> simp [siteMul, h]
  · intro w _ hw
    have : ¬ (q = r ∧ w.1 = p ∧ w.2 = s') := fun h => hw (Prod.ext h.2.1 h.2.2)
    simp [siteMul, this]
  · simp

/-- The entry of `P ⊗ 1` applied to a two-site vector `v` at `((p, q), (r, s'))` is the sum over
    `w` of `P ((p, q), w) * v (w, (r, s'))`. -/
theorem kronOne_apply {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (v : SiteMatrix ℂ S [] [t, t])
    (p q r s' : Fin (S.spin t)) :
    mulW (B := WordSiteIdx S [t, t]) (siteKron P (1 : SiteMatrix ℂ S [t] [t])) v
        ((p, q), ((r, s'), ())) () =
      ∑ w : SiteIdx S t, P ((p, q), ()) (w, ()) * v (w, ((r, s'), ())) () := by
  unfold mulW
  rw [Matrix.mul_apply]
  change ∑ j : WordSiteIdx S [t, t], _ = _
  rw [sum_word2]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (r, s')]
  · simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply]
  · intro z _ hz
    simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Ne.symm hz]
  · simp

/-- The entry of `1 ⊗ P` applied to a two-site vector `v` at `((p, q), (r, s'))` is the sum over
    `w` of `P ((r, s'), w) * v ((p, q), w)`. -/
theorem oneKron_apply {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (v : SiteMatrix ℂ S [] [t, t])
    (p q r s' : Fin (S.spin t)) :
    mulW (B := WordSiteIdx S [t, t]) (siteKron (1 : SiteMatrix ℂ S [t] [t]) P) v
        ((p, q), ((r, s'), ())) () =
      ∑ w : SiteIdx S t, P ((r, s'), ()) (w, ()) * v ((p, q), (w, ())) () := by
  unfold mulW
  rw [Matrix.mul_apply]
  change ∑ j : WordSiteIdx S [t, t], _ = _
  rw [sum_word2, Finset.sum_eq_single (p, q)]
  · apply Finset.sum_congr rfl
    intro w _
    simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply]
  · intro z _ hz
    apply Finset.sum_eq_zero; intro w _
    simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Ne.symm hz]
  · simp

/-- Entries of the site multiplication applied to a two-site vector. -/
theorem mul_apply' {t : Fin S.types} (v : SiteMatrix ℂ S [] [t, t]) (a b : Fin (S.spin t)) :
    mulW (B := WordSiteIdx S [t, t]) (siteMul (𝕜 := ℂ) t) v ((a, b), ()) () =
      ∑ c, v ((a, c), ((c, b), ())) () := by
  unfold mulW
  rw [Matrix.mul_apply, sum_word2, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c, Finset.sum_eq_single b]
    · simp [siteMul]
    · intro f _ hf; simp [siteMul, Ne.symm hf]
    · simp
    · intro e _ he
      apply Finset.sum_eq_zero; intro f _; simp [siteMul, Ne.symm he]
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro w' _
    simp [siteMul, Ne.symm hp]
  · simp

/-- **The left frame operator is the left multiplication by the left partial trace.** -/
theorem toEnd_leftFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (x : SiteMatrix ℂ S [] [t]) :
    toEnd (mulW (B := WordSiteIdx S [t]) (leftFrame P) x) = ptraceL P * toEnd x := by
  have e : mulW (B := WordSiteIdx S [t]) (leftFrame P) x = mulW (B := WordSiteIdx S [t, t]) (siteMul t)
      (mulW (B := WordSiteIdx S [t, t]) (siteKron P (1 : SiteMatrix ℂ S [t] [t]))
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ x)) := by
    simp only [leftFrame, mulW, Matrix.mul_assoc]
  ext a b
  rw [e]
  change mulW (B := WordSiteIdx S [t, t]) (siteMul (𝕜 := ℂ) t) _ ((a, b), ()) () = _
  rw [mul_apply']
  simp only [ptraceL, toEnd, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have h1 := kronOne_apply P (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ x) a c c b
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single c]
  · rw [mulAdj_apply]; simp
  · intro q _ hq; rw [mulAdj_apply]; simp [hq]
  · simp

/-- **The right frame operator is the right multiplication by the right partial trace.** -/
theorem toEnd_rightFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (x : SiteMatrix ℂ S [] [t]) :
    toEnd (mulW (B := WordSiteIdx S [t]) (rightFrame P) x) = toEnd x * ptraceR P := by
  have e : mulW (B := WordSiteIdx S [t]) (rightFrame P) x = mulW (B := WordSiteIdx S [t, t]) (siteMul t)
      (mulW (B := WordSiteIdx S [t, t]) (siteKron (1 : SiteMatrix ℂ S [t] [t]) P)
        (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ x)) := by
    simp only [rightFrame, mulW, Matrix.mul_assoc]
  ext a b
  rw [e]
  change mulW (B := WordSiteIdx S [t, t]) (siteMul (𝕜 := ℂ) t) _ ((a, b), ()) () = _
  rw [mul_apply']
  simp only [ptraceR, toEnd, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have h1 := oneKron_apply P (mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ x) a c c b
  refine h1.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl
    intro q _
    rw [mulAdj_apply]; simp [mul_comm]
  · intro r _ hr
    apply Finset.sum_eq_zero; intro q _
    rw [mulAdj_apply]; simp [Ne.symm hr]
  · simp

/-- The left frame of `P` acts by left multiplication by the left partial trace of `P`. -/
theorem actOn_leftFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (m : SiteMat S t) :
    actOn (leftFrame P) m = ptraceL P * m := by
  rw [actOn_eq, toEnd_leftFrame, toEnd_ofEnd]

/-- The right frame of `P` acts by right multiplication by the right partial trace of `P`. -/
theorem actOn_rightFrame {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (m : SiteMat S t) :
    actOn (rightFrame P) m = m * ptraceR P := by
  rw [actOn_eq, toEnd_rightFrame, toEnd_ofEnd]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
