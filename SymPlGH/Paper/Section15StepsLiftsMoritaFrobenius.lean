module

public import SymPlGH.Paper.Section15StepsLiftsMoritaModule

/-!
# Section 15.11, Lemma 15.43(iv): the two Frobenius laws of the host modules

With the normalised product `m = c^{-1/2} m_E` of the host `E`, the insertion `ι : M → E ⊗ M` and the
contraction `β : H ⊗ E → H`:

* `cupIns_cut`: `(E ⊗ 1) ι = ι P`;
* `cupIns_rightConc`, `cupInsAdjH_slide`: the insertion slides past the right action;
* `cupIns_frob`: **`ι ι^* (E ⊗ 1) = (m ⊗ M)(E ⊗ ι)`**, (64a);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reassoc

variable {S S' T T' W U : Type} [Fintype S] [DecidableEq S] [Fintype S'] [Fintype T] [Fintype T']
  [Fintype W] [DecidableEq W] [Fintype U]

theorem mul_sub_conj {R A B C : Type} [Fintype A] [Fintype B] (X : Matrix R A ℂ) (Y : Matrix B C ℂ) (e : A ≃ B) :
    X * Y.submatrix e id = X.submatrix id e.symm * Y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

/-- A map of the first two factors, then a map of the last two. -/
theorem kron_kron_one_mul_sub (X : Matrix S' S ℂ) (Y : Matrix T' T ℂ) (C : Matrix (T × W) U ℂ) :
    ((X ⊗ₖ Y) ⊗ₖ (1 : Matrix W W ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ C).submatrix (Equiv.prodAssoc S T W) id =
      (X ⊗ₖ ((Y ⊗ₖ (1 : Matrix W W ℂ)) * C)).submatrix (Equiv.prodAssoc S' T' W) id := by
  ext ⟨⟨s, t⟩, w⟩ ⟨s0, u⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_eq_single s0 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  ring


theorem mul_sub_conj' {A B C : Type} [Fintype A] [Fintype B] (X : Matrix A A ℂ) (Y : Matrix B C ℂ) (e : A ≃ B) :
    X * Y.submatrix e id = (X.submatrix e.symm e.symm * Y).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

/-- Two maps on `A₁ ⊗ A₂` that agree on the product vectors agree. -/
theorem matrix_ext_prod2 {R A₁ A₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {X Y : Matrix R (A₁ × A₂) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ), X *ᵥ (fun p => x₁ p.1 * x₂ p.2) = Y *ᵥ (fun p => x₁ p.1 * x₂ p.2)) :
    X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1 1) (Pi.single j.2 1)) r
  have hs : (fun p : A₁ × A₂ => (Pi.single j.1 (1 : ℂ) : A₁ → ℂ) p.1 * (Pi.single j.2 (1 : ℂ) : A₂ → ℂ) p.2) =
      Pi.single j 1 := by
    funext p
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

/-- Two disjoint maps interchange: a map `J` of `E ⊗ M₂` and a map `A` into `H ⊗ M₃`, around `R`. -/
theorem disjoint_interchange {E M₁ M₂ H M₃ G₁ X₁ : Type} [Fintype E] [DecidableEq E] [Fintype M₁] [DecidableEq M₁]
    [Fintype M₂] [DecidableEq M₂] [Fintype H] [DecidableEq H] [Fintype M₃] [DecidableEq M₃] [Fintype G₁]
    [DecidableEq G₁] [Fintype X₁]
    (J : Matrix M₁ (E × M₂) ℂ) (A : Matrix (H × M₃) G₁ ℂ) (R : Matrix (M₂ × G₁) X₁ ℂ) :
    ((J ⊗ₖ (1 : Matrix H H ℂ)).submatrix id (Equiv.prodAssoc E M₂ H).symm ⊗ₖ (1 : Matrix M₃ M₃ ℂ)) *
        ((1 : Matrix E E ℂ) ⊗ₖ ((((1 : Matrix M₂ M₂ ℂ) ⊗ₖ A) * R).submatrix (Equiv.prodAssoc M₂ H M₃) id)).submatrix
          (Equiv.prodAssoc E (M₂ × H) M₃) id =
      ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc M₁ H M₃) id *
        ((J ⊗ₖ (1 : Matrix G₁ G₁ ℂ)) * ((1 : Matrix E E ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc E M₂ G₁) id) := by
  ext ⟨⟨m, h⟩, m'⟩ ⟨e0, x⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Two maps on `A₁ ⊗ (A₂ ⊗ A₃)` that agree on the product vectors agree. -/
theorem matrix_ext_prod3' {R A₁ A₂ A₃ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] {X Y : Matrix R (A₁ × (A₂ × A₃)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ),
      X *ᵥ (fun p => x₁ p.1 * (x₂ p.2.1 * x₃ p.2.2)) = Y *ᵥ (fun p => x₁ p.1 * (x₂ p.2.1 * x₃ p.2.2))) :
    X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1 1) (Pi.single j.2.1 1) (Pi.single j.2.2 1)) r
  have hs : (fun p : A₁ × (A₂ × A₃) => (Pi.single j.1 (1 : ℂ) : A₁ → ℂ) p.1 *
      ((Pi.single j.2.1 (1 : ℂ) : A₂ → ℂ) p.2.1 * (Pi.single j.2.2 (1 : ℂ) : A₃ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    obtain ⟨a, b, d⟩ := p
    obtain ⟨a', b', d'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

/-- A map of the last factor, then a map of the first two. -/
theorem kron_one_sub_mul_one_kron {S T T' W W' X₀ : Type} [Fintype S] [DecidableEq S] [Fintype T] [Fintype T']
    [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (B : Matrix X₀ (S × T) ℂ) (X : Matrix T T' ℂ) (Y : Matrix W W' ℂ) :
    (B ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc S T W).symm * ((1 : Matrix S S ℂ) ⊗ₖ (X ⊗ₖ Y)) =
      ((B * ((1 : Matrix S S ℂ) ⊗ₖ X)) ⊗ₖ Y).submatrix id (Equiv.prodAssoc S T' W').symm := by
  ext ⟨x, w⟩ ⟨s, t, w'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The contraction of the last factor interchanges with a map `J` into it. -/
theorem disjoint_interchange' {X₀ G₀ H H' H₁ M₀ E : Type} [Fintype G₀] [DecidableEq G₀] [Fintype H] [DecidableEq H]
    [Fintype H'] [DecidableEq H'] [Fintype H₁] [DecidableEq H₁] [Fintype M₀] [DecidableEq M₀] [Fintype E]
    [DecidableEq E]
    (L : Matrix X₀ (G₀ × H) ℂ) (A : Matrix G₀ (H₁ × M₀) ℂ) (J : Matrix (H × E) H' ℂ) :
    ((L * (A ⊗ₖ (1 : Matrix H H ℂ)).submatrix id (Equiv.prodAssoc H₁ M₀ H).symm) ⊗ₖ
        (1 : Matrix E E ℂ)).submatrix id (Equiv.prodAssoc H₁ (M₀ × H) E).symm *
        ((1 : Matrix H₁ H₁ ℂ) ⊗ₖ ((1 : Matrix M₀ M₀ ℂ) ⊗ₖ J).submatrix (Equiv.prodAssoc M₀ H E) id) =
      (L ⊗ₖ (1 : Matrix E E ℂ)).submatrix id (Equiv.prodAssoc G₀ H E).symm * ((1 : Matrix G₀ G₀ ℂ) ⊗ₖ J) *
        (A ⊗ₖ (1 : Matrix H' H' ℂ)).submatrix id (Equiv.prodAssoc H₁ M₀ H').symm := by
  ext ⟨x, e⟩ ⟨h₁, m, h'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Reassoc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "aN" => normCapN M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "ιN" => cupIns M sort pc c
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc

variable {M sort pc c} in
/-- **The insertion is cut to the host**: `(E ⊗ 1) ι = ι P`. -/
theorem cupIns_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN = ιN * Pm := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := shoreKindCharts M) (sort := sort) [true] [false]
  have h1 : E * εE = εE * (balanceWith sort rM lH * (Pm ⊗ₖ Qh)) := by
    rw [returning_host_concat, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco, Matrix.one_mul]
  rw [cupIns, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h1,
    show (εE * (balanceWith sort rM lH * (Pm ⊗ₖ Qh))) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((balanceWith sort rM lH * (Pm ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, mul_sub_conj', cupInsN_host hQi hPi hQh hPh,
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc]

variable {M sort pc c} in
theorem cupIns_adj_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm)
    (hEh : Eᴴ = E) : Pm * ιNᴴ = ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have := congrArg conjTranspose (cupIns_cut (c := c) hQi hPi hQh hPh)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hPh, eq_comm] at this

/-- The right action of `𝒩` beside a vector of `E ⊗ M`. -/
theorem rightConc_beside_mulVec (u : Eh × Gm → ℂ) (lam : Gs → ℂ) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ rightConc M sort).submatrix id (Equiv.prodAssoc Eh Gm G0) *ᵥ
        (fun p => u p.1 * lam p.2.1) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM lam) *ᵥ u := by
  have hent : ∀ (m : Gm) (x : Gs) (y : strType q [true]),
      ∑ x₁ : Gs, ∑ x₂ : strType q [], rightConc M sort m ((x, y), x₁, x₂) * lam x₁ = rM lam m (x, y) := by
    intro m x y
    have h := congrFun (strConcat_nilRight_mulVec M sort (Pi.single (x, y) 1) lam) m
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Prod.mk.injEq, ite_and] at h
    exact h
  funext ⟨e, m⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← hent m x y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion slides past the right action**: `(1 ⊗ m_r)(ι ⊗ 𝒩) = ι m_r` on `M ⊗ 𝒩`. -/
theorem cupIns_rightConc :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ rightConc M sort).submatrix id (Equiv.prodAssoc Eh Gm G0) *
      (ιN ⊗ₖ (1 : Matrix G0 G0 ℂ)) = ιN * rightConc M sort := by
  refine matrix_ext_prod2 fun x y => ?_
  obtain ⟨lam, hlam⟩ : ∃ lam : Gs → ℂ, lam = fun g => y (nilPt M sort g) := ⟨_, rfl⟩
  have hy : (fun p : Gm × G0 => x p.1 * y p.2) = fun p => x p.1 * lam p.2.1 := by
    subst hlam
    funext p
    obtain ⟨m, g, u⟩ := p
    cases u
    rfl
  have h2 : (ιN ⊗ₖ (1 : Matrix G0 G0 ℂ)) *ᵥ (fun p : Gm × G0 => x p.1 * lam p.2.1) =
      fun p => (ιN *ᵥ x) p.1 * lam p.2.1 := by
    have := kron_mulVec_prodVec ιN (1 : Matrix G0 G0 ℂ) x (fun r : G0 => lam r.1)
    rw [Matrix.one_mulVec] at this
    exact this
  rw [hy, ← Matrix.mulVec_mulVec, h2, rightConc_beside_mulVec, ← Matrix.mulVec_mulVec,
    strConcat_nilRight_mulVec M sort x lam, Matrix.mulVec_mulVec x ιN, cupIns_right, ← Matrix.mulVec_mulVec]

/-- `ι^* ⊗ H` slides past the insertion of the cup: `(ι^* ⊗ H M)(E ⊗ N) = N ι^*`. -/
theorem cupInsAdjH_slide :
    (cupInsAdjH M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id).submatrix
          (Equiv.prodAssoc Eh (Gm × Gh) Gm) id =
      (cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ := by
  have hadj := congrArg conjTranspose (cupIns_rightConc M sort pc c)
  simp only [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one] at hadj
  rw [cupInsAdjH, cupInsN, disjoint_interchange, hadj, Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.mul_assoc]

variable {M sort pc c} in
/-- **(64a) The Frobenius law of `E ⊗ M`**: `ι ι^* (E ⊗ 1) = (m ⊗ M)(E ⊗ ι)`, with `m = c^{-1/2} m_E`. -/
theorem cupIns_frob (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    ιN * ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hm : hostMul M sort pc * (E ⊗ₖ E) = hostMul M sort pc := by
    rw [hostMul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE]
  have step1 : (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        (E ⊗ₖ ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN)).submatrix (Equiv.prodAssoc Eh Eh Gm) id := by
    rw [← kron_kron_one_mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul, hm]
  have hEι : (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN =
      ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id := by
    rw [cupIns, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have step2 : (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id =
      ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ) := by
    rw [step1, hEι, ← kron_kron_one_mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.smul_mul, host_split_adj hQi hPi,
      show (E * εE * cupInsAdjH M sort pc c) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (cupInsAdjH M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, cupInsAdjH_slide]
  have hfin : ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      ((cupInsN M sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ) =
      (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * ιNᴴ := by
    rw [hEι, Matrix.mul_assoc]
  rw [step2, hfin, cupIns_cut hQi hPi hQh hPh, Matrix.mul_assoc ιN Pm, cupIns_adj_cut hQi hPi hQh hPh hEh,
    ← Matrix.mul_assoc]

local notation "βN" => capCon M sort pc c

/-- The normalised cap is left linear, on vectors read at the points of `𝒩`. -/
theorem normCapN_left_vec (v : Gh → ℂ) (x : Gm → ℂ) (η : Gs → ℂ) :
    (fun g => (aN *ᵥ fun r : Gh × Gm => (lH η *ᵥ v) r.1 * x r.2) (nilPt M sort g)) =
      (shoreFamily M).frameProd sort η (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * x r.2) (nilPt M sort g)) := by
  have hv : (fun r : Gh × Gm => (lH η *ᵥ v) r.1 * x r.2) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, normCapN_left, ← Matrix.mulVec_mulVec, ← listLeft_mulVec_frameProd]
  funext g
  simp only [Matrix.mulVec, dotProduct, adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_strNil,
    nil_one_entry, mul_one]

/-- The columns of the contraction through the host coordinates. -/
theorem capCon_cols {X₀ : Type} (A B : Matrix X₀ (Gh × Eh) ℂ)
    (h : A * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) = B * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (Gh × Eh) ℂ,
      X = X * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- The product vector `v ⊗ ε(x ⊗ y)`. -/
theorem one_kron_conc_mulVec (v : Gh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) *ᵥ (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      fun p => v p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2 := by
  rw [kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) εE v (fun r => x r.1 * y r.2), Matrix.one_mulVec]

/-- **The contraction is left linear**: `β (l(η) ⊗ E) = l(η) β`. -/
theorem capCon_left (η : Gs → ℂ) : βN * (lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) = lH η * βN := by
  refine capCon_cols M sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVec, kron_mulVec_prodVec (lH η) (1 : Matrix Eh Eh ℂ) v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, capCon_mulVec, capCon_mulVec, normCapN_left_vec, adjLeft_mul,
    ← Matrix.mulVec_mulVec]

theorem capCon_adj_left (η : Gs → ℂ) : βNᴴ * lH η = (lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) * βNᴴ :=
  adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) (lB := lH)
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
    (fun η η' h => adjLeft_respects sort η η' h) βN (capCon_left M sort pc c) η

variable {M sort pc c} in
/-- **The contraction is cut to the host**: `β (H ⊗ E) = Q β`. -/
theorem capCon_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) = Qh * βN := by
  have hE : ∀ x y, E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2) = εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concat, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  have hcutP : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cut M sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, normCapN_cut M sort pc c hQi hPi]
  have hPa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutP]
  refine capCon_cols M sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVec, kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) E v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, hE, capCon_mulVec, capCon_mulVec, hPa, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, adjLeft_adjRight_comm]

variable {M sort pc c} in
theorem capCon_adj_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ = βNᴴ * Qh := by
  have := congrArg conjTranspose (capCon_cut (M := M) (c := c) hQi hPi)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hQh] at this

variable {M sort pc c} in
/-- The contraction absorbs the cut of its first `H`: `β (Q ⊗ E) = β`. -/
theorem capCon_Qcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    βN * (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) = βN := by
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cut M sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cut M sort pc c hQi hPi]
  have hQa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutQ]
  refine capCon_cols M sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVec, kron_mulVec_prodVec Qh (1 : Matrix Eh Eh ℂ) v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, capCon_mulVec, capCon_mulVec, hQa]

variable {M sort pc c} in
theorem capCon_adj_Qcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) :
    (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) * βNᴴ = βNᴴ := by
  have := congrArg conjTranspose (capCon_Qcut (M := M) (c := c) hQi hPi)
  rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at this

/-- The left action of `𝒩` beside a vector of `H ⊗ E`. -/
theorem leftConc_beside_mulVec (u : Gh × Eh → ℂ) (lam : Gs → ℂ) :
    (leftConc M sort ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc G0 Gh Eh).symm *ᵥ
        (fun p => lam p.1.1 * u p.2) = (lH lam ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ u := by
  have hent : ∀ (h : Gh) (x : Gs) (y : strType q [false]),
      ∑ x₁ : Gs, leftConc M sort h ((x₁, ()), x, y) * lam x₁ = lH lam h (x, y) := by
    intro h x y
    have e := congrFun (strConcat_nil_mulVec (shoreKindCharts M) sort [false] lam (Pi.single (x, y) 1)) h
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Prod.mk.injEq, ite_and, sum_strNil] at e
    rw [← e]
    rfl
  set Lm := lH lam with hLm
  funext ⟨h, e⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sum_strNil]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hent h x y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of the contraction slides past the left action**: `(m_l ⊗ E)(𝒩 ⊗ β^*) = β^* m_l`. -/
theorem capCon_leftConc :
    (leftConc M sort ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc G0 Gh Eh).symm *
      ((1 : Matrix G0 G0 ℂ) ⊗ₖ βNᴴ) = βNᴴ * leftConc M sort := by
  refine matrix_ext_prod2 fun x y => ?_
  obtain ⟨lam, hlam⟩ : ∃ lam : Gs → ℂ, lam = fun g => x (nilPt M sort g) := ⟨_, rfl⟩
  have hx : (fun p : G0 × Gh => x p.1 * y p.2) = fun p => lam p.1.1 * y p.2 := by
    subst hlam
    funext p
    obtain ⟨⟨g, u⟩, h⟩ := p
    cases u
    rfl
  have h2 : ((1 : Matrix G0 G0 ℂ) ⊗ₖ βNᴴ) *ᵥ (fun p : G0 × Gh => lam p.1.1 * y p.2) =
      fun p => lam p.1.1 * (βNᴴ *ᵥ y) p.2 := by
    have := kron_mulVec_prodVec (1 : Matrix G0 G0 ℂ) βNᴴ (fun r : G0 => lam r.1) y
    rw [Matrix.one_mulVec] at this
    exact this
  have h3 : leftConc M sort *ᵥ (fun p : G0 × Gh => lam p.1.1 * y p.2) = lH lam *ᵥ y :=
    strConcat_nil_mulVec (shoreKindCharts M) sort [false] lam y
  rw [hx, ← Matrix.mulVec_mulVec, h2, leftConc_beside_mulVec, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec y βNᴴ, capCon_adj_left,
    ← Matrix.mulVec_mulVec]

/-- `(Φ ⊗ E)(H ⊗ (M ⊗ β^*)) = β^* Φ`, `Φ` the contraction before the host coordinates. -/
theorem capConN_slide :
    (capConN M sort pc c ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh (Gm × Gh) Eh).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (mCapCon M sort pc c)ᴴ) = βNᴴ * capConN M sort pc c := by
  rw [mCapCon, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, capConN, disjoint_interchange',
    capCon_leftConc, Matrix.mul_assoc]

variable {M sort pc c} in
/-- The adjoint of (64a) `e m = (M ⊗ β)(e ⊗ E)`: `m^* = (e^* ⊗ E)(M ⊗ β^*) ε^*`. -/
theorem hostMulN_adj_split (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) :
    mNᴴ = ((E * εE) ⊗ₖ E) * (mCapCon M sort pc c)ᴴ * εEᴴ := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hEm : E * hostMul M sort pc = hostMul M sort pc := by
    rw [hostMul]
    simp only [← Matrix.mul_assoc, hEE]
  have hmE : (hostMul M sort pc)ᴴ * E = (hostMul M sort pc)ᴴ := by
    have := congrArg conjTranspose hEm
    rwa [conjTranspose_mul, hEh] at this
  have hs : star ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have hc := congrArg conjTranspose (host_contract (c := c) hp hQi hPi)
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, hEh,
    hs] at hc
  rw [conjTranspose_smul, hs, ← hmE, ← Matrix.mul_one ((hostMul M sort pc)ᴴ * E), ← hco, ← Matrix.mul_assoc,
    ← Matrix.smul_mul, Matrix.mul_assoc _ E εE, hc]

variable {M sort pc c} in
/-- **(64a) The Frobenius law of `H ⊗ E`**: `(H ⊗ E) β^* β = (β ⊗ E)(H ⊗ m^*)`, with `m = c^{-1/2} m_E`. -/
theorem capCon_frob (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ * βN =
      (βN ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  have hβ : βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE)) = Qh * capConN M sort pc c := by
    rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE)) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, capCon_cut hQi hPi, Matrix.mul_assoc,
      capCon_absorb]
  have hsplit : ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((E * εE) ⊗ₖ E) * (mCapCon M sort pc c)ᴴ * εEᴴ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((E * εE) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (mCapCon M sort pc c)ᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hostMulN_adj_split hp hQi hPi hEh, hsplit, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_sub_mul_one_kron, hβ,
    show (Qh * capConN M sort pc c) ⊗ₖ E = (Qh ⊗ₖ E) * (capConN M sort pc c ⊗ₖ (1 : Matrix Eh Eh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc (Qh ⊗ₖ E),
    capConN_slide, Matrix.mul_assoc (Qh ⊗ₖ E) (βNᴴ * capConN M sort pc c), Matrix.mul_assoc βNᴴ (capConN M sort pc c),
    ← capCon_eq M sort pc c,
    show Qh ⊗ₖ E = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) (βNᴴ * βN),
    ← Matrix.mul_assoc (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) βNᴴ βN, capCon_adj_Qcut hQi hPi hQh, ← Matrix.mul_assoc]

end Shores

end SymPlGH.Paper.Section15Steps
