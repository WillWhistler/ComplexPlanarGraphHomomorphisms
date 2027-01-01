module

public import SymPlGH.Paper.Section15StepsLiftsPaddingFaithful
public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobenius
public import SymPlGH.Paper.Section15StepsLiftsLetterString

/-!
# Section 15.11, Lemmas 15.40 and 15.48: the unit of the host generates the list algebra

With the normalised cap `a : H ⊗_𝒩 M → 𝒩` (`a a^* = 1`) and the insertion `ι : M → E ⊗ M`, the unit `u_E` of
the host satisfies `ι^*(u_E ⊗ x) = c^{-1/2} P x`. Read through the concatenation `C_∅ : M ⊗ 𝒩 ⊗ H → E`, the
contraction of `C_∅^* u_E` with `h ∈ H` on the left and `m ∈ M` on the right through `a`, followed by the product
of the three lists, is `c^{-1/2} a(h ⊗ m)`. Hence a map `g : 𝒩 → W` that carries the two multiplications of the
list algebra to two families of maps of `W` and kills `(1 ⊗ g ⊗ 1) C_∅^* u_E` is zero.

* `cupIns_adj_hostUnit`: `ι^*(u_E ⊗ x) = c^{-1/2} P x`.
* `cupIns_adj_concat`: `ι^*(ε w ⊗ x) = ∑_h r(a(e_h ⊗ x)) w(·, h)`.
* `hostUnit_contract`: the contraction of `C_∅^* u_E` is `c^{-1/2} a(h ⊗ m)`.
* `hostUnit_padded_faithful`: **a map of the list algebra that kills the padded unit of the host is zero**.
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

section Generic

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]

/-- A map beside the identity, on a vector, at a point of the second factor. -/
theorem kron_one_mulVec_at (X : Matrix A C ℂ) (Z : C × B → ℂ) (a : A) (b : B) :
    ((X ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ Z) (a, b) = (X *ᵥ fun c => Z (c, b)) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The identity beside a map, on a vector, at a point of the first factor. -/
theorem one_kron_mulVec_at (Y : Matrix B C ℂ) (Z : A × C → ℂ) (a : A) (b : B) :
    (((1 : Matrix A A ℂ) ⊗ₖ Y) *ᵥ Z) (a, b) = (Y *ᵥ fun c => Z (a, c)) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Generic

section Shore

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
local notation "ιN" => cupIns M sort pc c
local notation "sN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

/-- The normalised cap at `y ⊗ x`, read at the points of `𝒩`. -/
def capAt (y : Gh → ℂ) (x : Gm → ℂ) : Gs → ℂ := fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x r.2) (nilPt M sort g)

/-- The normalised cap against `y`, as a map of `M`. -/
def capMat (y : Gh → ℂ) : Matrix Gs Gm ℂ := Matrix.of fun g m => ∑ h, aN (nilPt M sort g) (h, m) * y h

theorem capAt_eq (y : Gh → ℂ) (x : Gm → ℂ) : capAt M sort pc c y x = capMat M sort pc c y *ᵥ x := by
  funext g
  simp only [capAt, capMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {M sort pc c} in
/-- **The adjoint of the insertion on the unit of the host**: `ι^*(u_E ⊗ x) = c^{-1/2} P x`. -/
theorem cupIns_adj_hostUnit (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1) (x : Gm → ℂ) :
    ιNᴴ *ᵥ (fun p => hostUnit M sort pc p.1 * x p.2) = sN • (Pm *ᵥ x) := by
  set U : Eh × Gm → ℂ := fun p => hostUnit M sort pc p.1 * x p.2 with hU
  have hEu : E *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    rw [hostUnit, Matrix.mulVec_mulVec, host_idem M sort pc hp]
  have hEU : (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ U = U := by
    rw [hU, kron_mulVec_prodVec, hEu, Matrix.one_mulVec]
  have hS : (((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id) *ᵥ U =
      fun r => hostUnit M sort pc r.1.1 * (ιN *ᵥ x) (r.1.2, r.2) := by
    funext r
    obtain ⟨⟨e1, e2⟩, m⟩ := r
    have e := congrFun (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) ιN (hostUnit M sort pc) x) (e1, (e2, m))
    simp only [Matrix.one_mulVec] at e
    rw [← e]
    rfl
  have hM : ((hostMul M sort pc) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
      (fun r : (Eh × Eh) × Gm => hostUnit M sort pc r.1.1 * (ιN *ᵥ x) (r.1.2, r.2)) =
      (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ (ιN *ᵥ x) := by
    funext p
    obtain ⟨e, m⟩ := p
    rw [kron_one_mulVec_at, kron_one_mulVec_at]
    exact congrFun (hostMul_unit_left M sort pc hp (fun e' => (ιN *ᵥ x) (e', m))) e
  have key1 : ιN *ᵥ (ιNᴴ *ᵥ U) = sN • (ιN *ᵥ (Pm *ᵥ x)) := by
    calc ιN *ᵥ (ιNᴴ *ᵥ U) = (ιN * ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ))) *ᵥ U := by
          conv_lhs => rw [← hEU]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((sN • hostMul M sort pc) ⊗ₖ (1 : Matrix Gm Gm ℂ) *
            ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id) *ᵥ U := by
          rw [cupIns_frob hp hQi hPi hQh hPh hEh]
      _ = sN • ((hostMul M sort pc ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
            ((((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id) *ᵥ U)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.smul_kronecker, Matrix.smul_mulVec]
      _ = sN • (ιN *ᵥ (Pm *ᵥ x)) := by
          rw [hS, hM, Matrix.mulVec_mulVec, cupIns_cut hQi hPi hQh hPh, ← Matrix.mulVec_mulVec]
  have hg : ιNᴴ * ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN) = Pm := by
    rw [← Matrix.mul_assoc]; exact cupIns_gram hc h hQi hPi hQh hPh
  have hPι : Pm * ιNᴴ = ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) := cupIns_adj_cut hQi hPi hQh hPh hEh
  calc ιNᴴ *ᵥ U = Pm *ᵥ (ιNᴴ *ᵥ U) := by
        rw [Matrix.mulVec_mulVec, hPι, ← Matrix.mulVec_mulVec, hEU]
    _ = (ιNᴴ * ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN)) *ᵥ (ιNᴴ *ᵥ U) := by rw [hg]
    _ = ιNᴴ *ᵥ ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ (ιN *ᵥ (ιNᴴ *ᵥ U))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = sN • ((ιNᴴ * ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN)) *ᵥ (Pm *ᵥ x)) := by
        rw [key1]
        simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = sN • (Pm *ᵥ x) := by rw [hg, Matrix.mulVec_mulVec, hPi]

/-- **The adjoint of the insertion on a vector of the host**: `ι^*(ε w ⊗ x) = ∑_h r(a(e_h ⊗ x)) w(·, h)`. -/
theorem cupIns_adj_concat (w : Gm × Gh → ℂ) (x : Gm → ℂ) :
    ιNᴴ *ᵥ (fun p => (εE *ᵥ w) p.1 * x p.2) =
      ∑ h1 : Gh, rM (capAt M sort pc c (Pi.single h1 1) x) *ᵥ fun m1 => w (m1, h1) := by
  have hw : (fun p : Eh × Gm => (εE *ᵥ w) p.1 * x p.2) =
      ∑ m1 : Gm, ∑ h1 : Gh, w (m1, h1) •
        fun p : Eh × Gm => (εE *ᵥ fun r => (Pi.single m1 1 : Gm → ℂ) r.1 * (Pi.single h1 1 : Gh → ℂ) r.2) p.1 * x p.2 := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hcol : ∀ h1 : Gh, (fun m1 => w (m1, h1)) = ∑ m1 : Gm, w (m1, h1) • (Pi.single m1 1 : Gm → ℂ) := by
    intro h1
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, cupIns_adj_mulVec, hcol]
  rw [Finset.sum_comm]
  rfl

/-- The concatenation onto the empty second string, on any vector: the sum of the right actions. -/
theorem rightConc_mulVec (u : Gm × G0 → ℂ) :
    rightConc M sort *ᵥ u = ∑ a : Gs, rM (Pi.single a 1) *ᵥ fun r => u (r, (a, ())) := by
  funext p
  obtain ⟨g, t⟩ := p
  rw [Finset.sum_apply]
  exact strConcat_mulVec_apply (shoreKindCharts M) sort [true] [] u g t

/-- The unit of the host read through the concatenation of the empty string, `C_∅^* u_E`. -/
def padUnitVec : (Gm × G0) × Gh → ℂ := (padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort pc

theorem rightConc_padUnitVec (h1 : Gh) :
    rightConc M sort *ᵥ (fun r => padUnitVec M sort pc (r, h1)) =
      fun m => (εEᴴ *ᵥ hostUnit M sort pc) (m, h1) := by
  have hco : rightConc M sort * (rightConc M sort)ᴴ = 1 :=
    strConcatTo_coisometry (shoreKindCharts M) sort [true] [] [true] rfl
  have e : (rightConc M sort ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ padUnitVec M sort pc = εEᴴ *ᵥ hostUnit M sort pc := by
    have hC : padConc (shoreKindCharts M) sort [] = εE * (rightConc M sort ⊗ₖ (1 : Matrix Gh Gh ℂ)) := rfl
    rw [padUnitVec, Matrix.mulVec_mulVec, hC, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  funext m
  have := congrFun e (m, h1)
  rw [kron_one_mulVec_at] at this
  exact this

theorem capAt_cut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (y : Gh → ℂ) (x : Gm → ℂ) :
    capAt M sort pc c y (Pm *ᵥ x) = capAt M sort pc c y x := by
  have h1 : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cut M sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPi, normCapN_cut M sort pc c hQi hPi]
  unfold capAt
  have h2 : (fun r : Gh × Gm => y r.1 * (Pm *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [h2, Matrix.mulVec_mulVec, h1]

variable {M sort pc c} in
/-- **The contraction of the padded unit of the host**: contracting `C_∅^* u_E` with `e_h` on the left and `e_m`
on the right through the normalised cap and multiplying the three lists gives `c^{-1/2} a(e_h ⊗ e_m)`. -/
theorem hostUnit_contract (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (hh : Gh) (m : Gm) :
    ∑ h1 : Gh, ∑ η : Gs, ∑ m1 : Gm, padUnitVec M sort pc ((m1, (η, ())), h1) •
      (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort
        (capAt M sort pc c (Pi.single hh 1) (Pi.single m1 1)) (Pi.single η 1))
        (capAt M sort pc c (Pi.single h1 1) (Pi.single m 1)) =
      sN • capAt M sort pc c (Pi.single hh 1) (Pi.single m 1) := by
  have hr : ∀ (x : Gm → ℂ) (μ : Gs → ℂ), (shoreFamily M).frameProd sort (capAt M sort pc c (Pi.single hh 1) x) μ =
      capAt M sort pc c (Pi.single hh 1) (rM μ *ᵥ x) := fun x μ =>
    (normCapN_right_vec M sort pc c (Pi.single hh 1) x μ).symm
  have hcol : ∀ (η : Gs) (h1 : Gh), (∑ m1 : Gm, padUnitVec M sort pc ((m1, (η, ())), h1) • (Pi.single m1 1 : Gm → ℂ)) =
      fun r => padUnitVec M sort pc ((r, (η, ())), h1) := by
    intro η h1
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hw0 : εE *ᵥ (εEᴴ *ᵥ hostUnit M sort pc) = hostUnit M sort pc := by
    rw [Matrix.mulVec_mulVec, hco, Matrix.one_mulVec]
  simp only [hr]
  calc ∑ h1 : Gh, ∑ η : Gs, ∑ m1 : Gm, padUnitVec M sort pc ((m1, (η, ())), h1) •
        capAt M sort pc c (Pi.single hh 1) (rM (capAt M sort pc c (Pi.single h1 1) (Pi.single m 1)) *ᵥ
          (rM (Pi.single η 1) *ᵥ Pi.single m1 1))
      = capMat M sort pc c (Pi.single hh 1) *ᵥ ∑ h1 : Gh, rM (capAt M sort pc c (Pi.single h1 1) (Pi.single m 1)) *ᵥ
          ∑ η : Gs, rM (Pi.single η 1) *ᵥ
            ∑ m1 : Gm, padUnitVec M sort pc ((m1, (η, ())), h1) • (Pi.single m1 1 : Gm → ℂ) := by
        simp only [capAt_eq, Matrix.mulVec_sum, Matrix.mulVec_smul]
    _ = capMat M sort pc c (Pi.single hh 1) *ᵥ ∑ h1 : Gh, rM (capAt M sort pc c (Pi.single h1 1) (Pi.single m 1)) *ᵥ
          fun m1 => (εEᴴ *ᵥ hostUnit M sort pc) (m1, h1) := by
        simp only [hcol]
        congr 1
        refine Finset.sum_congr rfl fun h1 _ => ?_
        rw [← rightConc_padUnitVec M sort pc h1, rightConc_mulVec]
    _ = capMat M sort pc c (Pi.single hh 1) *ᵥ (ιNᴴ *ᵥ (fun p => hostUnit M sort pc p.1 * (Pi.single m 1 : Gm → ℂ) p.2)) := by
        rw [← cupIns_adj_concat, hw0]
    _ = sN • capAt M sort pc c (Pi.single hh 1) (Pi.single m 1) := by
        rw [cupIns_adj_hostUnit hp hQi hPi hQh hPh hEh hc h, Matrix.mulVec_smul, ← capAt_eq, capAt_cut M sort pc c hQi hPi]

/-- **A map that carries the two multiplications kills the contraction**: if `(1 ⊗ g ⊗ 1) v = 0` for a vector `v`
of `M ⊗ 𝒩 ⊗ H`, then `g` kills every contraction of `v` through the cap. -/
theorem contract_zero_of_kill {W : Type} [Fintype W] [DecidableEq W] (lW rW : (Gs → ℂ) → Matrix W W ℂ)
    (g : Matrix W Gs ℂ)
    (hg : ∀ η, g * listLeft (shoreFamily M) sort η = lW η * g ∧ g * listRight (shoreFamily M) sort η = rW η * g)
    (v : (Gm × G0) × Gh → ℂ)
    (h0 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ v = 0)
    (α : Gm → Gs → ℂ) (β : Gh → Gs → ℂ) :
    g *ᵥ (∑ h1 : Gh, ∑ η : Gs, ∑ m1 : Gm, v ((m1, (η, ())), h1) •
      (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort (α m1) (Pi.single η 1)) (β h1)) = 0 := by
  have hfp : ∀ x y z : Gs → ℂ, g *ᵥ (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort x y) z =
      rW z *ᵥ (lW x *ᵥ (g *ᵥ y)) := by
    intro x y z
    rw [← listRight_mulVec_frameProd M sort z ((shoreFamily M).frameProd sort x y), ← listLeft_mulVec_frameProd M sort x y,
      Matrix.mulVec_mulVec, (hg z).2,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := g), (hg x).1, ← Matrix.mulVec_mulVec]
  have hgE : ∀ (w : W) (η : Gs) (t : strType q []),
      (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) w (η, t) = g w η := by
    intro w η t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emptyIns, Matrix.of_apply]
    rw [Finset.sum_eq_single η (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  have hz : ∀ (m1 : Gm) (h1 : Gh), (∑ η : Gs, v ((m1, (η, ())), h1) • (g *ᵥ (Pi.single η 1 : Gs → ℂ))) = 0 := by
    intro m1 h1
    funext w
    have e := congrFun h0 ((m1, w), h1)
    rw [kron_one_mulVec_at, one_kron_mulVec_at] at e
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hgE, sum_strNil, Pi.zero_apply] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc g *ᵥ (∑ h1 : Gh, ∑ η : Gs, ∑ m1 : Gm, v ((m1, (η, ())), h1) •
        (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort (α m1) (Pi.single η 1)) (β h1))
      = ∑ h1 : Gh, ∑ η : Gs, ∑ m1 : Gm, v ((m1, (η, ())), h1) •
          (rW (β h1) *ᵥ (lW (α m1) *ᵥ (g *ᵥ (Pi.single η 1 : Gs → ℂ)))) := by
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hfp]
    _ = ∑ h1 : Gh, ∑ m1 : Gm, rW (β h1) *ᵥ (lW (α m1) *ᵥ
          (∑ η : Gs, v ((m1, (η, ())), h1) • (g *ᵥ (Pi.single η 1 : Gs → ℂ)))) := by
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = 0 := by simp only [hz, Matrix.mulVec_zero, Finset.sum_const_zero]

/-- **A map of `𝒩` that kills every value of the normalised cap is zero**, as `a a^* = 1`. -/
theorem eq_zero_of_capAt {X : Type} [Fintype X] (g : Matrix X Gs ℂ) (hco : aN * aNᴴ = 1)
    (h : ∀ (hh : Gh) (m : Gm), g *ᵥ capAt M sort pc c (Pi.single hh 1) (Pi.single m 1) = 0) : g = 0 := by
  set aG : Matrix Gs (Gh × Gm) ℂ := (normCapN M sort pc c).submatrix (nilPt M sort) id with haG
  have hG : aG * aGᴴ = 1 := by
    ext z z'
    have e := congrFun (congrFun hco (nilPt M sort z)) (nilPt M sort z')
    simp only [haG, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id] at e ⊢
    rw [e]
    by_cases hz : z = z'
    · subst hz; simp
    · rw [Matrix.one_apply_ne hz, Matrix.one_apply_ne (fun e' => hz (congrArg Prod.fst e'))]
  have hgA : g * aG = 0 := by
    ext w ⟨hh, m⟩
    have e := congrFun (h hh m) w
    simp only [capAt, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply] at e
    simp only [haG, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.zero_apply]
    rw [← e]
  calc g = g * (aG * aGᴴ) := by rw [hG, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hgA, Matrix.zero_mul]

end Shore

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **A map of the list algebra that kills the padded unit of the host is zero** (Lemmas 15.40 and 15.48): at a
place `p_c`, a map `g : 𝒩 → W` that carries the left and right multiplications of the list algebra to two
families of maps of `W`, with `((1 ⊗ g) ⊗ 1) C_∅^* u_E = 0`, is zero. -/
theorem hostUnit_padded_faithful (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) {W : Type} [Fintype W] [DecidableEq W]
    (lW rW : (CodeFamily.Tup (shoreFamily M) sort → ℂ) → Matrix W W ℂ)
    (g : Matrix W (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hg : ∀ η, g * listLeft (shoreFamily M) sort η = lW η * g ∧ g * listRight (shoreFamily M) sort η = rW η * g)
    (h0 : (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ
        (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) *ᵥ
      ((padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort pc) = 0) : g = 0 := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, hpe⟩ := hpc
  have hpc' : IsPlace M sort pc := ⟨lnum, rnum, hl, hr, a, b, ha, hb, hpe⟩
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  obtain ⟨hp, -, hQh, hQi, hPh, hPi⟩ := isPlace_letterFacts M sort pc hpc'
  obtain ⟨hL, hR, -⟩ := isPlace_facts hpc'
  have hEh : (returning (shoreKindCharts M) sort pc (padded []))ᴴ = returning (shoreKindCharts M) sort pc (padded []) := by
    unfold returning returnProj
    rw [conjTranspose_mul, (hL _).2, (hR _ _).2, ← adjLeft_adjRight_comm]
  subst hpe
  obtain ⟨hgram, hpos⟩ := legCap_gram_shore M sort lnum rnum hl hr a b ha hb
  set c : ℝ := (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹
  have hco := normCapN_coiso M sort _ c hpos hgram
  have hs : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hpos
    exact_mod_cast (inv_pos.mpr this).ne'
  refine eq_zero_of_capAt M sort (place (shoreFamily M) sort lnum rnum a b) c g hco fun hh m => ?_
  have e := contract_zero_of_kill M sort lW rW g hg _ h0
    (fun m1 => capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single hh 1) (Pi.single m1 1))
    (fun h1 => capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single h1 1) (Pi.single m 1))
  have e2 := hostUnit_contract hp hQi hPi hQh hPh hEh hpos hgram hh m
  rw [show (padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort (place (shoreFamily M) sort lnum rnum a b) =
    padUnitVec M sort (place (shoreFamily M) sort lnum rnum a b) from rfl] at e
  rw [e2, Matrix.mulVec_smul] at e
  exact (smul_eq_zero.mp e).resolve_left hs

end Place

end SymPlGH.Paper.Section15Steps
