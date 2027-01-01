module

public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Reading a map out of two distinct lifted factors

The product lift and the composite passage have the same output Gram.
Thus the adjoint of the product identification recovers the full composite
passage. Reading the two factors successively gives ordered matrix
multiplication, with an independent lift as target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open scoped ComplexOrder in
private theorem chart_reads_recover {I J K : Type} [Fintype J] [Fintype K] [DecidableEq K]
    {H : Matrix I J ℂ} {T : Matrix I K ℂ} (V : Matrix J K ℂ)
    (hi : Vᴴ * V = 1) (ht : T = H * V) (hg : T * Tᴴ = H * Hᴴ) : T * Vᴴ = H := by
  have hv : (T * Vᴴ - H) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hi, Matrix.mul_one, ← ht, sub_self]
  have hh : (T * Vᴴ - H) * Hᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← ht, hg, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sub, ← Matrix.mul_assoc, hv, Matrix.zero_mul, hh, sub_self]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Vd" => strType q [false]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

variable {Xo' Xo₃ : Type} [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo₃] [DecidableEq Xo₃]
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo') (Xo' × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {cX₃ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo₃) (Xo₃ × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

private theorem chart_reads_composite (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX')
    (h : Y.Λ.L) (h' : Y'.Λ.L) (x₁ : Xo) (x₂ : Xo') (c p : Fin q) :
    ∑ g : G, ∑ k : Gh, Y.Λ.ψ ((g, (c, ())), x₁) (h, k) * liftPastDual Y' (k, x₂) (h', (p, ())) =
      (liftDualRead Y h x₁ * liftDualRead Y' h' x₂) c p := by
  simp only [psi_apply_split hpc Y, Finset.sum_mul]
  have e : ∀ g : G, ∑ k : Gh, ∑ e : Vd, liftPastDual Y ((g, (c, ())), x₁) (h, e) * (∑ g'' : G, Qh (g'', e) k) *
      liftPastDual Y' (k, x₂) (h', (p, ())) =
      ∑ e : Vd, liftPastDual Y ((g, (c, ())), x₁) (h, e) * ∑ g'' : G, liftPastDual Y' ((g'', e), x₂) (h', (p, ())) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g'' _ => ?_
    rw [← legHs_liftPastDual_apply hpc Y' (g'', e) x₂ (h', (p, ())), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.prodPUnit (Fin q)) _ _ fun e => ?_
  · simp only [liftDualRead, Matrix.of_apply, Finset.sum_mul]
    rfl

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
private theorem chart_reads_prodPsi_apply
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX')
    (a : Gh) (x₁ : Xo) (x₂ : Xo') (h : Y.Λ.L) (h' : Y'.Λ.L) (p : Vd) :
    (prodPsi Y Y' * freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η))
        (a, (x₁, x₂)) ((h, h'), p) =
      ∑ k : Gh, Y.Λ.ψ (a, x₁) (h, k) * liftPastDual Y' (k, x₂) (h', p) := by
  have hF : ∀ (m : (Y.Λ.L × Y'.Λ.L) × Gh),
      freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) m ((h, h'), p) =
        if m.1.1 = h then freeR (F := shoreFamily M) Vd Y'.Λ.bim.r (m.1.2, m.2) (h', p) else 0 := by
    rintro ⟨⟨l₁, l₂⟩, k₀⟩
    simp only [freeR, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [hF, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ h]
  simp only [Finset.mem_univ, ite_true, liftPastDual, Matrix.mul_apply, prodPsi, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Fintype.sum_prod_type (f := fun i : Y'.Λ.L × Gh => _ * (Y'.Λ.ψ _ i * _))]
  refine (Finset.sum_congr rfl fun l₂ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun k₀ _ => by ring

/-- The reads of a map out of two lifted factors are the products of the
individual reads, contracted with the original map in the given order. -/
theorem chart_reads_product (hpc : IsPlace M bundleSort pc)
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'}
    {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × (Xo × Xo'))
      ((Xo × Xo') × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
    {Y₂ : PlaceLift (M := M) (sort := bundleSort) (pc := pc) (Xo × Xo') cX₂}
    {W : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo₃ cX₃}
    {U : Matrix (Y.Λ.L × Y'.Λ.L) Y₂.Λ.L ℂ}
    (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U)
    {m : Matrix Xo₃ (Xo × Xo') ℂ} {ml : Matrix W.Λ.L Y₂.Λ.L ℂ} (hml : IsLiftOf Y₂ W m ml)
    (h : Y.Λ.L) (h' : Y'.Λ.L) (x : Xo₃) :
    ∑ g, (ml * Uᴴ) g (h, h') • liftDualRead W g x =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) • (liftDualRead Y h x₁ * liftDualRead Y' h' x₂) := by
  have hψ : Y₂.Λ.ψ * (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) = prodPsi Y Y' := by
    have hi : (U ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ * (U ⊗ₖ (1 : Matrix Gh Gh ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hU.1, Matrix.one_mul, Matrix.one_kronecker_one]
    have he := chart_reads_recover _ hi (productLift_psi_one hU)
      (Y₂.Λ.ψ_range.trans (prodPsi_mul_adj hpc).symm)
    rwa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at he
  have hr (η : G → ℂ) : ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) =
      W.Λ.bim.r η * (ml * Uᴴ) := by
    rw [Matrix.mul_assoc, productLift_adj_right hU, ← Matrix.mul_assoc, (hml.1 η).2, Matrix.mul_assoc]
  have hmat : liftPastDual W * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Vd Vd ℂ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ m) *
        (prodPsi Y Y' * freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η)) := by
    rw [liftPastDual, Matrix.mul_assoc, freeR_natural _ hr, ← Matrix.mul_assoc, kron_one_mul_split,
      ← Matrix.mul_assoc, hml.2.2, Matrix.mul_assoc _ Y₂.Λ.ψ, hψ, Matrix.mul_assoc]
  ext c p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liftDualRead, Matrix.of_apply, Finset.mul_sum]
  have e : ∀ g₀ : G, ∑ g, (ml * Uᴴ) g (h, h') * liftPastDual W ((g₀, (c, ())), x) (g, (p, ())) =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) * ∑ k : Gh, Y.Λ.ψ ((g₀, (c, ())), x₁) (h, k) *
        liftPastDual Y' (k, x₂) (h', (p, ())) := by
    intro g₀
    have k := congrFun (congrFun hmat ((g₀, (c, ())), x)) ((h, h'), (p, ()))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at k
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k
    rw [Fintype.sum_prod_type (f := fun x₂ : Xo × Xo' => m x x₂ * _)] at k
    simp only [chart_reads_prodPsi_apply] at k
    rw [← k]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [Finset.sum_comm (β := ℂ)]
  simp only [e]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact chart_reads_composite hpc Y Y' h h' x₁ x₂ c p

end SymPlGH.Paper.Section15Steps
