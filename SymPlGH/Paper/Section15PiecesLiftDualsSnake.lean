module

public import SymPlGH.Paper.Section15PiecesLiftDuals
public import SymPlGH.Paper.Section15StepsLiftsProductLaws

/-!
# The snake equations of the lifted cups, at the family of Lemma 15.67(a)

The lifted cups of two bundles `X̲`, `Y̲` whose objects are dual, with cups `w : ∅ → X ⊗ Y` and `w' : ∅ → Y ⊗ X` of
`𝔉₀` satisfying the snake equations, satisfy the snake equations on the bundles, the caps being the adjoints of the
cups: lifting respects composition (Lemma 15.71, *the calculus of the lifts*). The proof reads the two sides on the
padding `φ` of the lift of `Y`: the lifted cup is inserted through the padding of the product of the lifts, the cap
is read through the padding of the adjoint lift, and the unit of the unit object is a unit on the left.

* `colAfter`, `colBefore`: the insertion of a vector after and before a wire.
* `padProd_rightUnit₂`: a vector inserted after a lift, read on the padding of the product of two different lifts.

Paper: Lemmas 15.58, 15.67 and 15.71.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Padding

variable {Mt L₁ L₂ X₁ X₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- The insertion `x ↦ x ⊗ u` of a vector after a wire. -/
def colAfter (A : Type) [DecidableEq A] {B : Type} (u : B → ℂ) : Matrix (A × B) A ℂ :=
  Matrix.of fun p i => if p.1 = i then u p.2 else 0

/-- The insertion `x ↦ u ⊗ x` of a vector before a wire. -/
def colBefore (A : Type) [DecidableEq A] {B : Type} (u : B → ℂ) : Matrix (B × A) A ℂ :=
  Matrix.of fun p i => if p.2 = i then u p.1 else 0

/-- **A vector inserted after a lift, read on the padding of the product of two lifts**: if
`φ₂ (w ⊗ 1) = ∑_p c_p (Z_p ⊗ S_p u)` and `φ₁ (1 ⊗ Z_p) = (1 ⊗ R_p) φ₁`, then
`(1 ⊗ (∑_p c_p (R_p ⊗ S_p)) (1 ⊗ u)) φ₁ = (φ₁ ⊗ φ₂) ((1 ⊗ w) ⊗ 1)`. -/
theorem padProd_rightUnit₂ {ι : Type} [Fintype ι] (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ)
    (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) (w : X₂ → ℂ) (u : L₂ → ℂ) (c : ι → ℂ) (Z : ι → Matrix Mt Mt ℂ)
    (R : ι → Matrix L₁ L₁ ℂ) (S : ι → Matrix L₂ L₂ ℂ)
    (hQ : φ₂ * vecIns w = ∑ p, c p • padColumn (Z p) (S p *ᵥ u))
    (hZ : ∀ p, φ₁ * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ Z p) = (1 : Matrix Mt Mt ℂ) ⊗ₖ R p * φ₁) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ ((∑ p, c p • (R p ⊗ₖ S p)) * colAfter L₁ u) * φ₁ =
      padProd φ₁ φ₂ * (colAfter X₁ w ⊗ₖ (1 : Matrix Mt Mt ℂ)) := by
  ext ⟨m₁, l₁, l₂⟩ ⟨x, m⟩
  have hQe : ∀ a l, ∑ x', φ₂ (a, l) (x', m) * w x' = ∑ p, c p * (Z p a m * (S p *ᵥ u) l) := by
    intro a l
    have k := congrFun (congrFun hQ (a, l)) m
    simp only [vecIns, padColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at k
    exact k
  have hZe : ∀ p, ∑ a, φ₁ (m₁, l₁) (x, a) * Z p a m = ∑ k, R p l₁ k * φ₁ (m₁, k) (x, m) := by
    intro p
    have k := congrFun (congrFun (hZ p) (m₁, l₁)) (x, m)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  simp only [padProd, colAfter, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have e1 : (∑ x₁, (∑ a, φ₁ (m₁, l₁) (x, a) * φ₂ (a, l₂) (x₁, m)) * w x₁) =
      ∑ p, c p * (S p *ᵥ u) l₂ * ∑ a, φ₁ (m₁, l₁) (x, a) * Z p a m := by
    calc (∑ x₁, (∑ a, φ₁ (m₁, l₁) (x, a) * φ₂ (a, l₂) (x₁, m)) * w x₁)
        = ∑ a, φ₁ (m₁, l₁) (x, a) * ∑ x₁, φ₂ (a, l₂) (x₁, m) * w x₁ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [hQe, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  simp only [hZe, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A vector inserted before a lift, read on the padding `ψ` of the product of two lifts**: if `ψ₂` carries `R_p`
to `Z_p` and fixes `H`, and `∑_p c_p ψ₁ (S_p u ⊗ Z_p) = w ⊗ H`, then
`(ψ₁ ⊗ ψ₂) ((∑_p c_p (S_p ⊗ R_p)) (u ⊗ 1) ⊗ 1) = (1 ⊗ (w ⊗ 1)) ψ₂`. -/
theorem padProdPsi_leftUnit₂ {ι : Type} [Fintype ι] (ψ₁ : Matrix (Mt × X₁) (L₁ × Mt) ℂ)
    (ψ₂ : Matrix (Mt × X₂) (L₂ × Mt) ℂ) (w : X₁ → ℂ) (u : L₁ → ℂ)
    (c : ι → ℂ) (Z : ι → Matrix Mt Mt ℂ) (S : ι → Matrix L₁ L₁ ℂ) (R : ι → Matrix L₂ L₂ ℂ) (H : Matrix Mt Mt ℂ)
    (hQ : ∀ h x h', ∑ p, c p * ∑ h₁, (∑ l, ψ₁ (h, x) (l, h₁) * (S p *ᵥ u) l) * Z p h₁ h' = w x * H h h')
    (hZ : ∀ p, ψ₂ * (R p ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (Z p ⊗ₖ (1 : Matrix X₂ X₂ ℂ)) * ψ₂)
    (hH : (H ⊗ₖ (1 : Matrix X₂ X₂ ℂ)) * ψ₂ = ψ₂) :
    padProdPsi ψ₁ ψ₂ * (((∑ p, c p • (S p ⊗ₖ R p)) * colBefore L₂ u) ⊗ₖ (1 : Matrix Mt Mt ℂ)) =
      (1 : Matrix Mt Mt ℂ) ⊗ₖ colBefore X₂ w * ψ₂ := by
  ext ⟨h, x₁, x₂⟩ ⟨l, h₀⟩
  have hZe : ∀ p h₁, ∑ k, ψ₂ (h₁, x₂) (k, h₀) * R p k l = ∑ h', Z p h₁ h' * ψ₂ (h', x₂) (l, h₀) := by
    intro p h₁
    have k := congrFun (congrFun (hZ p) (h₁, x₂)) (l, h₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have hHe : ∑ h', H h h' * ψ₂ (h', x₂) (l, h₀) = ψ₂ (h, x₂) (l, h₀) := by
    have k := congrFun (congrFun hH (h, x₂)) (l, h₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  simp only [padProdPsi, colBefore, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hHe, Finset.mul_sum]
  simp only [← mul_assoc, ← hQ]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  have eR : ∀ p h₁ k₁ j, ∑ h', c p * (ψ₁ (h, x₁) (k₁, h₁) * (S p k₁ j * u j) * Z p h₁ h') * ψ₂ (h', x₂) (l, h₀) =
      ∑ k₂, c p * ψ₁ (h, x₁) (k₁, h₁) * S p k₁ j * u j * (ψ₂ (h₁, x₂) (k₂, h₀) * R p k₂ l) := by
    intro p h₁ k₁ j
    rw [← Finset.mul_sum, hZe p h₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [eR]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map beside a column: `(1 ⊗ A) (Z ⊗ v) = Z ⊗ A v`. -/
theorem one_kron_mul_padColumn {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] (A : Matrix L' L ℂ)
    (Z : Matrix Mt Mt ℂ) (v : L → ℂ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ A * padColumn Z v = padColumn Z (A *ᵥ v) := by
  ext ⟨m, l⟩ m'
  simp only [padColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Padding

section Bundled

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo₁ Xo₂ : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂]
  {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
    (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₂)
    (Xo₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₃ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo₁ × Xo₂))
    ((Xo₁ × Xo₂) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₂ cX₂}
  {Y₃ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo₁ × Xo₂) cX₃}
  {U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₃.Λ.L ℂ}

/-- **A lifted vector is a unit on the left of a product of two lifts**: for a map `m : X₁ ⊗ X₂ → X₂` with
`m (w ⊗ 1) = 1`, its lift `m^♮`, the identification `U` and a lifted vector `b` of `w`, `m^♮ U^* (b 𝟙 ⊗ 1) = 1`, read
on the padding `ψ` of the lift of `X₂`. -/
theorem liftedLeftUnit₂ (hpc : IsPlace M sort pc)
    (hU : IsProductLift Y₁ Y₂ Y₃ (1 : Matrix (Xo₁ × Xo₂) (Xo₁ × Xo₂) ℂ) U)
    {m : Matrix Xo₂ (Xo₁ × Xo₂) ℂ} {ml : Matrix Y₂.Λ.L Y₃.Λ.L ℂ} (hml : IsLiftOf Y₃ Y₂ m ml)
    {w : Xo₁ → ℂ} {b : Matrix Y₁.Λ.L G ℂ} (hv : IsLiftedVector Y₁ w b) (h : m * colBefore Xo₂ w = 1) :
    ml * Uᴴ * colBefore Y₂.Λ.L (b *ᵥ fun _ => 1) = 1 := by
  have hb := balanceWith_map_left (sort := sort) (rX := listRight (shoreFamily M) sort) (rX' := Y₁.Λ.bim.r)
    (lZ := adjLeft (Y := strType q [false]) (shoreFamily M) sort) (A := b) (fun η => (hv.1 η).2)
  have hQ : ∀ h₀ x h', ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
      ∑ h₁, (∑ l, Y₁.Λ.ψ (h₀, x) (l, h₁) * (Y₁.Λ.bim.r (Pi.single p.1 1) *ᵥ (b *ᵥ fun _ => 1)) l) *
        adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) h₁ h' =
      w x * legHs (shoreKindCharts M) sort pc h₀ h' := by
    intro h₀ x h'
    have k : Y₁.Λ.ψ * (b ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
        (Matrix.of fun (p : G × Gh) (h'' : Gh) => if p.2 = h'' then (1 : ℂ) else 0) =
        (Matrix.of fun (p : Gh × Xo₁) (h'' : Gh) => (if p.1 = h'' then (1 : ℂ) else 0) * w p.2) *
          legHs (shoreKindCharts M) sort pc := hv.2.2
    rw [Matrix.mul_assoc Y₁.Λ.ψ, hb] at k
    have k2 := congrFun (congrFun k (h₀, x)) h'
    exact ((psi_balance_rowIns_apply Y₁.Λ.ψ
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => Y₁.Λ.bim.r (Pi.single p.1 1))
      (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1)) b h₀ x h').symm.trans
      k2).trans (rowIns_mul_apply w (legHs (shoreKindCharts M) sort pc) h₀ x h')
  have hψl : ∀ p : G × G, Y₂.Λ.ψ * (Y₂.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) ⊗ₖ (1 : Matrix Xo₂ Xo₂ ℂ)) * Y₂.Λ.ψ :=
    fun p => Y₂.Λ.ψ_left _
  have hH : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo₂ Xo₂ ℂ)) * Y₂.Λ.ψ = Y₂.Λ.ψ := by
    rw [← Y₂.Λ.ψ_range, lift_psi_partial hpc Y₂]
  have core : padProdPsi Y₁.Λ.ψ Y₂.Λ.ψ * ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l *
        colBefore Y₂.Λ.L (b *ᵥ fun _ => 1)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ colBefore Xo₂ w * Y₂.Λ.ψ :=
    padProdPsi_leftUnit₂ Y₁.Λ.ψ Y₂.Λ.ψ w (b *ᵥ fun _ => 1)
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1))
      (fun p => Y₁.Λ.bim.r (Pi.single p.1 1))
      (fun p => Y₂.Λ.bim.l (Pi.single p.2 1)) (legHs (shoreKindCharts M) sort pc) hQ hψl hH
  have hpsi : Y₂.Λ.ψ * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ m * prodPsi Y₁ Y₂ *
        (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [kron_one_mul_split, ← Matrix.mul_assoc, hml.2.2, Matrix.mul_assoc, productLift_psi_one hU, Matrix.mul_assoc,
      ← kron_one_mul_split, hU.2.1, Matrix.mul_assoc]
  refine cancel_psi Y₂.Λ.ψ (legSize M) (shore_size_ne_zero M) (lift_ptrR_psi hpc Y₂) ?_
  rw [kron_one_mul_split (ml * Uᴴ), ← Matrix.mul_assoc, hpsi, Matrix.mul_assoc,
    ← kron_one_mul_split, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ m)]
  erw [core]
  rw [← Matrix.mul_assoc, ← one_kron_mul_split, h, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.mul_one, Matrix.one_mul]

/-- **A lifted vector of a product inserted after a lift, read on the paddings**: for a lifted vector `b` of `w` in
the lift of `X_a ⊗ X_b`, identified with the product by `U`, and the vector `c = U b 𝟙` of the product,
`(1 ⊗ π (1 ⊗ c)) φ₁ = (φ₁ ⊗ (φ_a ⊗ φ_b)) ((1 ⊗ w) ⊗ 1)`, `π` the balance of the junction of `X₁` and `X_a`. -/
theorem liftedRightIns₂ (hpc : IsPlace M sort pc) {Xa Xb : Type} [Fintype Xa] [DecidableEq Xa] [Fintype Xb]
    [DecidableEq Xb]
    {cXa : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xa)
      (Xa × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cXb : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xb)
      (Xb × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cXj : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xa × Xb))
      ((Xa × Xb) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Ya : PlaceLift (M := M) (sort := sort) (pc := pc) Xa cXa} {Yb : PlaceLift (M := M) (sort := sort) (pc := pc) Xb cXb}
    {Yj : PlaceLift (M := M) (sort := sort) (pc := pc) (Xa × Xb) cXj} {Uj : Matrix (Ya.Λ.L × Yb.Λ.L) Yj.Λ.L ℂ}
    (hU : IsProductLift Ya Yb Yj (1 : Matrix (Xa × Xb) (Xa × Xb) ℂ) Uj)
    {w : Xa × Xb → ℂ} {bj : Matrix Yj.Λ.L G ℂ} (hv : IsLiftedVector Yj w bj) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ ((∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (Y₁.Λ.bim.r (Pi.single p.1 1) ⊗ₖ (Ya.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Yb.Λ.L Yb.Λ.L ℂ)))) *
          colAfter Y₁.Λ.L (Uj *ᵥ (bj *ᵥ fun _ => 1))) * Y₁.Λ.φ =
      padProd Y₁.Λ.φ (padProd Ya.Λ.φ Yb.Λ.φ) * (colAfter Xo₁ w ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hφP : Y₁.Λ.φ * ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ legMs (q := q) sort pc) = Y₁.Λ.φ := by
    rw [← Y₁.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y₁]
  have hb := balanceWith_map_right (sort := sort)
    (rX := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (lZ := listLeft (shoreFamily M) sort) (lZ' := Yj.Λ.bim.l) (A := bj) (fun η => (hv.1 η).1)
  have hQj : Yj.Λ.φ * vecIns w = ∑ p : G × G,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        padColumn (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
          legMs (q := q) sort pc) (Yj.Λ.bim.l (Pi.single p.2 1) *ᵥ (bj *ᵥ fun _ => 1)) := by
    have k : Yj.Λ.φ * vecIns w = ((1 : Matrix Gm Gm ℂ) ⊗ₖ bj) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc := hv.2.1
    rw [k, hb]
    exact balance_colIns _ _ _ bj _
  have hQ : padProd Ya.Λ.φ Yb.Λ.φ * vecIns w = ∑ p : G × G,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        padColumn (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
          legMs (q := q) sort pc)
          ((Ya.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Yb.Λ.L Yb.Λ.L ℂ)) *ᵥ (Uj *ᵥ (bj *ᵥ fun _ => 1))) := by
    rw [← productLift_phi_one hU, Matrix.mul_assoc, hQj, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, one_kron_mul_padColumn, Matrix.mulVec_mulVec, hU.2.2.1, ← Matrix.mulVec_mulVec]
  have hZ : ∀ p : G × G, Y₁.Λ.φ * ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
        legMs (q := q) sort pc)) = (1 : Matrix Gm Gm ℂ) ⊗ₖ Y₁.Λ.bim.r (Pi.single p.1 1) * Y₁.Λ.φ := by
    intro p
    have hφr : Y₁.Λ.φ * ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y₁.Λ.bim.r (Pi.single p.1 1) * Y₁.Λ.φ := Y₁.Λ.φ_right _
    rw [one_kron_mul_split, ← Matrix.mul_assoc, hφr, Matrix.mul_assoc, hφP]
  exact padProd_rightUnit₂ Y₁.Λ.φ (padProd Ya.Λ.φ Yb.Λ.φ) w (Uj *ᵥ (bj *ᵥ fun _ => 1))
    (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
    (fun p => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
      legMs (q := q) sort pc)
    (fun p => Y₁.Λ.bim.r (Pi.single p.1 1))
    (fun p => Ya.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Yb.Λ.L Yb.Λ.L ℂ)) hQ hZ

end Bundled

/-! ### The unit object is a unit on the left of every bundle -/

section UnitLaw

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

variable (b : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

theorem juxtUnit_incl :
    ((U0).juxt b).X.incl = (Matrix.of fun z (p : (U0).X.Xo × b.X.Xo) => b.X.incl z p.2 :
      Matrix (stringWire d b.X.word) ((U0).X.Xo × b.X.Xo) ℂ) := by
  ext z ⟨u, x⟩
  obtain ⟨⟩ := u
  show ((1 : Matrix Unit Unit ℂ) ⊗ₖ b.X.incl) ((), z) ((), x) = b.X.incl z x
  simp [Matrix.kroneckerMap_apply]

/-- **The left unitor `X → ∅ ⊗ X` is a map of `𝔉₀`**: the identity of the string, compressed. -/
theorem f0Map_insL_unit :
    F0Map b.X ((U0).juxt b).X (colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ))) := by
  refine ⟨(1 : Matrix (stringWire d b.X.word) (stringWire d b.X.word) ℂ), FineMap.id b.X.word, ?_, ?_⟩
  · rw [juxtUnit_incl, Matrix.one_mul, Matrix.mul_one]
    ext z z'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    change _ = ∑ u : Unit, ∑ x, _
    simp
  · rw [juxtUnit_incl, Matrix.mul_one]
    ext ⟨u, x⟩ y
    have e := congrFun (congrFun b.X.iso x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
    obtain ⟨⟩ := u
    simp only [colBefore, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Matrix.one_apply] at e
    exact e.symm

/-- The lifted unit vector `e = u_∅(𝟙)` of the unit object. -/
abbrev unitVecE : (U0).L → ℂ := unitBundleLift M xfer roots conj keep positive d hpc *ᵥ fun _ => (1 : ℂ)

/-- **The unit object is a unit on the left of every bundle**: `(e^* ⊗ 1) U Λ = 1` for the identification `U` of the
lift of `∅ ⊗ X` and the lift `Λ` of the left unitor. -/
theorem unit_leftUnit {U₀ : Matrix ((U0).L × b.L) ((U0).juxt b).L ℂ}
    (hU₀ : IsProductLift (U0).base b.base ((U0).juxt b).base
      (1 : Matrix ((U0).X.Xo × b.X.Xo) ((U0).X.Xo × b.X.Xo) ℂ) U₀)
    {Λ : Matrix ((U0).juxt b).L b.L ℂ}
    (hΛ : IsLiftOf b.base ((U0).juxt b).base (colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ))) Λ) :
    (colBefore b.L (unitVecE M xfer roots conj keep positive d hpc))ᴴ * U₀ * Λ = 1 := by
  have hv := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hml := isLiftOf_adjoint hpc hΛ
  have h : (colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ)))ᴴ *
      colBefore b.X.Xo ((U0).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) = 1 := by
    rw [unitRange_incl_ones M xfer roots conj keep positive d hpc]
    ext x y
    simp only [colBefore, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.one_apply]
    change ∑ _u : Unit, _ = _
    by_cases hxy : x = y <;> simp [hxy]
  have k := liftedLeftUnit₂ hpc hU₀ hml hv h
  have k2 := congrArg Matrix.conjTranspose k
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at k2
  rw [← Matrix.mul_assoc] at k2
  exact k2

/-- **The unit object is a unit on the left, read on the paddings**: `(1 ⊗ (e^* ⊗ 1)) (φ_∅ ⊗ φ_X) (λ^* ⊗ 1) = φ_X`. -/
theorem unit_padding {U₀ : Matrix ((U0).L × b.L) ((U0).juxt b).L ℂ}
    (hU₀ : IsProductLift (U0).base b.base ((U0).juxt b).base
      (1 : Matrix ((U0).X.Xo × b.X.Xo) ((U0).X.Xo × b.X.Xo) ℂ) U₀)
    {Λ : Matrix ((U0).juxt b).L b.L ℂ}
    (hΛ : IsLiftOf b.base ((U0).juxt b).base (colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ))) Λ) :
    (1 : Matrix _ _ ℂ) ⊗ₖ (colBefore b.L (unitVecE M xfer roots conj keep positive d hpc))ᴴ *
      padProd (U0).base.Λ.φ b.base.Λ.φ *
      (colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ)) ⊗ₖ (1 : Matrix _ _ ℂ)) =
      b.base.Λ.φ := by
  rw [← productLift_phi_one hU₀, Matrix.mul_assoc, Matrix.mul_assoc, hΛ.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← one_kron_mul_split, ← one_kron_mul_split, unit_leftUnit M xfer roots conj keep positive d hpc b hU₀ hΛ,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-! ### The first snake equation of the lifted cups -/

variable (a : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The first snake equation of the lifted cups** (Lemma 15.71, *the calculus of the lifts*): for cups
`w : ∅ → X ⊗ Y` and `w' : ∅ → Y ⊗ X` of `𝔉₀` with `(w'^* ⊗ 1)(1 ⊗ w) = 1` on `Y`, their lifts `f̲`, `f̲'` and the
identifications `U`, `U'` of rule (L2), the lifted cups `c = U f̲ e` and `c' = U' f̲' e` satisfy
`(c'^* ⊗ 1)(1 ⊗ c) = 1` on the bundle `Y̲`. -/
theorem liftedCup_zig {U : Matrix (a.L × b.L) (a.juxt b).L ℂ} {U' : Matrix (b.L × a.L) (b.juxt a).L ℂ}
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hU' : IsProductLift b.base a.base (b.juxt a).base (1 : Matrix (b.X.Xo × a.X.Xo) (b.X.Xo × a.X.Xo) ℂ) U')
    {w : Matrix (a.juxt b).X.Xo (U0).X.Xo ℂ} {fl : Matrix (a.juxt b).L (U0).L ℂ}
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl)
    {w' : Matrix (b.juxt a).X.Xo (U0).X.Xo ℂ} {fl' : Matrix (b.juxt a).L (U0).L ℂ}
    (hfl' : IsLiftOf (U0).base (b.juxt a).base w' fl')
    (hzig : ∀ y y'' : b.X.Xo, ∑ x : a.X.Xo, star (w' (y, x) ()) * w (x, y'') () = if y = y'' then 1 else 0)
    (y y'' : b.L) :
    ∑ x : a.L, star (liftedCupCol M xfer roots conj keep positive d hpc b a U' fl' (y, x) ()) *
        liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x, y'') () = if y = y'' then 1 else 0 := by
  obtain ⟨U₀, hU₀⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d (U0) b
  obtain ⟨Λ, hΛ⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := b) (B' := (U0).juxt b) ⟨1, one_ne_zero, by rw [one_smul]; exact f0Map_insL_unit M xfer roots conj keep positive d hpc b⟩
  have hu := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hvJ := liftedVector_of_lift hfl hu
  have hA := liftedRightIns₂ hpc (Y₁ := b.base) hU hvJ
  have hC := unit_padding M xfer roots conj keep positive d hpc b hU₀ hΛ
  have hfl'a := isLiftOf_adjoint hpc hfl'
  set e0 : Matrix (U0).L Unit ℂ := unitVecL M xfer roots conj keep positive d hpc with he0
  set C' : Matrix (b.L × a.L) Unit ℂ := U' * (fl' * e0) with hC'
  have hB : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (C'ᴴ : Matrix Unit (b.base.Λ.L × a.base.Λ.L) ℂ) * padProd b.base.Λ.φ a.base.Λ.φ =
      (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (e0ᴴ : Matrix Unit (U0).base.Λ.L ℂ) * (U0).base.Λ.φ *
        (w'ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) := by
    rw [hC', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, one_kron_mul_split, one_kron_mul_split,
      Matrix.mul_assoc, Matrix.mul_assoc, productLift_phi_one_adj hU', Matrix.mul_assoc, hfl'a.2.1]
  have eB : ∀ m a2 x'' xx, ∑ y, ∑ x, star (C' (y, x) ()) * ∑ a1, b.base.Λ.φ (m, y) (x'', a1) *
        a.base.Λ.φ (a1, x) (xx, a2) =
      ∑ l, star (e0 l ()) * ((U0).base.Λ.φ (m, l) ((), a2) * star (w' (x'', xx) ())) := by
    intro m a2 x'' xx
    have k := congrFun (congrFun hB (m, ())) ((x'', xx), a2)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, padProd,
      Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at k
    haveI : Unique ((U0).X.Xo) := inferInstanceAs (Unique Unit)
    simp only [Fintype.sum_unique] at k
    simp only [Fintype.sum_prod_type]
    refine k.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; rfl
  have he0v : ∀ l, e0 l () = unitVecE M xfer roots conj keep positive d hpc l := fun l => by
    simp [he0, unitVecL, tupOnesCol, unitVecE, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have eC : ∀ m y'' x'' m', ∑ l, star (e0 l ()) * ∑ a2, (U0).base.Λ.φ (m, l) ((), a2) *
        b.base.Λ.φ (a2, y'') (x'', m') = b.base.Λ.φ (m, y'') (x'', m') := by
    intro m y'' x'' m'
    have k := congrFun (congrFun hC (m, y'')) (x'', m')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, padProd,
      colBefore, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, apply_ite star, star_zero] at k
    simp only [he0v]
    haveI : Unique ((U0).X.Xo) := inferInstanceAs (Unique Unit)
    simp only [Fintype.sum_unique] at k
    simp only [Fintype.sum_prod_type]
    exact k
  have hwv : ∀ p, (w *ᵥ ((U0).X.inclᴴ *ᵥ fun _ => (1 : ℂ))) p = w p () := fun p => by
    rw [unitRange_incl_ones M xfer roots conj keep positive d hpc]
    haveI : Unique ((U0).X.Xo) := inferInstanceAs (Unique Unit)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_unique]
    rfl
  set Crow : Matrix Unit (b.base.Λ.L × a.base.Λ.L) ℂ := C'ᴴ with hCrow
  set Cap : Matrix b.base.Λ.L (b.base.Λ.L × (a.base.Λ.L × b.base.Λ.L)) ℂ :=
    (Crow ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)).submatrix (fun y => ((), y)) (Equiv.prodAssoc _ _ _).symm with hCap
  have hCapK : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ Cap =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (Crow ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ))).submatrix
        (fun p => (p.1, ((), p.2))) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm) := by
    ext ⟨m, y⟩ ⟨m', p⟩
    simp [hCap, Matrix.kroneckerMap_apply]
  have hS3 : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ Cap * padProd b.base.Λ.φ (padProd a.base.Λ.φ b.base.Λ.φ) =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (Crow ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)) *
        padProd (padProd b.base.Λ.φ a.base.Λ.φ) b.base.Λ.φ).submatrix (fun p => (p.1, ((), p.2)))
          (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)) := by
    rw [padProd_assoc, hCapK, Matrix.submatrix_mul_equiv]
  have hS45 : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (Crow ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)) *
        padProd (padProd b.base.Λ.φ a.base.Λ.φ) b.base.Λ.φ =
      (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ ((e0ᴴ : Matrix Unit (U0).base.Λ.L ℂ) ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)) *
        padProd (U0).base.Λ.φ b.base.Λ.φ *
        ((w'ᴴ ⊗ₖ (1 : Matrix b.X.Xo b.X.Xo ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) := by
    rw [padProd_one_kron, padProd_one_kron, padProd_mul_kron, padProd_one, padProd_one', ← hB]
  have hF0 : ((w'ᴴ ⊗ₖ (1 : Matrix b.X.Xo b.X.Xo ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)).submatrix id
        (Equiv.prodCongr (Equiv.prodAssoc b.X.Xo a.X.Xo b.X.Xo).symm (Equiv.refl ((shoreFamily M).Tup bundleSort × strType q [true]))) *
      (colAfter b.X.Xo (w *ᵥ ((U0).X.inclᴴ *ᵥ fun _ => (1 : ℂ))) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) =
      colBefore b.X.Xo (fun _ : (U0).X.Xo => (1 : ℂ)) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) := by
    ext ⟨⟨u, y⟩, m⟩ ⟨x'', m'⟩
    obtain ⟨⟩ := u
    have hz := hzig x'' y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, colAfter, colBefore, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodCongr_apply,
      Prod.map, Equiv.prodAssoc_symm_apply, Equiv.refl_apply, id, hwv, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    by_cases hm : m = m'
    · simp only [hm, if_true]
      exact hz.trans (if_congr eq_comm rfl rfl)
    · simp only [hm, if_false]
  have hBalC : balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l *
      (show Matrix (b.base.Λ.L × a.base.Λ.L) Unit ℂ from C') = C' := by
    rw [← hU'.2.1, hC']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U'ᴴ U', hU'.1, Matrix.one_mul]
  have hBalH : (balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l)ᴴ =
      balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l := by
    rw [← hU'.2.1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hbal : ∀ y1 xx, ∑ y, ∑ x, star (C' (y, x) ()) *
      balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l (y, x) (y1, xx) = star (C' (y1, xx) ()) := by
    intro y1 xx
    have k := congrFun (congrFun hBalC (y1, xx)) ()
    rw [← k, Matrix.mul_apply, star_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have h2 := congrFun (congrFun hBalH (y, x)) (y1, xx)
    rw [Matrix.conjTranspose_apply] at h2
    rw [star_mul', ← h2, mul_comm]
  set Zm : Matrix b.base.Λ.L b.base.Λ.L ℂ := Matrix.of fun y'' y => ∑ x, star (C' (y, x) ()) *
    (U *ᵥ ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ))) (x, y'') with hZm
  have hZ1 : Cap * ((∑ p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort,
      coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p •
        (b.base.Λ.bim.r (Pi.single p.1 1) ⊗ₖ (a.base.Λ.bim.l (Pi.single p.2 1) ⊗ₖ
          (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)))) *
      colAfter b.base.Λ.L ((U *ᵥ ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) :
        a.base.Λ.L × b.base.Λ.L → ℂ))) = Zm := by
    have hPi : (∑ p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort,
        coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) p •
          (b.base.Λ.bim.r (Pi.single p.1 1) ⊗ₖ (a.base.Λ.bim.l (Pi.single p.2 1) ⊗ₖ
            (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)))) =
        (balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l ⊗ₖ (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      ext ⟨y, x, z⟩ ⟨y', x', z'⟩
      simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
        Equiv.prodAssoc_symm_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    have hCB : Crow * balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l = Crow := by
      have k := congrArg Matrix.conjTranspose hBalC
      rw [Matrix.conjTranspose_mul, hBalH] at k
      exact k
    have hCapPi : Cap * (balanceWith bundleSort b.base.Λ.bim.r a.base.Λ.bim.l ⊗ₖ
        (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        Cap := by
      rw [hCap, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hCB, Matrix.one_mul]
    rw [hPi, ← Matrix.mul_assoc, hCapPi]
    ext y'' y1
    simp only [hCap, hZm, hCrow, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      colAfter, Matrix.of_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Equiv.prodAssoc_symm_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rfl
  have hCrel : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ
        (colBefore b.L (unitVecE M xfer roots conj keep positive d hpc))ᴴ =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ ((e0ᴴ : Matrix Unit (U0).base.Λ.L ℂ) ⊗ₖ
        (1 : Matrix b.base.Λ.L b.base.Λ.L ℂ))).submatrix (fun p => (p.1, ((), p.2))) id := by
    ext ⟨m, y⟩ ⟨m', l, y'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, colBefore, Matrix.of_apply,
      Matrix.submatrix_apply, id, Matrix.one_apply, he0v]
    by_cases hy : y' = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  have hmain : (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true]) ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ Zm * b.base.Λ.φ = b.base.Λ.φ := by
    rw [← hZ1, one_kron_mul_split, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hS3, hS45,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.mul_assoc, hF0]
    refine Eq.trans ?_ hC
    rw [hCrel, Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]
    rfl
  have hZ : Zm = 1 := cancel_phi b.base.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc b.base)
    (by rw [hmain, Matrix.one_kronecker_one, Matrix.one_mul])
  have k := congrFun (congrFun hZ y'') y
  simp only [hZm, Matrix.of_apply, Matrix.one_apply] at k
  have hc' : ∀ p, C' p () = (U' *ᵥ ((fl' * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
      fun _ => (1 : ℂ))) p := fun p => liftedCupCol_eq M xfer roots conj keep positive d hpc b a U' fl' p
  simp only [hc'] at k
  simp only [liftedCupCol_eq]
  rw [k]
  exact if_congr eq_comm rfl rfl


/-- **The second snake equation of the lifted cups**: the first one for the pair `(Y, X)`, conjugated:
`(1 ⊗ c'^*)(c ⊗ 1) = 1` on the bundle `X̲`, from the snake equation `(w^* ⊗ 1)(1 ⊗ w') = 1` on `X`. -/
theorem liftedCup_zag {U : Matrix (a.L × b.L) (a.juxt b).L ℂ} {U' : Matrix (b.L × a.L) (b.juxt a).L ℂ}
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hU' : IsProductLift b.base a.base (b.juxt a).base (1 : Matrix (b.X.Xo × a.X.Xo) (b.X.Xo × a.X.Xo) ℂ) U')
    {w : Matrix (a.juxt b).X.Xo (U0).X.Xo ℂ} {fl : Matrix (a.juxt b).L (U0).L ℂ}
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl)
    {w' : Matrix (b.juxt a).X.Xo (U0).X.Xo ℂ} {fl' : Matrix (b.juxt a).L (U0).L ℂ}
    (hfl' : IsLiftOf (U0).base (b.juxt a).base w' fl')
    (hzag : ∀ x x'' : a.X.Xo, ∑ y : b.X.Xo, star (w (x, y) ()) * w' (y, x'') () = if x = x'' then 1 else 0)
    (x x'' : a.L) :
    ∑ y : b.L, liftedCupCol M xfer roots conj keep positive d hpc a b U fl (x, y) () *
        star (liftedCupCol M xfer roots conj keep positive d hpc b a U' fl' (y, x'') ()) =
      if x = x'' then 1 else 0 := by
  have h := liftedCup_zig M xfer roots conj keep positive d hpc a b hU' hU hfl' hfl hzag x x''
  have h2 := congrArg star h
  rw [star_sum] at h2
  simp only [star_mul', star_star, apply_ite star, star_one, star_zero] at h2
  rw [← h2]

end UnitLaw

/-! ### The snake equations of the lifted cups on the words of lifts -/

section WordSnakes

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (a b : LiftObj M xfer roots conj keep positive d hpc)

/-- **The snake equations of the lifted cups, on the words of lifts** (Lemma 15.71): for cups `w : ∅ → X ⊗ Y` and
`w' : ∅ → Y ⊗ X` of `𝔉₀` satisfying the two snake equations, the lifted cup `coev = 1_𝒩 ⊗ U f̲ e` of `[a, b]` and
the lifted cap `ev = (1_𝒩 ⊗ U' f̲' e)^*` of `[b, a]` satisfy `(ev ⊗_𝒩 1_b)(1_b ⊗_𝒩 coev) = 1_b` and
`(1_a ⊗_𝒩 ev)(coev ⊗_𝒩 1_a) = 1_a`. -/
theorem liftedCup_word_snakes {U : Matrix (a.L × b.L) (a.juxt b).L ℂ} {U' : Matrix (b.L × a.L) (b.juxt a).L ℂ}
    (hU : IsProductLift a.base b.base (a.juxt b).base (1 : Matrix (a.X.Xo × b.X.Xo) (a.X.Xo × b.X.Xo) ℂ) U)
    (hU' : IsProductLift b.base a.base (b.juxt a).base (1 : Matrix (b.X.Xo × a.X.Xo) (b.X.Xo × a.X.Xo) ℂ) U')
    {w : Matrix (a.juxt b).X.Xo (U0).X.Xo ℂ} {fl : Matrix (a.juxt b).L (U0).L ℂ}
    (hfl : IsLiftOf (U0).base (a.juxt b).base w fl)
    {w' : Matrix (b.juxt a).X.Xo (U0).X.Xo ℂ} {fl' : Matrix (b.juxt a).L (U0).L ℂ}
    (hfl' : IsLiftOf (U0).base (b.juxt a).base w' fl')
    (hzig : ∀ y y'' : b.X.Xo, ∑ x : a.X.Xo, star (w' (y, x) ()) * w (x, y'') () = if y = y'' then 1 else 0)
    (hzag : ∀ x x'' : a.X.Xo, ∑ y : b.X.Xo, star (w (x, y) ()) * w' (y, x'') () = if x = x'' then 1 else 0) :
    @HMul.hMul (Matrix (LL k [b]) (LL k [b, a, b]) ℂ) (Matrix (LL k [b, a, b]) (LL k [b]) ℂ)
        (Matrix (LL k [b]) (LL k [b]) ℂ) _
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b, a]) (U' := []) (V := [b]) (V' := [b])
          (liftEv M xfer roots conj keep positive d hpc a b
            (liftedCupCol M xfer roots conj keep positive d hpc b a U' fl')) 1)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [b]) (U' := [b]) (V := []) (V' := [a, b]) 1
          (liftCoev M xfer roots conj keep positive d hpc a b
            (liftedCupCol M xfer roots conj keep positive d hpc a b U fl))) = 1 ∧
      @HMul.hMul (Matrix (LL k [a]) (LL k [a, b, a]) ℂ) (Matrix (LL k [a, b, a]) (LL k [a]) ℂ)
        (Matrix (LL k [a]) (LL k [a]) ℂ) _
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [b, a]) (V' := []) 1
          (liftEv M xfer roots conj keep positive d hpc a b
            (liftedCupCol M xfer roots conj keep positive d hpc b a U' fl')))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, b]) (V := [a]) (V' := [a])
          (liftCoev M xfer roots conj keep positive d hpc a b
            (liftedCupCol M xfer roots conj keep positive d hpc a b U fl)) 1) = 1 :=
  ⟨liftWord_zig M xfer roots conj keep positive d lxfer hpc R a b _ _
      (liftedCup_zig M xfer roots conj keep positive d hpc b a hU hU' hfl hfl' hzig),
    liftWord_zag M xfer roots conj keep positive d lxfer hpc R a b _ _
      (liftedCup_zag M xfer roots conj keep positive d hpc b a hU hU' hfl hfl' hzag)⟩

end WordSnakes

end SymPlGH.Paper.Section15Steps
