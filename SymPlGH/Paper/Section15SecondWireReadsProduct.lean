module

public import SymPlGH.Paper.Section15SecondWireReads

/-!
# Lemma 15.68 for `J′`: the bundled product through the reads of the lift past `V`

With `U` the identification of rule (L2) for `X ⊗ X` and `m^♮` the lift of `m`, the bundled product `m̲ = m^♮ U^*`
read through the reads `T′` of the lift carried past the leg `V` is the product `m` of the object read on two reads:
`Σ_g m̲(g; h, h') T′_{g,x} = Σ_{x₁, x₂} m(x; x₁, x₂) T′_{h,x₁} T′_{h',x₂}` (`liftReadV_product`). The passage of the
lift through `V` commutes with `m^♮` (L2) and is made letter by letter through `U`, and the place maps are compatible
with `m^♮` and `U` (`lift_placeMap`, `productLift_placeMap`).

Paper: Lemma 15.68; Lemma 15.43, (L2), (L3).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {H X L : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]

/-- **The product of two paddings `ψ₁, ψ₂ : L H → H X`**: `(ψ₁ ⊗ 1)(1 ⊗ ψ₂) : L L H → H X X`. -/
def prodPsiOf (ψ₁ ψ₂ : Matrix (H × X) (L × H) ℂ) : Matrix (H × (X × X)) ((L × L) × H) ℂ :=
  Matrix.of fun p r => ∑ h₁ : H, ψ₁ (p.1, p.2.1) (r.1.1, h₁) * ψ₂ (h₁, p.2.2) (r.1.2, r.2)

theorem psiBlk_prodPsiOf (ψ₁ ψ₂ : Matrix (H × X) (L × H) ℂ) (x x' : X) (l l' : L) :
    psiBlk (prodPsiOf ψ₁ ψ₂) (x, x') (l, l') = psiBlk ψ₁ x l * psiBlk ψ₂ x' l' := by
  ext a a'
  simp only [psiBlk, prodPsiOf, Matrix.of_apply, Matrix.mul_apply]


theorem prodPsiOf_mapX {X' : Type} [Fintype X'] [DecidableEq X'] (B₁ B₂ : Matrix X' X ℂ)
    (ψ₁ ψ₂ : Matrix (H × X) (L × H) ℂ) :
    ((1 : Matrix H H ℂ) ⊗ₖ (B₁ ⊗ₖ B₂)) * prodPsiOf ψ₁ ψ₂ =
      prodPsiOf (((1 : Matrix H H ℂ) ⊗ₖ B₁) * ψ₁) (((1 : Matrix H H ℂ) ⊗ₖ B₂) * ψ₂) := by
  refine psiBlk_ext fun ⟨x, x'⟩ ⟨l, l'⟩ => ?_
  rw [psiBlk_mapX, psiBlk_prodPsiOf, psiBlk_mapX, psiBlk_mapX, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [psiBlk_prodPsiOf, Matrix.kroneckerMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem prodPsiOf_eq_submatrix (ψ₁ ψ₂ : Matrix (H × L) (L × H) ℂ) :
    (ψ₁ ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix L L ℂ) ⊗ₖ ψ₂).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      prodPsiOf ψ₁ ψ₂ := by
  ext ⟨a, l₁, l₂⟩ ⟨⟨h, h'⟩, k⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, prodPsiOf, Matrix.of_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single l₂]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

end Blocks

section Product

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "V1" => strType q [true]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

variable {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
  {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}

/-- **`ψ′` carries the left action of `𝒩` on the lift to that on `M′`.** -/
theorem psiV_left (η : G → ℂ) :
    psiV Y W * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (adjLeft (Y := V1) (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * psiV Y W := by
  have hR := (Y.isPass [true]).2.2.1 η
  rw [psiV, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

theorem psiV_blk_left (η : G → ℂ) (x : Xo) (l : Y.Λ.L) :
    adjLeft (Y := V1) (shoreFamily M) bundleSort η * psiBlk (psiV Y W) x l =
      ∑ k, Y.Λ.bim.l η k l • psiBlk (psiV Y W) x k := by
  have h := congrArg (fun Z => psiBlk Z x l) (psiV_left (Y := Y) (W := W) η)
  simp only [psiBlk_mapL, psiBlk_kronL] at h
  exact h.symm

/-- **The product of two copies of `ψ′` reads its input on the product over `𝒩`.** -/
theorem prodPsiV_balance :
    prodPsiOf (psiV Y W) (psiV Y W) * (balanceWith bundleSort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      prodPsiOf (psiV Y W) (psiV Y W) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hB := psiV_balance (Y := Y) (W := W)
  refine psiBlk_ext fun ⟨x, x'⟩ ⟨h, h'⟩ => ?_
  rw [psiBlk_mapL, psiBlk_prodPsiOf, Fintype.sum_prod_type]
  simp only [balanceWith_bundle hM, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_smul, psiBlk_prodPsiOf]
  have hl : ∀ (g : G) (k : Y.Λ.L), ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
      (psiBlk (psiV Y W) x k * psiBlk (psiV Y W) x' k') =
      (Y.Λ.bim.r (bpt g) k h • psiBlk (psiV Y W) x k) * adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g) *
        psiBlk (psiV Y W) x' h' := by
    intro g k
    rw [Matrix.mul_assoc, psiV_blk_left, Matrix.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact Finset.sum_congr rfl fun k' _ => by rw [mul_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul] at hl ⊢
  have e2 : ∀ g : G, ∑ k : Y.Λ.L, ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
      (psiBlk (psiV Y W) x k * psiBlk (psiV Y W) x' k') =
      psiBlk (psiV Y W * (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g))) x h *
        psiBlk (psiV Y W) x' h' := by
    intro g
    simp only [hl]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    rw [show Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g) =
        (Y.Λ.bim.r (bpt g) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, psiBlk_kronR, psiBlk_mapL, Finset.sum_mul]
  have hsum : ∀ (A : G → Matrix (Y.Λ.L × Gm) (Y.Λ.L × Gm) ℂ),
      psiBlk (psiV Y W * ∑ g, A g) x h = ∑ g, psiBlk (psiV Y W * A g) x h := by
    intro A; ext a b
    simp only [psiBlk, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_apply]
  simp only [Finset.sum_smul]
  calc _ = ∑ g : G, ∑ k : Y.Λ.L, ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
        (psiBlk (psiV Y W) x k * psiBlk (psiV Y W) x' k') := by
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ∑ g : G, psiBlk (psiV Y W * (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g))) x h *
        psiBlk (psiV Y W) x' h' := Finset.sum_congr rfl fun g _ => e2 g
    _ = psiBlk (psiV Y W) x h * psiBlk (psiV Y W) x' h' := by
        rw [← Finset.sum_mul, ← hsum, ← balanceWith_bundle hM, hB]


/-- **`ψ′ ⊗ ψ′` is the passage made letter by letter, cut by the place maps**:
`(1 ⊗ (w ⊗ w)^*) (R ⊗ 1)(1 ⊗ R) = (ψ′ ⊗ 1)(1 ⊗ ψ′)`. -/
theorem prodPsiV_eq :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W ⊗ₖ placeCutV Y W)ᴴ) *
        ((Y.R [true] ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.R [true]).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      prodPsiOf (psiV Y W) (psiV Y W) := by
  rw [prodPsiOf_eq_submatrix, Matrix.conjTranspose_kronecker, prodPsiOf_mapX]
  rfl



variable {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × (Xo × Xo))
    ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {Y₂ : PlaceLift (M := M) (sort := bundleSort) (pc := pc) (Xo × Xo) cX₂}
  {W₂ : Matrix Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × (Xo × Xo)) ℂ}
  {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ} {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}

/-- **The bundled product through `ψ′`**: `ψ′ (m̲ ⊗ 1) = (1 ⊗ m) (ψ′ ⊗ 1)(1 ⊗ ψ′)`, `m̲ = m^♮ U^*`. -/
theorem psiV_liftedProduct (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U)
    (hmlR : Y.R [true] * (ml ⊗ₖ (1 : Matrix Gm Gm ℂ)) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ ml) * Y₂.R [true])
    (hwm : (placeCutV Y W)ᴴ * ml = m * (placeCutV Y₂ W₂)ᴴ)
    (hUw : U * placeCutV Y₂ W₂ = placeCutV Y W ⊗ₖ placeCutV Y W) :
    psiV Y W * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ m) * prodPsiOf (psiV Y W) (psiV Y W) := by
  have hw2 : (placeCutV Y₂ W₂)ᴴ = (placeCutV Y W ⊗ₖ placeCutV Y W)ᴴ * U := by
    rw [← hUw, Matrix.conjTranspose_mul, Matrix.mul_assoc, hU.1, Matrix.mul_one]
  have hRc := hU.2.2.2.2.1 [true]
  have hs : (ml * Uᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) = (ml ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k1 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ ml) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ m) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W ⊗ₖ placeCutV Y W)ᴴ) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ U)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul]
    rw [hwm, hw2]
  have hRc' : ∀ Z : Matrix (Y₂.Λ.L × Gm) ((Y.Λ.L × Y.Λ.L) × Gm) ℂ,
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * (Y₂.R [true] * Z) =
        (Y.R [true] ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.R [true]).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          ((U ⊗ₖ (1 : Matrix Gm Gm ℂ)) * Z) := by
    intro Z
    rw [← Matrix.mul_assoc, hRc]
    simp only [Matrix.mul_assoc]
  have step1 : psiV Y W * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ m) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W ⊗ₖ placeCutV Y W)ᴴ) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * (Y₂.R [true] * (Uᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ))))) := by
    conv_lhs => rw [psiV]
    rw [hs, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.R [true]), hmlR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1]
    simp only [Matrix.mul_assoc]
  rw [step1, hRc', ← Matrix.mul_kronecker_mul, Matrix.mul_one, hU.2.1, ← Matrix.mul_assoc _ _ (balanceWith bundleSort
    Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gm Gm ℂ)), prodPsiV_eq, prodPsiV_balance]


/-- The product of two copies of `ψ′`, the second carried past `V` on the free module, entrywise. -/
theorem prodPsiV_freeR_apply (a : Gm) (x₁ x₂ : Xo) (h h' : Y.Λ.L) (p : V1) :
    (prodPsiOf (psiV Y W) (psiV Y W) *
        freeR (F := shoreFamily M) V1 (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η))
        (a, (x₁, x₂)) ((h, h'), p) =
      ∑ k : Gm, psiV Y W (a, x₁) (h, k) * liftPastV Y W (k, x₂) (h', p) := by
  have hF : ∀ (mm : (Y.Λ.L × Y.Λ.L) × Gm),
      freeR (F := shoreFamily M) V1 (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) mm ((h, h'), p) =
        if mm.1.1 = h then freeR (F := shoreFamily M) V1 Y.Λ.bim.r (mm.1.2, mm.2) (h', p) else 0 := by
    rintro ⟨⟨l₁, l₂⟩, k₀⟩
    simp only [freeR, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [hF, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ h]
  simp only [Finset.mem_univ, ite_true, liftPastV_eq, Matrix.mul_apply, prodPsiOf, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Fintype.sum_prod_type (f := fun i : Y.Λ.L × Gm => _ * (psiV Y W _ i * _))]
  refine (Finset.sum_congr rfl fun l₂ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun k₀ _ => by ring

/-- **The bundled product through the reads of the lift past `V`** (Lemma 15.68 for `J′`):
`Σ_g m̲(g; h, h') T′_{g, x} = Σ_{x₁, x₂} m(x; x₁, x₂) T′_{h, x₁} T′_{h', x₂}`, `m̲ = m^♮ U^*`. -/
theorem liftReadV_product (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)
    (hmlR : Y.R [true] * (ml ⊗ₖ (1 : Matrix Gm Gm ℂ)) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ ml) * Y₂.R [true])
    (hwm : (placeCutV Y W)ᴴ * ml = m * (placeCutV Y₂ W₂)ᴴ)
    (hUw : U * placeCutV Y₂ W₂ = placeCutV Y W ⊗ₖ placeCutV Y W) (h h' : Y.Λ.L) (x : Xo) :
    ∑ g, (ml * Uᴴ) g (h, h') • liftReadV Y W g x =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) • (liftReadV Y W h x₁ * liftReadV Y W h' x₂) := by
  have hmat : liftPastV Y W * ((ml * Uᴴ) ⊗ₖ (1 : Matrix V1 V1 ℂ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ m) * (prodPsiOf (psiV Y W) (psiV Y W) *
        freeR (F := shoreFamily M) V1 (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η)) := by
    rw [liftPastV_eq, Matrix.mul_assoc, freeR_natural _ (liftedProduct_right hU hml), ← Matrix.mul_assoc,
      psiV_liftedProduct hU hmlR hwm hUw, Matrix.mul_assoc]
  ext c p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liftReadV, junctionBlockOf, letterVEquiv,
    Equiv.prodPUnit_symm_apply, Matrix.of_apply, Finset.mul_sum]
  have e : ∀ g₀ : G, ∑ g, (ml * Uᴴ) g (h, h') *
      liftPastV Y W ((g₀, (Equiv.prodPUnit (Fin q)).symm c), x) (g, (Equiv.prodPUnit (Fin q)).symm p) =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) * ∑ k : Gm, psiV Y W ((g₀, (c, ())), x₁) (h, k) *
        liftPastV Y W (k, x₂) (h', (p, ())) := by
    intro g₀
    have k := congrFun (congrFun hmat ((g₀, (c, ())), x)) ((h, h'), (p, ()))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at k
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k
    rw [Fintype.sum_prod_type (f := fun x₂ : Xo × Xo => m x x₂ * _)] at k
    simp only [prodPsiV_freeR_apply] at k
    rw [← k]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [Finset.sum_comm (β := ℂ)]
  refine (Finset.sum_congr rfl fun g₀ _ => e g₀).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hr := psiV_liftPastV_read hpc hW1 hW2 hW3 hlr h h' x₁ x₂ c p
  simp only [liftReadV, junctionBlockOf, letterVEquiv] at hr
  exact hr

end Product

end SymPlGH.Paper.Section15Steps
