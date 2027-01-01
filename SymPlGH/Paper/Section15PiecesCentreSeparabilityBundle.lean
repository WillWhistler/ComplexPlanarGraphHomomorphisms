module

public import SymPlGH.Paper.Section15PiecesCentreSeparabilityLift
public import SymPlGH.Paper.Section15PiecesChartReadsSwapCore
public import SymPlGH.Paper.Section15BundlesWithProductsLaws

/-!
# The bundled separability diagram is the separability diagram of the bundle (Lemma 15.63, Lemma 15.72 Step 8)

The lift `D̲` of the separability diagram `D₀` of the grade-zero algebra `𝔄` (rule (L2)) is the separability diagram
of the bundle: `D̲ = m̲ (1 ⊗ m̲ c̲)(m̲^* u̲ ⊗ 1)`, for the bundled product `m̲ = m^♮ U^*`, the passage `c̲ = R̲_{𝔄,𝔄}` of
the bundle through itself and the bundled unit `u̲` (`zeroAlgSepL_eq_sepDiagramMat`).

The two maps are compared on the padding `ψ`, which determines a map out of a lift (`cancel_psi`). On the product
of two lifts the padding is `ψ_Π = (ψ ⊗ 1)(1 ⊗ ψ)` (`padProdPsi`), and it reads its input on the product over `𝒪`,
`ψ_Π (π_= ⊗ 1) = ψ_Π`. So each piece of the diagram is carried through the padding to the piece of `D₀`:
`ψ (m̲ ⊗ 1) = (1 ⊗ m₀) ψ_Π`, `ψ_Π (c̲ ⊗ 1) = (1 ⊗ c₀) ψ_Π` (the lift of `c₀` being `U^* c̲ U`, rule (L4)),
`ψ_Π (m̲^* ⊗ 1) = (1 ⊗ m₀^*) ψ`, and `ψ_Π (u̲ ⊗ x) = (1 ⊗ (u₀ ⊗ x)) ψ` (the unit on the left); the paddings of
products of three lifts are associative (`padProdPsi_assoc`).

Paper: Lemma 15.63 (Step 3, *The centre*); Lemma 15.72 (Step 8, the calculus of the lifts); rule (L2), lifts
compose and are unique.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The padding `ψ` of a product of lifts -/

section PaddingPsi

variable {Mt L₁ L₂ L₃ X₁ X₂ X₃ Lo₁ Lo₂ Y₁ Y₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
  [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Lo₁] [DecidableEq Lo₁] [Fintype Lo₂] [DecidableEq Lo₂]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- Maps of the two lifts pass the padding `ψ_Π` of the product. -/
theorem padProdPsi_kron_one (ψ₁ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (ψ₂ : Matrix (Mt × X₂) (L₂ × Mt) ℂ)
    (A : Matrix L₁ Lo₁ ℂ) (B : Matrix L₂ Lo₂ ℂ) :
    padProdPsi ψ₁ ψ₂ * ((A ⊗ₖ B) ⊗ₖ (1 : Matrix Mt Mt ℂ)) =
      padProdPsi (ψ₁ * (A ⊗ₖ (1 : Matrix Mt Mt ℂ))) (ψ₂ * (B ⊗ₖ (1 : Matrix Mt Mt ℂ))) := by
  ext ⟨m, x₁, x₂⟩ ⟨⟨o₁, o₂⟩, m'⟩
  simp only [padProdPsi, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, y]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Maps of the two objects pass the padding `ψ_Π` of the product. -/
theorem one_kron_padProdPsi (ψ₁ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (ψ₂ : Matrix (Mt × X₂) (L₂ × Mt) ℂ)
    (f : Matrix Y₁ X₁ ℂ) (g : Matrix Y₂ X₂ ℂ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ (f ⊗ₖ g) * padProdPsi ψ₁ ψ₂ =
      padProdPsi ((1 : Matrix Mt Mt ℂ) ⊗ₖ f * ψ₁) ((1 : Matrix Mt Mt ℂ) ⊗ₖ g * ψ₂) := by
  ext ⟨m, y₁, y₂⟩ ⟨⟨l₁, l₂⟩, m'⟩
  simp only [padProdPsi, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, y]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The padding `ψ_Π` of a product of three lifts is associative.** -/
theorem padProdPsi_assoc (ψ₁ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (ψ₂ : Matrix (Mt × X₂) (L₂ × Mt) ℂ)
    (ψ₃ : Matrix (Mt × X₃) (L₃ × Mt) ℂ) :
    padProdPsi ψ₁ (padProdPsi ψ₂ ψ₃) = (padProdPsi (padProdPsi ψ₁ ψ₂) ψ₃).submatrix
      (Equiv.prodCongr (Equiv.refl Mt) (Equiv.prodAssoc X₁ X₂ X₃).symm)
      (Equiv.prodCongr (Equiv.prodAssoc L₁ L₂ L₃).symm (Equiv.refl Mt)) := by
  ext ⟨m, x₁, x₂, x₃⟩ ⟨⟨a, b, c⟩, m'⟩
  simp only [padProdPsi, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id,
    Prod.map, Equiv.prodAssoc_symm_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map with its rows relabelled, beside the identity. -/
theorem submatrix_rows_kron_one {A B C' : Type} (K : Matrix A B ℂ) (e : C' ≃ A) :
    K.submatrix e id ⊗ₖ (1 : Matrix Mt Mt ℂ) =
      (K ⊗ₖ (1 : Matrix Mt Mt ℂ)).submatrix (Equiv.prodCongr e (Equiv.refl Mt)) id := by
  ext ⟨c, m⟩ ⟨b, m'⟩
  simp

/-- The identity beside a map with its rows relabelled, applied to a matrix. -/
theorem one_kron_submatrix_mul {A B C' Z : Type} [Fintype B] (K : Matrix A B ℂ) (e : C' ≃ A)
    (W : Matrix (Mt × B) Z ℂ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ K.submatrix e id * W =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ K * W).submatrix (Equiv.prodCongr (Equiv.refl Mt) e) id := by
  ext ⟨m, c⟩ z
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]

/-- **The map `m (1 ⊗ N)(m^* ⊗ 1)` of the separability diagram, through the padding `ψ`**: if
`ψ (m̲ ⊗ 1) = (1 ⊗ m) ψ_Π`, `ψ (N̲ ⊗ 1) = (1 ⊗ N) ψ_Π` and `ψ_Π (m̲^* ⊗ 1) = (1 ⊗ m^*) ψ`, then the map of `m̲`, `N̲`
is carried to that of `m`, `N`. -/
theorem psi_sepCore (ψ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (ml Nl : Matrix L₁ (L₁ × L₁) ℂ)
    (m₀ N₀ : Matrix X₁ (X₁ × X₁) ℂ)
    (hm : ψ * (ml ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (1 : Matrix Mt Mt ℂ) ⊗ₖ m₀ * padProdPsi ψ ψ)
    (hN : ψ * (Nl ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (1 : Matrix Mt Mt ℂ) ⊗ₖ N₀ * padProdPsi ψ ψ)
    (hA : padProdPsi ψ ψ * (mlᴴ ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (1 : Matrix Mt Mt ℂ) ⊗ₖ m₀ᴴ * ψ) :
    ψ * (sepCore ml Nl ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (1 : Matrix Mt Mt ℂ) ⊗ₖ sepCore m₀ N₀ * padProdPsi ψ ψ := by
  have hψ1 : ψ * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ (1 : Matrix Mt Mt ℂ)) = ψ := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
  have h1ψ : (1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix X₁ X₁ ℂ) * ψ = ψ := by
    rw [Matrix.one_kronecker_one, Matrix.one_mul]
  -- the middle factor `1 ⊗ N̲`
  have e2 : padProdPsi ψ ψ * (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ Nl) ⊗ₖ (1 : Matrix Mt Mt ℂ)) =
      (1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ N₀) * padProdPsi ψ (padProdPsi ψ ψ) := by
    rw [padProdPsi_kron_one, hψ1, hN, one_kron_padProdPsi, h1ψ]
  -- the last factor `(m̲^* ⊗ 1)` reassociated
  have e3 : padProdPsi ψ (padProdPsi ψ ψ) *
      ((mlᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)).submatrix (Equiv.prodAssoc L₁ L₁ L₁).symm id ⊗ₖ (1 : Matrix Mt Mt ℂ)) =
      (1 : Matrix Mt Mt ℂ) ⊗ₖ (m₀ᴴ ⊗ₖ (1 : Matrix X₁ X₁ ℂ)).submatrix (Equiv.prodAssoc X₁ X₁ X₁).symm id *
        padProdPsi ψ ψ := by
    rw [padProdPsi_assoc, submatrix_rows_kron_one, Matrix.submatrix_mul_equiv, padProdPsi_kron_one, hψ1, hA,
      one_kron_submatrix_mul, one_kron_padProdPsi, h1ψ]
  unfold sepCore
  rw [kron_one_mul_split, kron_one_mul_split, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, Matrix.mul_assoc _ _
    (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ Nl) ⊗ₖ (1 : Matrix Mt Mt ℂ)), e2, Matrix.mul_assoc, Matrix.mul_assoc, e3,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← one_kron_mul_split, ← one_kron_mul_split]

end PaddingPsi

/-! ### The unit on the left, read on the padding `ψ` of the product -/

section LeftUnit

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}

/-- **A lifted vector placed on the left, read on the padding `ψ_Π`**: `ψ_Π (π_= (b 𝟙 ⊗ x) ⊗ 1) = (1 ⊗ (w ⊗ x)) ψ`
for a lifted vector `b` of `w`. -/
theorem prodPsi_leftUnit (hpc : IsPlace M sort pc) {w : Xo → ℂ} {b : Matrix Y.Λ.L G ℂ}
    (hv : IsLiftedVector Y w b) :
    prodPsi Y Y * ((balanceWith sort Y.Λ.bim.r Y.Λ.bim.l *
        insertLeftUnit (Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ insertLeftUnit (Matrix.of fun x (_ : Unit) => w x) * Y.Λ.ψ := by
  have hb := balanceWith_map_left (sort := sort) (rX := listRight (shoreFamily M) sort) (rX' := Y.Λ.bim.r)
    (lZ := adjLeft (Y := strType q [false]) (shoreFamily M) sort) (A := b) (fun η => (hv.1 η).2)
  have hQ : ∀ h₀ x h', ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
      ∑ h₁, (∑ l, Y.Λ.ψ (h₀, x) (l, h₁) * (Y.Λ.bim.r (Pi.single p.1 1) *ᵥ (b *ᵥ fun _ => 1)) l) *
        adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) h₁ h' =
      w x * legHs (shoreKindCharts M) sort pc h₀ h' := by
    intro h₀ x h'
    have k : Y.Λ.ψ * (b ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
        (Matrix.of fun (p : G × Gh) (h'' : Gh) => if p.2 = h'' then (1 : ℂ) else 0) =
        (Matrix.of fun (p : Gh × Xo) (h'' : Gh) => (if p.1 = h'' then (1 : ℂ) else 0) * w p.2) *
          legHs (shoreKindCharts M) sort pc := hv.2.2
    rw [Matrix.mul_assoc Y.Λ.ψ, hb] at k
    have k2 := congrFun (congrFun k (h₀, x)) h'
    exact ((psi_balance_rowIns_apply Y.Λ.ψ
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => Y.Λ.bim.r (Pi.single p.1 1))
      (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1)) b h₀ x h').symm.trans
      k2).trans (rowIns_mul_apply w (legHs (shoreKindCharts M) sort pc) h₀ x h')
  have hψl : ∀ p : G × G, Y.Λ.ψ * (Y.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun p => Y.Λ.ψ_left _
  have hH : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
    rw [← Y.Λ.ψ_range, lift_psi_partial hpc Y]
  exact padProdPsi_leftUnit Y.Λ.ψ w (b *ᵥ fun _ => 1)
    (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
    (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1))
    (fun p => Y.Λ.bim.r (Pi.single p.1 1))
    (fun p => Y.Λ.bim.l (Pi.single p.2 1)) (legHs (shoreKindCharts M) sort pc) hQ hψl hH

variable {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo))
    ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo) cX₂} {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ}
  {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}

/-- **The bundled product through `ψ`, on a product that reads its input over `𝒪`**: if `ψ_Π (π_= ⊗ 1) = ψ_Π`, then
`ψ (m̲ ⊗ 1) = (1 ⊗ m) ψ_Π`. -/
theorem liftedProduct_psi_of_balance (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U)
    (hml : IsLiftOf Y₂ Y m ml)
    (hB : prodPsi Y Y * (balanceWith sort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = prodPsi Y Y) :
    Y.Λ.ψ * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ m * prodPsi Y Y := by
  rw [liftedProduct_psi hU hml, Matrix.mul_assoc, hB]

/-- **The adjoint of the bundled product through the paddings**: `ψ_Π (m̲^* ⊗ 1) = (1 ⊗ m^*) ψ`. -/
theorem liftedProduct_adj_prodPsi (hpc : IsPlace M sort pc)
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml) :
    prodPsi Y Y * ((ml * Uᴴ)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ mᴴ * Y.Λ.ψ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, kron_one_mul_split, ← Matrix.mul_assoc,
    ← productLift_psi_one hU]
  exact (isLiftOf_adjoint hpc hml).2.2

/-- **A passage of the product through itself, through the padding `ψ_Π`**: if `U^* c U` lifts `c₀` and
`(U^* c U) U^* = U^* c`, then on a product that reads its input over `𝒪`, `ψ_Π (c ⊗ 1) = (1 ⊗ c₀) ψ_Π`. -/
theorem prodPsi_cross_of_lift (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U)
    (hB : prodPsi Y Y * (balanceWith sort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = prodPsi Y Y)
    {c : Matrix (Y.Λ.L × Y.Λ.L) (Y.Λ.L × Y.Λ.L) ℂ} {c₀ : Matrix (Xo × Xo) (Xo × Xo) ℂ}
    (hc : IsLiftOf Y₂ Y₂ c₀ (Uᴴ * c * U)) (he : Uᴴ * c * U * Uᴴ = Uᴴ * c) :
    prodPsi Y Y * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ c₀ * prodPsi Y Y := by
  rw [← hU.2.1] at hB
  have hψ := productLift_psi_one hU
  have e1 : U * Uᴴ * c = U * ((Uᴴ * c * U) * Uᴴ) := by rw [he, Matrix.mul_assoc]
  calc prodPsi Y Y * (c ⊗ₖ (1 : Matrix Gh Gh ℂ))
      = prodPsi Y Y * ((U * Uᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (c ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by rw [hB]
    _ = prodPsi Y Y * (U ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((Uᴴ * c * U) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
        rw [Matrix.mul_assoc, ← kron_one_mul_split, e1, kron_one_mul_split, kron_one_mul_split]
        simp only [Matrix.mul_assoc]
    _ = (1 : Matrix Gh Gh ℂ) ⊗ₖ c₀ * (prodPsi Y Y * (U ⊗ₖ (1 : Matrix Gh Gh ℂ))) * (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
        rw [← hψ, hc.2.2, hψ]
    _ = (1 : Matrix Gh Gh ℂ) ⊗ₖ c₀ * prodPsi Y Y := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← kron_one_mul_split, hB]

/-- **The lift of a separability diagram is the separability diagram of the lifts** (rule (L2), lifts compose and are
unique): for the bundled product `m̲ = m^♮ U^*`, a passage `c` of the product through itself with `U^* c U` the lift of
`c₀`, and a lifted vector `b` of `w`, on a product that reads its input over `𝒪`, the lift of
`m (1 ⊗ m c₀)(m^* w ⊗ 1)` is `m̲ (1 ⊗ m̲ c)(m̲^* b 𝟙 ⊗ 1)`. -/
theorem isLiftOf_sepDiagramMat (hpc : IsPlace M sort pc)
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)
    (hB : prodPsi Y Y * (balanceWith sort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = prodPsi Y Y)
    {c : Matrix (Y.Λ.L × Y.Λ.L) (Y.Λ.L × Y.Λ.L) ℂ} {c₀ : Matrix (Xo × Xo) (Xo × Xo) ℂ}
    (hc : IsLiftOf Y₂ Y₂ c₀ (Uᴴ * c * U)) (he : Uᴴ * c * U * Uᴴ = Uᴴ * c)
    {w : Xo → ℂ} {b : Matrix Y.Λ.L G ℂ} (hv : IsLiftedVector Y w b) {Dl : Matrix Y.Λ.L Y.Λ.L ℂ}
    (hD : IsLiftOf Y Y (sepDiagramMat m c₀ (mᴴ * Matrix.of fun x (_ : Unit) => w x)) Dl) :
    Dl = sepDiagramMat (ml * Uᴴ) c ((ml * Uᴴ)ᴴ * Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l) := by
  have hm := liftedProduct_psi_of_balance hU hml hB
  have hunit := prodPsi_leftUnit hpc hv
  rw [kron_one_mul_split, ← Matrix.mul_assoc, hB] at hunit
  have hN : Y.Λ.ψ * ((ml * Uᴴ * c) ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ (m * c₀) * prodPsi Y Y := by
    rw [kron_one_mul_split, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, prodPsi_cross_of_lift hU hB hc he,
      ← Matrix.mul_assoc, ← one_kron_mul_split]
  have hcore := psi_sepCore Y.Λ.ψ (ml * Uᴴ) (ml * Uᴴ * c) m (m * c₀) hm hN (liftedProduct_adj_prodPsi hpc hU hml)
  symm
  refine cancel_psi Y.Λ.ψ (legSize M) (shore_size_ne_zero M) (lift_ptrR_psi hpc Y) ?_
  rw [hD.2.2, sepDiagramMat_eq_sepCore, sepDiagramMat_eq_sepCore, kron_one_mul_split, ← Matrix.mul_assoc]
  erw [hcore]
  rw [Matrix.mul_assoc]
  erw [hunit]
  rw [← Matrix.mul_assoc, ← one_kron_mul_split]

end LeftUnit

/-! ### The bundle of `𝔄` -/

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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

include lxfer in
/-- **The bundled separability diagram is the separability diagram of the bundle** (Lemma 15.63, Lemma 15.72 Step 8;
rule (L2)): the lift `D̲` of the separability diagram `D₀` of `𝔄` is `m̲ (1 ⊗ m̲ c̲)(m̲^* u̲ ⊗ 1)`, for the bundled
product `m̲`, the passage `c̲ = R̲_{𝔄,𝔄}` of the bundle through itself and the bundled unit `u̲`. -/
theorem zeroAlgSepL_eq_sepDiagramMat (h : ZeroAlgSepRealisable M xfer roots conj keep positive d hpc) :
    zeroAlgSepL M xfer roots conj keep positive d hpc h =
      sepDiagramMat (zeroAlgCode M xfer roots conj keep positive d hpc).m
        (bundleCross M xfer roots conj keep positive d (BA) (BA))
        ((zeroAlgCode M xfer roots conj keep positive d hpc).mᴴ * (zeroAlgCode M xfer roots conj keep positive d hpc).η) := by
  have hU := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have hfl := zeroAlgFl_spec M xfer roots conj keep positive d hpc
  have hv := liftedVector_of_lift hfl (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hw : (Matrix.of fun x (_ : Unit) =>
      (zeroAlgUnit M xfer roots conj keep positive d hpc *ᵥ
        ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)) x) =
      zeroAlgUnit M xfer roots conj keep positive d hpc := by
    ext x ⟨⟩
    have : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
    simp only [unitBundle, unitRange, conjTranspose_one, Matrix.one_mulVec, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    exact Fintype.sum_unique (ι := stringWire d []) fun i => _
  have hD := zeroAlgSepL_spec M xfer roots conj keep positive d hpc h
  rw [zeroAlgSepD₀_eq_sepDiagramMat, ← hw] at hD
  obtain ⟨hc, he⟩ := chart_swap_lift M xfer roots conj keep positive d lxfer hpc (BA) (BA) hU hU
  exact isLiftOf_sepDiagramMat hpc hU (zeroAlgMl_spec M xfer roots conj keep positive d hpc)
    (prodPsi_balance hpc (BA).base) hc he hv hD

end SymPlGH.Paper.Section15Steps
