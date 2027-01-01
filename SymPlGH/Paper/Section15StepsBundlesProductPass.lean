module

public import SymPlGH.Paper.Section15StepsBundlesProductObject
public import SymPlGH.Paper.Section15StepsBundlesProductPassages
public import SymPlGH.Paper.Section15StepsBundlesPairFirstPass
public import SymPlGH.Paper.Section15StepsLiftsRuleProduct
public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsBundlesPairYB

/-!
# Section 15.11, Lemma 15.58: the bundle of `X ⊗ Y` passes a string of legs letter by letter

Let `U : (X ⊗ Y)^♮ → X^♮ ⊗ Y^♮` identify the lift of a juxtaposition at the place of `𝒪` with the product of the lifts
over `𝒪` (rule (L2), Lemma 15.43). Read on the free modules, the passages of the three bundles through a string `T` of
legs are the corners `p_D = (u^* ⊗ 1) R_{D,T} (1 ⊗ u)` at the unit `u : T → 𝒪 ⊗ T`, and

  `(1_T ⊗ U) R̲_{X⊗Y,T} = (R̲_{X,T} ⊗ 1_Y)(1_X ⊗ R̲_{Y,T}) (U ⊗ 1_T)`.

The proof passes through exactly one balance, that of `X^♮` with `𝒪 ⊗ T`: the map `(1_X ⊗ R_{Y,T})(U ⊗ u)` lies in its
range, since `R_{Y,T}` carries the left action of `𝒪` on `Y^♮` to that on `𝒪 ⊗ T` and `U` lies in the range of the
balance `X^♮ ⊗_𝒪 Y^♮`; on that range `(u^* ⊗ 1) R_{X,T} = p_X (1 ⊗ u^*)`.

* `successivePass_eq_assoc`, `kron_assoc_sub_symm`, `kron_unit_adj_assoc`, `kron_adj_one_mul_pass`: the algebra of the
  reassociations;
* `corner_successivePass`: the computation above for abstract passages;
* `bundlePass_corner`: the passage of a bundle is the corner of the passage of the lift at the unit;
* `balance_pass_left`: the balance of the first factor with `𝒪 ⊗ T` carried through the passage of the second;
* `bundlePass_product`: **the passage of a product of lifts through a string**, from any identification `U` of rule (L2);
* `bundlePassB_juxt`: **the same for the bundle of `X ⊗ Y`** (`BundleData.juxt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {X Y Z A T W X' A' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype X'] [DecidableEq X'] [Fintype A'] [DecidableEq A'] [Fintype Y'] [DecidableEq Y']

/-- The successive passage with the reassociations of rule (L2). -/
theorem successivePass_eq_assoc (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) :
    successivePass cX cY =
      (cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm id *
        ((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix (Equiv.prodAssoc X Z Y) (Equiv.prodAssoc X Y Z) := by
  have e1 : (cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm (Equiv.prodAssoc X Z Y).symm =
      ((cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm id).submatrix id
        (Equiv.prodAssoc X Z Y).symm := rfl
  have e2 : ((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix id (Equiv.prodAssoc X Y Z) =
      (((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix (Equiv.prodAssoc X Z Y) (Equiv.prodAssoc X Y Z)).submatrix
        (Equiv.prodAssoc X Z Y).symm id := by
    rw [Matrix.submatrix_submatrix]
    ext i j
    simp
  unfold successivePass
  rw [e1, e2, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc X Z Y).symm.bijective, Matrix.submatrix_id_id]

theorem kron_assoc_sub_symm (Mx : Matrix X X' ℂ) (Na : Matrix A A' ℂ) (Oy : Matrix Y Y' ℂ) :
    (Mx ⊗ₖ Na) ⊗ₖ Oy = (Mx ⊗ₖ (Na ⊗ₖ Oy)).submatrix (Equiv.prodAssoc X A Y) (Equiv.prodAssoc X' A' Y') := by
  rw [← kron_assoc_sub, Matrix.submatrix_submatrix]
  ext i j
  simp

/-- The adjoint of the unit beside two wires, reassociated. -/
theorem kron_unit_adj_assoc (u : Matrix A T ℂ) :
    (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ =
      ((u ⊗ₖ (1 : Matrix X X ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm
        (Equiv.prodAssoc A X Y).symm := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, kron_assoc_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, Matrix.one_kronecker_one]

/-- Products of reassociated factors beside a third wire. -/
theorem assoc_kron_mul {P Q R S V V' : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype R]
    [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (Mm : Matrix (P × Q) (R × S) ℂ) (Nm : Matrix (R × S) (V × V') ℂ) :
    (Mm ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc P Q Y).symm (Equiv.prodAssoc R S Y).symm *
        (Nm ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc R S Y).symm (Equiv.prodAssoc V V' Y).symm =
      ((Mm * Nm) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc P Q Y).symm (Equiv.prodAssoc V V' Y).symm := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The adjoint unit on the middle wire, the passage of the second wire and the unit on the last wire make the corner
of the passage of the second wire. -/
theorem kron_adj_one_mul_pass (u : Matrix A T ℂ) (RY : Matrix (A × Y) (Y × A) ℂ) :
    (((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X T Y).symm
        (Equiv.prodAssoc X A Y).symm *
      ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Y A) *
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ u) =
    ((1 : Matrix X X ℂ) ⊗ₖ ((u ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * RY * ((1 : Matrix Y Y ℂ) ⊗ₖ u))).submatrix id
      (Equiv.prodAssoc X Y T) := by
  have h1 : (((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X T Y).symm
      (Equiv.prodAssoc X A Y).symm = (1 : Matrix X X ℂ) ⊗ₖ (u ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, kron_assoc_sub, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have h2 : (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ u =
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ u)).submatrix (Equiv.prodAssoc X Y A)
        (Equiv.prodAssoc X Y T) := by
    rw [← Matrix.one_kronecker_one, kron_assoc_sub_symm]
  rw [h1, h2, mul_submatrix_id_right, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- **The passage of a product, read at the unit, from one intermediate balance.** Let `R_X`, `R_Y` be passages of two
wires through `A`, `u : T → A`, `B_X` a self-adjoint projection fixed by `R_X` on the source with
`(B_X (1 ⊗ u))(B_X (1 ⊗ u))^* = B_X`, carried through `R_Y` to `E ⊗ 1` for a projection `E` with `E U = U`. Then the
corners `p = (u^* ⊗ 1) R (1 ⊗ u)` satisfy `(u^* ⊗ 1)(R_X ⊗ 1)(1 ⊗ R_Y)(U ⊗ 1)(1 ⊗ u) = (p_X ⊗ 1)(1 ⊗ p_Y)(U ⊗ 1)`. -/
theorem corner_successivePass (RX : Matrix (A × X) (X × A) ℂ) (RY : Matrix (A × Y) (Y × A) ℂ) (u : Matrix A T ℂ)
    (BX : Matrix (X × A) (X × A) ℂ) (E : Matrix (X × Y) (X × Y) ℂ) (U : Matrix (X × Y) W ℂ)
    (hBX : RX * BX = RX) (hBh : BXᴴ = BX)
    (hfree : (BX * ((1 : Matrix X X ℂ) ⊗ₖ u)) * (BX * ((1 : Matrix X X ℂ) ⊗ₖ u))ᴴ = BX)
    (hA : (BX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X A Y).symm (Equiv.prodAssoc X A Y).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Y A) =
      ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Y A) * (E ⊗ₖ (1 : Matrix A A ℂ)))
    (hEU : E * U = U) :
    (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ * successivePass RX RY * (U ⊗ₖ (1 : Matrix A A ℂ)) *
        ((1 : Matrix W W ℂ) ⊗ₖ u) =
      successivePass ((u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * RX * ((1 : Matrix X X ℂ) ⊗ₖ u))
          ((u ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * RY * ((1 : Matrix Y Y ℂ) ⊗ₖ u)) *
        (U ⊗ₖ (1 : Matrix T T ℂ)) := by
  set S1 := (RX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc A X Y).symm (Equiv.prodAssoc X A Y).symm with hS1
  set S2 := ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Y A) with hS2
  set Bf := (BX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X A Y).symm (Equiv.prodAssoc X A Y).symm with hBf
  set pX := (u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * RX * ((1 : Matrix X X ℂ) ⊗ₖ u) with hpX
  set pY := (u ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * RY * ((1 : Matrix Y Y ℂ) ⊗ₖ u) with hpY
  set Ut := U ⊗ₖ (1 : Matrix T T ℂ) with hUt
  set ux := (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ u with hux
  have k1 : (U ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ u) = ux * Ut := by
    rw [hux, hUt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have k2 : S2 * (E ⊗ₖ (1 : Matrix A A ℂ)) * ux * Ut = S2 * ux * Ut := by
    have e : (E ⊗ₖ (1 : Matrix A A ℂ)) * (ux * Ut) = ux * Ut := by
      rw [hux, hUt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp [hEU]
    simp only [Matrix.mul_assoc]
    rw [e]
  have k3 : S1 * Bf = S1 := by
    rw [hS1, hBf, assoc_kron_mul, hBX]
  have k4 : (u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * RX * BX = pX * ((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ * BX := by
    calc (u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * RX * BX
        = (u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * RX * ((BX * ((1 : Matrix X X ℂ) ⊗ₖ u)) *
            (BX * ((1 : Matrix X X ℂ) ⊗ₖ u))ᴴ) := by rw [hfree]
      _ = (u ⊗ₖ (1 : Matrix X X ℂ))ᴴ * (RX * BX) * ((1 : Matrix X X ℂ) ⊗ₖ u) *
            (((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ * BXᴴ) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBX, hBh, hpX]; simp only [Matrix.mul_assoc]
  have hu5 := kron_unit_adj_assoc (X := X) (Y := Y) u
  have hS := successivePass_eq_assoc pX pY
  -- the chain
  calc (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ * successivePass RX RY * (U ⊗ₖ (1 : Matrix A A ℂ)) *
        ((1 : Matrix W W ℂ) ⊗ₖ u)
      = (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ * S1 * (S2 * ux * Ut) := by
        rw [Matrix.mul_assoc _ (U ⊗ₖ _), k1]; unfold successivePass; simp only [Matrix.mul_assoc]; rfl
    _ = (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ * (S1 * Bf) * (S2 * ux * Ut) := by rw [k3]
    _ = (u ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ))ᴴ * S1 * Bf * (S2 * ux * Ut) := by simp only [Matrix.mul_assoc]
    _ = ((pX * ((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ * BX) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm
          (Equiv.prodAssoc X A Y).symm * (S2 * ux * Ut) := by
        rw [hu5, hS1, hBf, assoc_kron_mul, assoc_kron_mul, k4]
    _ = (pX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm (Equiv.prodAssoc X T Y).symm *
          ((((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X T Y).symm
            (Equiv.prodAssoc X A Y).symm * (Bf * S2 * ux * Ut)) := by
        rw [hBf]
        simp only [← Matrix.mul_assoc]
        rw [assoc_kron_mul, assoc_kron_mul]
    _ = (pX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm (Equiv.prodAssoc X T Y).symm *
          ((((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X T Y).symm
            (Equiv.prodAssoc X A Y).symm * S2 * ux * Ut) := by
        rw [hA, k2]; simp only [Matrix.mul_assoc]
    _ = _ := by
        have k6 : (((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X T Y).symm
            (Equiv.prodAssoc X A Y).symm * S2 * ux =
            ((1 : Matrix X X ℂ) ⊗ₖ pY).submatrix id (Equiv.prodAssoc X Y T) := kron_adj_one_mul_pass u RY
        have k7 := congrArg (fun Zm => (pX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm
          (Equiv.prodAssoc X T Y).symm * Zm * Ut) k6
        simp only [Matrix.mul_assoc] at k7 ⊢
        rw [k7]
        unfold successivePass
        simp only [Matrix.mul_assoc]

end Algebra

section Shores

open SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **The passage of a bundle is the corner of the passage of the lift at the unit**:
`R̲_{X,T} = (u^* ⊗ 1) R_{X,T} (1 ⊗ u)`, `u : T → 𝒪 ⊗ T` the unit of `𝒪` beside the string. -/
theorem bundlePass_corner (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T : List Bool) :
    bundlePass Y T = (unitIns (F := shoreFamily M) bundleSort (strType q T) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))ᴴ *
      Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q T)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  unfold bundlePass
  rw [freeL_eq_freeLA hM, freeR_eq_freeRA hM]
  exact free_corner bundleSort ((shoreKindCharts M).strCarrier T) Y.Λ.bim.isRightActionOf (Y.R T)
    (Y.isPass T).1 (Y.isPass T).2.1

/-- A submatrix of a sum is the sum of the submatrices. -/
theorem submatrix_sum_terms {ι I J I' J' : Type} [Fintype ι] (Z : ι → Matrix I J ℂ) (f : I' → I) (g : J' → J) :
    (∑ i, Z i).submatrix f g = ∑ i, (Z i).submatrix f g := by
  ext a b
  simp [Matrix.sum_apply]

/-- One term of the balance carried through a passage that carries the left actions. -/
theorem kron_term_pass {X Yl Aw : Type} [Fintype X] [DecidableEq X] [Fintype Yl] [DecidableEq Yl] [Fintype Aw]
    [DecidableEq Aw] (rx : Matrix X X ℂ) (aw : Matrix Aw Aw ℂ) (ly : Matrix Yl Yl ℂ) (RY : Matrix (Aw × Yl) (Yl × Aw) ℂ)
    (h : RY * (ly ⊗ₖ (1 : Matrix Aw Aw ℂ)) = (aw ⊗ₖ (1 : Matrix Yl Yl ℂ)) * RY) :
    ((rx ⊗ₖ aw) ⊗ₖ (1 : Matrix Yl Yl ℂ)).submatrix (Equiv.prodAssoc X Aw Yl).symm (Equiv.prodAssoc X Aw Yl).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Yl Aw) =
      ((1 : Matrix X X ℂ) ⊗ₖ RY).submatrix id (Equiv.prodAssoc X Yl Aw) *
        ((rx ⊗ₖ ly) ⊗ₖ (1 : Matrix Aw Aw ℂ)) := by
  rw [kron_assoc_sub, mul_submatrix_id_right, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← h,
    kron_assoc_sub_symm, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The balance of a right module with `𝒪 ⊗ T`, carried through the passage of a lift**: the passage of the lift `Y`
carries its left action to that on `𝒪 ⊗ T`, so the balance `r_X ⊗ adjLeft` beside it becomes the balance `r_X ⊗ l_Y`. -/
theorem balance_pass_left {X : Type} [Fintype X] [DecidableEq X] (rX : (G → ℂ) → Matrix X X ℂ)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T : List Bool) :
    (balanceWith bundleSort rX (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) ⊗ₖ
          (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix (Equiv.prodAssoc X (G × strType q T) Y.Λ.L).symm
          (Equiv.prodAssoc X (G × strType q T) Y.Λ.L).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ Y.R T).submatrix id (Equiv.prodAssoc X Y.Λ.L (G × strType q T)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Y.R T).submatrix id (Equiv.prodAssoc X Y.Λ.L (G × strType q T)) *
        (balanceWith bundleSort rX Y.Λ.bim.l ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  unfold balanceWith
  rw [← sum_kron_const, ← sum_kron_const, submatrix_sum_terms, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : ∀ {I J I' J' : Type} (c : ℂ) (Z : Matrix I J ℂ) (f : I' → I) (g : J' → J),
      (c • Z).submatrix f g = c • Z.submatrix f g := fun _ _ _ _ => rfl
  rw [Matrix.smul_kronecker, Matrix.smul_kronecker, hs, Matrix.smul_mul, Matrix.mul_smul,
    kron_term_pass _ _ _ (Y.R T) ((Y.isPass T).2.2.1 _)]

variable {Xo' Xo'' : Type} [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo''] [DecidableEq Xo'']
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **The passage of a product of lifts through a string of legs, on the bundles** (Lemma 15.58): for an identification
`U : Y''^♮ → Y^♮ ⊗_𝒪 Y'^♮` of rule (L2), `(1_T ⊗ U) R̲_{Y'',T} = (R̲_{Y,T} ⊗ 1)(1 ⊗ R̲_{Y',T})(U ⊗ 1_T)`. -/
theorem bundlePass_product (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX')
    (Y'' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo'' cX'') {j : Matrix (Xo × Xo') Xo'' ℂ}
    {U : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ} (hU : IsProductLift Y Y' Y'' j U) (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ U) * bundlePass Y'' T =
      successivePass (bundlePass Y T) (bundlePass Y' T) * (U ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
  set u := unitIns (F := shoreFamily M) bundleSort (strType q T) with hu
  set BX := balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) with hBXd
  have hBh : BXᴴ = BX := by
    rw [hBXd, ← (Y.isPass T).1, conjTranspose_mul, conjTranspose_conjTranspose]
  have hfree : (BX * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ u)) * (BX * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ u))ᴴ = BX :=
    freeRA_range bundleSort (strType q T) Y.Λ.bim.isRightActionOf hBh
  have hEU : balanceWith bundleSort Y.Λ.bim.r Y'.Λ.bim.l * U = U := by
    rw [← hU.2.1, Matrix.mul_assoc, hU.1, Matrix.mul_one]
  have hR := hU.2.2.2.2.1 T
  rw [← successivePass_eq_assoc] at hR
  have k0 : ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ U) * (u ⊗ₖ (1 : Matrix Y''.Λ.L Y''.Λ.L ℂ))ᴴ =
      (u ⊗ₖ (1 : Matrix (Y.Λ.L × Y'.Λ.L) (Y.Λ.L × Y'.Λ.L) ℂ))ᴴ * ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ U) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp
  rw [bundlePass_corner Y'' T, bundlePass_corner Y T, bundlePass_corner Y' T, ← hu]
  calc ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ U) *
        ((u ⊗ₖ (1 : Matrix Y''.Λ.L Y''.Λ.L ℂ))ᴴ * Y''.R T * ((1 : Matrix Y''.Λ.L Y''.Λ.L ℂ) ⊗ₖ u))
      = (u ⊗ₖ (1 : Matrix (Y.Λ.L × Y'.Λ.L) (Y.Λ.L × Y'.Λ.L) ℂ))ᴴ *
          (((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ U) * Y''.R T) * ((1 : Matrix Y''.Λ.L Y''.Λ.L ℂ) ⊗ₖ u) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k0]; simp only [Matrix.mul_assoc]
    _ = (u ⊗ₖ (1 : Matrix (Y.Λ.L × Y'.Λ.L) (Y.Λ.L × Y'.Λ.L) ℂ))ᴴ * successivePass (Y.R T) (Y'.R T) *
          (U ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ)) * ((1 : Matrix Y''.Λ.L Y''.Λ.L ℂ) ⊗ₖ u) := by
        rw [hR]; simp only [Matrix.mul_assoc]
    _ = _ := corner_successivePass (Y.R T) (Y'.R T) u BX _ U (liftR_mul_balance Y T) hBh hfree
          (balance_pass_left Y.Λ.bim.r Y' T) hEU

end Shores

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The identification of the bundle of `X ⊗ Y` with `X^♮ ⊗_𝒪 Y^♮`** (rule (L2), Lemma 15.43, at the place of
`𝒪`): an isometry onto the balance, carrying the two actions, the passages through every string of legs and the
paddings. -/
theorem BundleData.juxt_productLift :
    ∃ U : Matrix (B.L × B'.L) (B.juxt B').L ℂ, IsProductLift B.base B'.base (B.juxt B').base
      (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U :=
  rule_L2_product_shore hpc B.base B'.base (B.juxt B').base _ (B.juxt_isJuxt B')

/-- **Lemma 15.58, the bundle of `X ⊗ Y` passes a string of legs letter by letter**:
`(1_T ⊗ U) R̲_{X⊗Y,T} = (R̲_{X,T} ⊗ 1_Y)(1_X ⊗ R̲_{Y,T})(U ⊗ 1_T)` for the identification `U` of rule (L2). -/
theorem bundlePassB_juxt {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    (T : List Bool) :
    ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ U) * bundlePassB M xfer roots conj keep positive d (B.juxt B') T =
      successivePass (bundlePassB M xfer roots conj keep positive d B T)
          (bundlePassB M xfer roots conj keep positive d B' T) *
        (U ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) :=
  bundlePass_product B.base B'.base (B.juxt B').base hU T

end Bundles

end SymPlGH.Paper.Section15Steps
