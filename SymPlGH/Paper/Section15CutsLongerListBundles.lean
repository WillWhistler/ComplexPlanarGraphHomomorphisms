module

public import SymPlGH.Paper.Section15CutsLongerListWhole
public import SymPlGH.Paper.Section15StepsBundlesProductNatural
public import SymPlGH.Paper.Section15StepsBundlesUnitObject

/-!
# Lemma 15.72(iii): the unit and product laws of the passage through a whole list of bundles

For bundles `Z̲` (passing) and `B̲` (a whole list, with the bundled product `m̲ = m^♮ U^*` of a map `m` of `𝔉₀` from
`B ⊗ B` to `B`, and the bundled unit `e = f̲ u̲`), the passage `β = R̲_{Z,B} : Z̲ ⊗ B̲ → B̲ ⊗ Z̲` of Lemma 15.57 satisfies
the product law `β (1 ⊗ m̲) = (m̲ ⊗ 1)(1 ⊗ β)(β ⊗ 1)` (from (15.abstractpass) for `m̲`, Lemma 15.58, and
`R̲_{Z,B} = R̲_{B,Z}^*`) and the unit law `β (1 ⊗ |e⟩) = |e⟩ ⊗ 1` (Lemma 15.58, the unit passes every bundle). So for
every central `z` of the whole list the two actions of `z` agree on `Z̲ ⊗ B̲` exactly when `β (1 ⊗ |z⟩) = |z⟩ ⊗ 1`.

* `mul_submatrix_reassoc`, `successivePass_conjTranspose`: the associators;
* `Corner.bundleCross_eq_conjTranspose`: `R̲_{Z,B} = R̲_{B,Z}^*`;
* `Corner.bundle_product_law`: **the product law**;
* `Corner.bundle_unit_law`: **the unit law**;
* `Corner.bundle_agree_iff_insert`: **the two actions of a central `z` agree exactly when `β` carries `z` across**.

Paper: Lemmas 15.57, 15.58; Lemma 15.67 (the lift `X^♮_c ⊗ ℛ`); Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Moving two reindexings across a product of three matrices. -/
theorem mul_submatrix_reassoc {I J J' K K' L : Type} [Fintype J] [Fintype J'] [Fintype K] [Fintype K']
    (X : Matrix I J ℂ) (A : Matrix J' K ℂ) (C : Matrix K' L ℂ) (e : J ≃ J') (f : K ≃ K') :
    X * (A.submatrix e id * C.submatrix f id) = X.submatrix id e.symm * A.submatrix id f.symm * C := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv f _ _ (fun k => ?_)
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  simp [mul_assoc]

/-- The adjoint of two passages one after the other is the two adjoints one after the other. -/
theorem successivePass_conjTranspose {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) :
    (successivePass cX cY)ᴴ =
      ((1 : Matrix X X ℂ) ⊗ₖ cYᴴ).submatrix (Equiv.prodAssoc X Y Z) id *
        (cXᴴ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X Z Y).symm (Equiv.prodAssoc Z X Y).symm := by
  rw [successivePass, conjTranspose_mul, conjTranspose_submatrix, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (Bz B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- A passage carrying `e ⊗ y` to `y ⊗ e` for every `y` carries `|e⟩ ⊗ 1` to `1 ⊗ |e⟩`. -/
theorem mul_insL_of_passes {Z B : Type} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
    (R : Matrix (Z × B) (B × Z) ℂ) (e : B → ℂ)
    (h : ∀ y : Z → ℂ, R *ᵥ (fun q => e q.1 * y q.2) = fun q => y q.1 * e q.2) :
    R * insL (V := Z) e = insR (V := Z) e := by
  ext ⟨z, b⟩ x
  have k := congrFun (h (Pi.single x 1)) (z, b)
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero] at k
  simp only [insL, insR, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero]
  simpa [eq_comm, Fintype.sum_prod_type] using k

namespace Corner

/-- **`R̲_{Z,B} = R̲_{B,Z}^*`** (Lemma 15.57): the passage is unitary with inverse the reverse passage. -/
theorem bundleCross_eq_conjTranspose (lxfer : LocalToFine D period M.X hl hr) :
    bundleCross M xfer roots conj keep positive d Bz B = (bundleCross M xfer roots conj keep positive d B Bz)ᴴ := by
  have hinv := bundleCross_inverse M xfer roots conj keep positive d B Bz lxfer
  have hu := bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer
  calc bundleCross M xfer roots conj keep positive d Bz B
      = bundleCross M xfer roots conj keep positive d Bz B *
          (bundleCross M xfer roots conj keep positive d B Bz * (bundleCross M xfer roots conj keep positive d B Bz)ᴴ) := by
        rw [hu.2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- **The product law of the passage through a whole list of bundles** (Lemmas 15.57, 15.58): for the
bundled product `m̲ = m^♮ U^*` of a map `m` of `𝔉₀` from `B ⊗ B` to `B`, the passage `β = R̲_{Z,B}` satisfies
`β (1 ⊗ m̲) = (m̲ ⊗ 1)(1 ⊗ β)(β ⊗ 1)`, on all of `Z̲ ⊗ B̲ ⊗ B̲`. -/
theorem bundle_product_law (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {f : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hf : F0Map (B.juxt B).X B.X f) (fl : Matrix B.L (B.juxt B).L ℂ)
    (hfl : IsLiftOf (B.juxt B).base B.base f fl) :
    bundleCross M xfer roots conj keep positive d Bz B * ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ (fl * Uᴴ)) =
      ((fl * Uᴴ) ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)).submatrix id (Equiv.prodAssoc B.L B.L Bz.L).symm *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d Bz B).submatrix id
          (Equiv.prodAssoc B.L Bz.L B.L) *
        (bundleCross M xfer roots conj keep positive d Bz B ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix id
          (Equiv.prodAssoc Bz.L B.L B.L).symm := by
  have hu := bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer
  have key := productMap_pass_inv hU.1 (bundleCross_juxt M xfer roots conj keep positive d B B Bz lxfer hU)
    (bundleCross_unitary M xfer roots conj keep positive d (B.juxt B) Bz lxfer).2
    (successivePass_adj_mul hu.1 hu.1) (successivePass_mul_adj hu.2 hu.2)
    (bundleCross M xfer roots conj keep positive d B Bz) hu.1 fl
    (bundleCross_natural_juxt M xfer roots conj keep positive d B B B Bz lxfer hf fl hfl)
  rw [bundleCross_eq_conjTranspose M xfer roots conj keep positive d Bz B lxfer, ← key,
    successivePass_conjTranspose]
  set R := bundleCross M xfer roots conj keep positive d B Bz with hRdef
  have h := mul_submatrix_reassoc ((fl * Uᴴ) ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) ((1 : Matrix B.L B.L ℂ) ⊗ₖ Rᴴ)
    ((Rᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix id (Equiv.prodAssoc Bz.L B.L B.L).symm)
    (Equiv.prodAssoc B.L B.L Bz.L) (Equiv.prodAssoc B.L Bz.L B.L).symm
  simp only [Equiv.symm_symm, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] at h
  exact h

/-- **The unit law of the passage through a bundle** (Lemma 15.58, the unit passes every bundle): for the
bundled unit `e = f̲ u̲ 𝟙` of `B`, `β (1 ⊗ |e⟩) = |e⟩ ⊗ 1`, `β = R̲_{Z,B}`. -/
theorem bundle_unit_law (lxfer : LocalToFine D period M.X hl hr)
    {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X f)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl) :
    bundleCross M xfer roots conj keep positive d Bz B *
        insR (V := Bz.L) ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) =
      insL (V := Bz.L) ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) := by
  have hR := mul_insL_of_passes (bundleCross M xfer roots conj keep positive d B Bz) _
    (bundleUnit_passes M xfer roots conj keep positive d hpc lxfer B Bz hf fl hfl).2.2
  rw [bundleCross_eq_conjTranspose M xfer roots conj keep positive d Bz B lxfer, ← hR, ← Matrix.mul_assoc,
    (bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer).1, Matrix.one_mul]

/-- **The two actions of a central element of a whole list of bundles agree exactly when the passage carries it
across** (Lemma 15.72(iii)): for the whole list `B` with its bundled product `m̲ = m^♮ U^*` and unit `e`,
and an element `z` with `L_z = R_z` (central), `L_z e = z = R_z e`, the two actions of `z` agree on `Z̲ ⊗ B̲`,
`(L_z ⊗ 1) β = β (1 ⊗ R_z)`, exactly when `β (1 ⊗ |z⟩) = |z⟩ ⊗ 1`. No decomposition of `z` enters. -/
theorem bundle_agree_iff_insert (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {f : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hf : F0Map (B.juxt B).X B.X f) (fl : Matrix B.L (B.juxt B).L ℂ)
    (hfl : IsLiftOf (B.juxt B).base B.base f fl)
    {f₀ : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf₀ : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X f₀)
    (fl₀ : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl₀ : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f₀ fl₀)
    (z : B.L → ℂ) (Lz Rz : Matrix B.L B.L ℂ) (hRz : (fl * Uᴴ) * insR (V := B.L) z = Rz) (hcent : Lz = Rz)
    (hRe : Rz *ᵥ ((fl₀ * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) = z)
    (hLe : Lz *ᵥ ((fl₀ * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) = z) :
    (Lz ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) * bundleCross M xfer roots conj keep positive d Bz B =
        bundleCross M xfer roots conj keep positive d Bz B * ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ Rz) ↔
      bundleCross M xfer roots conj keep positive d Bz B * insR (V := Bz.L) z = insL (V := Bz.L) z := by
  have h := agree_iff_insert_core (bundleCross M xfer roots conj keep positive d Bz B) (fl * Uᴴ)
    ((fl₀ * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) z Lz Rz 1 hRz hcent hRe hLe
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul])
    (by rw [Matrix.one_mul]; exact bundle_unit_law M xfer roots conj keep positive d Bz B lxfer hf₀ fl₀ hfl₀)
    (bundle_product_law M xfer roots conj keep positive d Bz B lxfer hU hf fl hfl) (Matrix.one_mul _)
    (by rw [Matrix.one_mul, Matrix.mul_one])
  rw [h, Matrix.one_mul]

end Corner

end SymPlGH.Paper.Section15Steps
