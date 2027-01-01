module

public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15PiecesPrintedFamily

/-!
# A bundle object as a carrier of the joint family, and an operator carried past it

For bundles `W j` with products and any bundle `B` (no product of its own, for instance the grade-zero algebra
`𝔄̲`, which is not commutative), the coarse label wires pass `B̲` by `τ` and the bundles `W j` pass it by
`R̲_{W j, B}` (Lemmas 15.57, 15.58): `B̲` is a carrier of the joint family (Lemma 15.67). The passage laws need a
product on the passing bundle `W j` only.

* `bundleObjectCarrier`: **the bundle `B̲` as a carrier of the joint family**;
* `bundleObjectPass R B`: the passage of `𝒩` through `B̲`;
* `bundleObjectPass_unitary`: that passage is unitary;
* `afterBundle_one`, `afterBundle_mul`, `afterBundle_conjTranspose`: carrying past `B̲` is a unital
  `*`-homomorphism;
* `afterBundle R B X`: **an operator on `𝒩 ⊗ T` placed after `B̲`**, carried past `B̲` by the passage of `𝒩`,
  `(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)` on `(𝒩 ⊗ B̲) ⊗ T`.

Paper: Lemmas 15.57, 15.58, 15.67; Lemma 13.19; Lemma 15.72.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **A bundle object as a carrier of the joint family** (Lemmas 15.57, 15.58, 15.67): for bundles `W j` with
products and any bundle `B`, the coarse label wires pass `B̲` by `τ` and the bundles `W j` by `R̲_{W j, B}`. -/
abbrev bundleObjectCarrier (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : (jointFamily lxfer W).Carrier B.L :=
  bundleJointCarrier lxfer W B

variable {lxfer : LocalToFine D period M.X hl hr} {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc}
  {Cs : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The passage of `𝒩` through a bundle object `B̲`** (Lemma 13.19): the passage of the regular frame of the joint
family through the carrier `B̲`. -/
abbrev bundleObjectPass (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : Matrix (B.L × Fin k) (Fin k × B.L) ℂ :=
  R.carrierPass (bundleObjectCarrier lxfer W B)

/-- **An operator on `𝒩 ⊗ T` placed after a bundle object `B̲`**: carried past `B̲` by the passage `c` of `𝒩`
through `B̲`, `(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)` on `(𝒩 ⊗ B̲) ⊗ T`. -/
def afterBundle (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {T : Type} [Fintype T] [DecidableEq T]
    (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    Matrix ((Fin k × B.L) × T) ((Fin k × B.L) × T) ℂ :=
  ((bundleObjectPass R B)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
    ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (bundleObjectPass R B ⊗ₖ (1 : Matrix T T ℂ))

/-- **The passage of `𝒩` through a bundle object is unitary** (Lemma 13.19). -/
theorem bundleObjectPass_unitary (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    (bundleObjectPass R B)ᴴ * bundleObjectPass R B = 1 ∧ bundleObjectPass R B * (bundleObjectPass R B)ᴴ = 1 :=
  R.carrierPass_unitary _

section After

variable (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {T : Type} [Fintype T] [DecidableEq T]

theorem afterBundle_one : afterBundle R B (1 : Matrix (Fin k × T) (Fin k × T) ℂ) = 1 := by
  unfold afterBundle
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
    (bundleObjectPass_unitary R B).1, Matrix.one_mul, Matrix.one_kronecker_one]

theorem afterBundle_mul (X Y : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterBundle R B (X * Y) = afterBundle R B X * afterBundle R B Y := by
  unfold afterBundle
  have hu : (bundleObjectPass R B ⊗ₖ (1 : Matrix T T ℂ)) * ((bundleObjectPass R B)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, (bundleObjectPass_unitary R B).2, Matrix.one_mul, Matrix.one_kronecker_one]
  have hm : ((1 : Matrix B.L B.L ℂ) ⊗ₖ (X * Y)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hm]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (bundleObjectPass R B ⊗ₖ (1 : Matrix T T ℂ)), hu, Matrix.one_mul]

theorem afterBundle_conjTranspose (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    (afterBundle R B X)ᴴ = afterBundle R B Xᴴ := by
  unfold afterBundle
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end After

end SymPlGH.Paper.Section15Steps
