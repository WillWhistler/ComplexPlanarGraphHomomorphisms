module

public import SymPlGH.Paper.Section15PiecesT2_1572Core
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15PrintedFamilyLiftPositivity
public import SymPlGH.Paper.Section15NumberingRealisable
public import SymPlGH.Paper.Section15CutsLongerListCarrier
public import SymPlGH.Paper.Section15PiecesStringRight1572
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# The maps of the lifts at the family of Lemma 15.67(a)

The lifts of the objects of grade zero are the numbered bundles `𝒩 ⊗ X̲` (Lemma 15.67), with the left action of `𝒩`
on the first factor and the right action through the passage of `𝒩` through the bundle.

* `LiftRealisable`: zero, or a realisable map of lifts from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′` (`LiftNumberingRealisable`).
* `liftLeft`, `liftRight`: the two actions of `𝒩` on `𝒩 ⊗ X̲`.
* `carriedPast`: an operator on `𝒩 ⊗ T` carried past a carrier `X̲` of the family, `1_X ⊗_𝒩 f` on
  `(𝒩 ⊗ X̲) ⊗_𝒩 (𝒩 ⊗ T) = 𝒩 ⊗ X̲ ⊗ T`.
* `liftPass`: the passage of two lifts, the passage of the bundles beside the identity of `𝒩`.
* `IsLiftMap`: **a map of the lifts** (the proof of Lemma 15.71; Lemma 15.75): realisable, commuting with the two
  actions, and passed by every lift: `c_{X′,Z} (g ⊗ 1) = (1 ⊗ g) c_{X,Z}` for the lift of every object `Z` of grade
  zero, the lifts taken whole, at all places at once.
* `rightActLin`: the right action of `𝒩` on `𝒩 ⊗ Vᵛ V` as a linear map; `numLeft_numRight_comm`: the two actions
  commute; `numRight_conjTranspose`: `numRight(z)^* = numRight(z^♯)`.

Paper: Lemmas 15.67, 15.71 and 15.75.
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
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- The bundles of the objects of grade zero (Lemma 15.67). -/
abbrev LiftObj := BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A realisable map of lifts**: zero, or a map from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′` whose extension `(ι ⊗ 1) g (ι ⊗ 1)^*` is the
restriction of a map realisable from the frame word beside the bundle to the frame word beside the other, commuting
with the regular projection and the two actions of the list algebra (`LiftNumberingRealisable`, Lemma 13.28). -/
def LiftRealisable {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) : Prop :=
  g = 0 ∨ LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B') (bundleWC M B) (bundleWC M B') g

/-- **The left action of `𝒩` on a lift**: `L_z ⊗ 1`. -/
def liftLeft (B : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ) :
    Matrix (Fin k × B.L) (Fin k × B.L) ℂ :=
  leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)

/-- **The right action of `𝒩` on a lift**, through the passage of `𝒩` through the bundle. -/
def liftRight (B : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ) :
    Matrix (Fin k × B.L) (Fin k × B.L) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R)
    (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) z

/-- **An operator carried past a carrier**: `1_Y ⊗_𝒩 f` for an operator `f` from `𝒩 ⊗ T` to `𝒩 ⊗ T′`, realised on
`𝒩 ⊗ Y ⊗ T` as `(c_Y^* ⊗ 1)(1_Y ⊗ f)(c_Y ⊗ 1)`, `c_Y` the passage of `𝒩` through the carrier `Y`. -/
def carriedPast {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T']
    [DecidableEq T'] (V : (Fp).Carrier Y) (f : Matrix (Fin k × T') (Fin k × T) ℂ) :
    Matrix ((Fin k × Y) × T') ((Fin k × Y) × T) ℂ :=
  ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
    ((1 : Matrix Y Y ℂ) ⊗ₖ f).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (R.carrierPass V ⊗ₖ (1 : Matrix T T ℂ))

/-- **The passage of two lifts** `c_{X,Z}` from `𝒩 ⊗ X̲ ⊗ Z̲` to `𝒩 ⊗ Z̲ ⊗ X̲`: the passage of the bundles beside the
identity of `𝒩` (Lemma 15.67). -/
def liftPass (B Z : LiftObj M xfer roots conj keep positive d hpc) :
    Matrix ((Fin k × Z.L) × B.L) ((Fin k × B.L) × Z.L) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ bundleCross M xfer roots conj keep positive d B Z).submatrix
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- **A map of the lifts** (the proof of Lemma 15.71; Lemma 15.75): a realisable map `g` from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`
that commutes with the two actions of `𝒩` and is passed by the lift of every object `Z` of grade zero,
`c_{X′,Z} (g ⊗ 1) = (1_Z ⊗ g) c_{X,Z}`, the lifts taken whole (at all places at once). -/
def IsLiftMap {B B' : LiftObj M xfer roots conj keep positive d hpc} (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :
    Prop :=
  LiftRealisable M xfer roots conj keep positive d lxfer hpc hper R g ∧
    (∀ z, g * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * g) ∧
    (∀ z, g * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * g) ∧
    ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
      liftPass M xfer roots conj keep positive d hpc (k := k) B' Z * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R
          (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z) g *
          liftPass M xfer roots conj keep positive d hpc (k := k) B Z

/-! ### The right action on the doubled wire as a linear map -/

/-- **The two actions of `𝒩` on `𝒩 ⊗ Vᵛ V` commute.** -/
theorem numLeft_numRight_comm (z w : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU w
  unfold numLeft numRight
  rw [← e]
  exact leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _ hL z w

/-- The right action of `𝒩` on `𝒩 ⊗ Vᵛ V` through the passage: `numRight v = cᴴ (1 ⊗ R_v) c`. -/
theorem numRight_eq_passConj (v : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R v =
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) v) *
        R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU v
  rw [numRight, ← e]
  rfl

/-- The adjoint in `𝒩` read through the right multiplication: `z^♯ = R_z^* 1`. -/
def rightStar {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ) (z : Λ → ℂ) : Λ → ℂ :=
  (rightMulR A z)ᴴ *ᵥ A.unit

/-- **The right action respects adjoints**: `numRight(z)^* = numRight(z^♯)`. -/
theorem numRight_conjTranspose (z : Fin k → ℂ) :
    (numRight M xfer roots conj keep positive d lxfer hpc R z)ᴴ =
      numRight M xfer roots conj keep positive d lxfer hpc R (rightStar (frobRegAlg R) z) := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) z
  rw [numRight_eq_passConj, numRight_eq_passConj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hR,
    Matrix.mul_assoc]
  rfl

theorem numRight_smul (c : ℂ) (a : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R (c • a) =
      c • numRight M xfer roots conj keep positive d lxfer hpc R a := by
  ext p r
  simp only [numRight, SymPlGH.Paper.numberedRightAct, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The right action of `𝒩` on `𝒩 ⊗ Vᵛ V` as a linear map.** -/
def rightActLin : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ where
  toFun := numRight M xfer roots conj keep positive d lxfer hpc R
  map_add' := numRight_add M xfer roots conj keep positive d lxfer hpc R
  map_smul' := numRight_smul M xfer roots conj keep positive d lxfer hpc R

end SymPlGH.Paper.Section15Steps
