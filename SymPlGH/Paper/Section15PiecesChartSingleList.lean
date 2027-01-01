module

public import SymPlGH.Paper.Section15PiecesChartSingleton
public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# The right action on lists beside a singleton word
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

/-- Identifying two carriers block by block identifies their right actions on the frame. -/
theorem SameBlocks.frameRight_submatrix {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {U : F.Carrier X} {V : F.Carrier Y} {e : X ≃ Y} (h : SameBlocks U V e) (Cs : F.Coords)
    (z : Cs.frameCode.H → ℂ) :
    let s := Equiv.prodCongr (Equiv.refl Cs.frameCode.H) e
    frameRight Cs U z = (frameRight Cs V z).submatrix s s := by
  let s := Equiv.prodCongr (Equiv.refl Cs.frameCode.H) e
  have hg := frobHom_submatrix (SameBlocks.refl V) h (frobHom_one V)
  have ht := frameRight_hom Cs hg z
  have hs : (1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ
      ((1 : Matrix Y Y ℂ).submatrix e (Equiv.refl Y)) =
      (1 : Matrix (Cs.frameCode.H × Y) (Cs.frameCode.H × Y) ℂ).submatrix s (Equiv.refl _) := by
    rw [Matrix.kroneckerMap_submatrix_right, Matrix.one_kronecker_one]
    rfl
  rw [hs, Matrix.mul_submatrix_one, Matrix.one_submatrix_mul] at ht
  ext i j
  have hij := congrFun (congrFun ht i) (s j)
  change frameRight Cs U z i (s.symm (s j)) = frameRight Cs V z (s i) (s j) at hij
  rw [Equiv.symm_apply_apply] at hij
  exact hij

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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer Wc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

/-- Erasing the empty tail of a singleton word preserves the right action on the full lists. -/
theorem chartSingle_list_right (Cs : (Fp).Coords) (B : Obj) (z : Cs.frameCode.H → ℂ) :
    let s := Equiv.prodCongr (Equiv.refl Cs.frameCode.H) (chartSingleWord M xfer roots conj keep positive d hpc B)
    listRightThrough M xfer roots conj keep positive d lxfer hpc
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [B]) z =
      (listRightThrough M xfer roots conj keep positive d lxfer hpc
        (bundleJointCarrier lxfer Wc B) z).submatrix s s :=
  (sameBlocks_tensor_unit (A := liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])
    (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc)
    (bundleJointCarrier lxfer Wc B)).frameRight_submatrix Cs z

end SymPlGH.Paper.Section15Steps
