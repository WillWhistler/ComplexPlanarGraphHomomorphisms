module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# One-letter words of lifts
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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer Wc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

/-- Erase the empty tail of a singleton word. -/
def chartSingleWord (B : Obj) : Wd [B] ≃ B.L := Equiv.prodPUnit _

/-- Erase the same tail beside a numbering. -/
def chartSingleLift (k : ℕ) (B : Obj) : LL k [B] ≃ Fin k × B.L :=
  Equiv.prodCongr (Equiv.refl _) (chartSingleWord M xfer roots conj keep positive d hpc B)

/-- Two singleton factors in the order used by the lift passage. -/
def chartPairLift (k : ℕ) (B Z : Obj) : LL k [B,Z] ≃ (Fin k × B.L) × Z.L :=
  (Equiv.prodCongr (Equiv.refl (Fin k))
    (Equiv.prodCongr (Equiv.refl B.L) (chartSingleWord M xfer roots conj keep positive d hpc Z))).trans
    (Equiv.prodAssoc _ _ _).symm

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

theorem chartSingle_left (B : Obj) (z : Fin k → ℂ) :
    let s := chartSingleLift M xfer roots conj keep positive d hpc k B
    wordLeft M xfer roots conj keep positive d lxfer hpc R [B] z =
      (liftLeft M xfer roots conj keep positive d lxfer hpc R B z).submatrix s s := by
  let w := chartSingleWord M xfer roots conj keep positive d hpc B
  have h := Matrix.submatrix_one_equiv (α := ℂ) w
  ext ⟨a,u⟩ ⟨b,v⟩
  change leftMulR (frobRegAlg R) z a b * (1 : Matrix (Wd [B]) (Wd [B]) ℂ) u v =
    leftMulR (frobRegAlg R) z a b * ((1 : Matrix B.L B.L ℂ).submatrix w w) u v
  rw [h]
end SymPlGH.Paper.Section15Steps

