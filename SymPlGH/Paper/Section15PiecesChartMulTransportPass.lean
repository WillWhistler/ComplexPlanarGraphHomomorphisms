module

public import SymPlGH.Paper.Section15PiecesChartWordMulPass
public import SymPlGH.Paper.Section15PiecesChartWordMulSeed
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsData
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# The product on a word passes the doubled wire

Splitting the input at the concatenation expresses its passage block as a
product of the blocks for the two words. This puts the passage law for
the word multiplication in the coordinates of the calculus.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "ρW" => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)
local notation "DW" => strType q [false, true]
local notation "PM" => strProdMat M xfer roots conj keep positive d hpc

local notation "wA" => wordAppend M xfer roots conj keep positive d hpc
local notation "ρB" B:max => bundlePassB M xfer roots conj keep positive d B [false,true]

theorem chart_mul_pass_append (A B : List Obj) (a b : WL (A ++ B)) :
    passageBlock (ρW (A ++ B)) a b =
      passageBlock (ρW A) (wA A B a).1 (wA A B b).1 *
      passageBlock (ρW B) (wA A B a).2 (wA A B b).2 := by
  induction A with
  | nil =>
    have hnil : passageBlock (ρW []) () () = (1 : Matrix DW DW ℂ) := by
      ext i j
      rfl
    change passageBlock (ρW B) a b = passageBlock (ρW []) () () * passageBlock (ρW B) a b
    rw [hnil, Matrix.one_mul]
  | cons C A ih =>
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    change passageBlock (dwTensorPass (ρB C) (ρW (A ++ B))) (u,a) (v,b) =
      passageBlock (dwTensorPass (ρB C) (ρW A)) (u,(wA A B a).1) (v,(wA A B b).1) *
        passageBlock (ρW B) (wA A B a).2 (wA A B b).2
    rw [passageBlock_dwTensorPass, passageBlock_dwTensorPass, ih, Matrix.mul_assoc]

include lxfer in
theorem chart_strProdMat_pass
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (n : ℕ) :
    MatrixPassNatural (ρW (zw n ++ zw n)) (ρW (zw n)) (PM (ml * Uᴴ) n) := by
  have hp := chartWord_mul_blocks (ρB Z₀) (ml * Uᴴ)
    (chartWord_mul_pass M xfer roots conj keep positive d lxfer hpc hU hml)
  have h := chartWord_mul_pass_all M xfer roots conj keep positive d lxfer hpc (ml * Uᴴ) hp n
  refine (matrixPassNatural_iff_block _ _ _).2 fun t b => ?_
  conv_rhs => rw [← (wA (zw n) (zw n)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [strProdMat, chart_mul_pass_append, Equiv.apply_symm_apply]
  simp only [wordDWPass_eq_liftWordPassDW]
  exact (h t (wA (zw n) (zw n) b).1 (wA (zw n) (zw n) b).2).symm

end SymPlGH.Paper.Section15Steps
