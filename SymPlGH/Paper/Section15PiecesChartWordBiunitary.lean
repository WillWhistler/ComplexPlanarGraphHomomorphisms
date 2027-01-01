module

public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15PiecesChartBundleOrth
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# Orthogonality of the word passage in both orders

A passage through the doubled wire is its own mate after exchanging the
two legs. This symmetry composes through a word, so ordinary unitarity
gives the block identity with the adjoint on the second factor as well.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chartWord_mate_cons {Y H W : Type} [Fintype Y]
    (P : Matrix (Y × H) (H × Y) ℂ) (Q : Matrix (Y × W) (W × Y) ℂ) (τ : Y ≃ Y)
    (hp : ∀ y p a t, P (y,p) (a,t) = star (P (τ y,a) (p,τ t)))
    (hq : ∀ y p a t, Q (y,p) (a,t) = star (Q (τ y,a) (p,τ t))) :
    ∀ y p a t, successiveCablePassage P Q (y,p) (a,t) =
      star (successiveCablePassage P Q (τ y,a) (p,τ t)) := by
  rintro y ⟨p,b⟩ ⟨a,d⟩ t
  simp only [successiveCablePassage, Matrix.mul_apply, passageBlock, star_sum]
  refine Fintype.sum_equiv τ _ _ fun z => ?_
  rw [hp y p a z, hq z b d t, star_mul']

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)
local notation "DW" => strType q [false, true]
local notation "PP" => bundlePassB M xfer roots conj keep positive d Z₀ [false, true]
local notation "QQ" => liftWordPassDW M xfer roots conj keep positive d hpc

local notation "pb" => passBlockDW M xfer roots conj keep positive d hpc

/-- Both unitary equations for the passage of a word through the doubled wire. -/
theorem chartWord_pass_unitary (n : ℕ) :
    (QQ (zw n))ᴴ * QQ (zw n) = 1 ∧ QQ (zw n) * (QQ (zw n))ᴴ = 1 := by
  induction n with
  | zero => exact unitCarrierPassage_unitary (X := DW)
  | succ n ih =>
    rw [chartWord_pass_succ]
    have hu := bundlePassB_unitary M xfer roots conj keep positive d Z₀ [false, true]
    exact successiveCablePassage_unitary PP (QQ (zw n)) hu.1 hu.2 ih.1 ih.2

include lxfer

/-- The mate of the word passage exchanges the two legs of the doubled wire. -/
theorem chartWord_pass_mate (n : ℕ) :
    ∀ y p a t, QQ (zw n) (y,p) (a,t) = star (QQ (zw n) (dwSwap y,a) (p,dwSwap t)) := by
  induction n with
  | zero =>
    intro y p a t
    change (if y = t then (1 : ℂ) else 0) = star (if dwSwap y = dwSwap t then 1 else 0)
    simp
  | succ n ih =>
    rw [chartWord_pass_succ]
    exact chartWord_mate_cons PP (QQ (zw n)) dwSwap
      (chart_bundle_doubled_mate M xfer roots conj keep positive d lxfer hpc Z₀) ih

/-- Orthogonality with the adjoint on the second block, including for the empty word. -/
theorem chartWord_pass_biunitary (n : ℕ) (u v : (Wd) n) :
    (∑ a, pb (zw n) u a * (pb (zw n) v a)ᴴ) = if u = v then 1 else 0 := by
  have h := (chart_passageBlock_orth _ (chartWord_pass_unitary M xfer roots conj keep positive d hpc n)
    dwSwap (chartWord_pass_mate M xfer roots conj keep positive d lxfer hpc n)).2 v u
  simp only [eq_comm (a := v) (b := u)] at h
  exact h

end SymPlGH.Paper.Section15Steps

