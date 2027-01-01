module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# The coordinates of the crossing of a word with one chart bundle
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
local notation "LL" => liftL M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc

/-- Split off the final singleton and erase its empty tail. -/
def chartStepInput {k : ℕ} (n : ℕ) : LL k (zw n ++ [Z₀]) ≃ ((Fin k × (Wd) n) × (Z₀).L) :=
  (liftAppend M xfer roots conj keep positive d hpc (k := k) (zw n) [Z₀]).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit (Z₀).L))

/-- Separate the leading chart bundle from the remaining word. -/
def chartStepOutput {k : ℕ} (n : ℕ) : LL k ([Z₀] ++ zw n) ≃ ((Fin k × (Z₀).L) × (Wd) n) :=
  (Equiv.prodAssoc (Fin k) (Z₀).L ((Wd) n)).symm

include lxfer in
/-- Both unitary equations for passing a word through a single chart bundle. -/
theorem chartWord_past_unitary (n : ℕ) :
    (XX n)ᴴ * XX n = 1 ∧ XX n * (XX n)ᴴ = 1 := by
  induction n with
  | zero => exact unitCarrierPassage_unitary (X := (Z₀).L)
  | succ n ih =>
    rw [chartWord_past_succ]
    have hu := Corner.bundleCross_unitary M xfer roots conj keep positive d Z₀ Z₀ lxfer
    exact successiveCablePassage_unitary _ _ hu.1 hu.2 ih.1 ih.2

end SymPlGH.Paper.Section15Steps

