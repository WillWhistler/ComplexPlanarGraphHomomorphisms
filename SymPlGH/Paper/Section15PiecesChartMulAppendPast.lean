module

public import SymPlGH.Paper.Section15PiecesLiftCrossSymm
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Identifying the passage of a word through one letter

The recursive passage of a string through a zero bundle agrees with
the passage through the singleton word. This identifies the first
crossing of any product split before the first letter.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


open StrandPass

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xp" => wordPastZero M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => wordLetterEquiv M xfer roots conj keep positive d hpc Z₀

/-- The one-letter passage in singleton coordinates. -/
theorem chart_past_reindex (n : ℕ) :
    reindexZ s₀ (wC (zw n) [Z₀]) = Xp n := by
  induction n with
  | zero =>
    ext ⟨x,⟨⟩⟩ ⟨⟨⟩,y⟩
    change (if (x, ()) = (y, ()) then (1 : ℂ) else 0) = if x = y then 1 else 0
    simp
  | succ n ih =>
    change reindexZ s₀ (wC (Z₀ :: zw n) [Z₀]) = _
    rw [wordCross_cons_prodPass, ← prodPass_reindexZ, reindexZ_bundleWordCross_single, ih]
    ext ⟨x,y,v⟩ ⟨⟨z,w⟩,a⟩
    simp only [prodPass_apply, wordPastZero, Matrix.of_apply]

/-- Entries of the crossing through a singleton word. -/
theorem chart_past_single (n : ℕ) (a : (Z₀).L) (v w : wL (zw n)) (b : (Z₀).L) :
    wC (zw n) [Z₀] ((a,()),v) (w,(b,())) = Xp n (a,v) (w,b) :=
  congrFun (congrFun (chart_past_reindex M xfer roots conj keep positive d hpc n) (a,v)) (w,b)

/-- Passing a word through a nonempty word, starting at its first letter. -/
theorem chart_past_cons (m n : ℕ) :
    wC (zw m) (zw (n + 1)) = zPass (Xp m) (wC (zw m) (zw n)) := by
  change wC (zw m) ([Z₀] ++ zw n) = _
  rw [wordCross_append_zPass, ← chart_past_reindex M xfer roots conj keep positive d hpc m,
    zPass_reindex_left]
  rfl

end SymPlGH.Paper.Section15Steps
