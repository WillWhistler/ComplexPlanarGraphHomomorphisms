module

public import SymPlGH.Paper.Section15PiecesChartMulAppendCore
public import SymPlGH.Paper.Section15PiecesChartMulAppendPast
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE

/-!
# Multiplication on a concatenated string

In split coordinates the multiplication first passes the right word
of the first input through the left word of the second input, then
applies the two word multiplications.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sm" => stringMul M xfer roots conj keep positive d hpc

private theorem chart_past_split {T U V : List Obj} (h : T = U ++ V) :
    reindexZ s₀ (wC T [Z₀]) = reindexPass ((Equiv.cast (congrArg wL h)).trans (wA U V))
      (prodPass (reindexZ s₀ (wC U [Z₀])) (reindexZ s₀ (wC V [Z₀]))) := by
  subst T
  rw [wordCross_append_prodPass, prodPass_reindexZ]
  rfl

private theorem chart_mul_split_cons {T U V : List Obj} (h : T = U ++ V)
    (h' : Z₀ :: T = (Z₀ :: U) ++ V) :
    (Equiv.cast (congrArg wL h')).trans (wA (Z₀ :: U) V) =
      (Equiv.prodCongr (Equiv.refl (Z₀).L) ((Equiv.cast (congrArg wL h)).trans (wA U V))).trans
        (Equiv.prodAssoc _ _ _).symm := by
  subst T
  rfl

variable {Cs : (Fp).Coords}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append M xfer roots conj keep positive d lxfer hpc

/-- Physical splitting of a concatenation of two strings of zero bundles. -/
abbrev chartMulSplit (xs ys : List (Cs.X pieceSort)) :
    wL (zw (xs ++ ys).length) ≃ wL (zw xs.length) × wL (zw ys.length) :=
  (Equiv.cast (congrArg wL (Za xs ys))).trans (wA (zw xs.length) (zw ys.length))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sp" => chartMulSplit M xfer roots conj keep positive d lxfer hpc

/-- The passage through a letter from the right crosses the suffix first. -/
theorem chart_past_append (xs ys : List (Cs.X pieceSort)) :
    Xp (xs ++ ys).length = reindexPass (Sp xs ys) (prodPass (Xp xs.length) (Xp ys.length)) := by
  rw [← chart_past_reindex M xfer roots conj keep positive d hpc (xs ++ ys).length,
    ← chart_past_reindex M xfer roots conj keep positive d hpc xs.length,
    ← chart_past_reindex M xfer roots conj keep positive d hpc ys.length]
  exact chart_past_split M xfer roots conj keep positive d hpc (Za xs ys)

/-- Multiplication at a word with a first letter. -/
theorem chart_mul_cons (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (n : ℕ) :
    Sm μ (n + 1) = wordMul (Xp n) μ (Sm μ n) :=
  stringMul.eq_2 M xfer roots conj keep positive d hpc μ n

set_option maxHeartbeats 780000 in
/-- Multiplication on the concatenation is multiplication on the two factors
after the crossing of the middle two words. -/
theorem chart_mul_append (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (xs ys : List (Cs.X pieceSort)) :
    Sm μ (xs ++ ys).length =
      (wordMul (wC (zw ys.length) (zw xs.length)) (Sm μ xs.length) (Sm μ ys.length)).submatrix
        (Sp xs ys) (Equiv.prodCongr (Sp xs ys) (Sp xs ys)) := by
  induction xs with
  | nil =>
    ext t ⟨a,b⟩
    change Sm μ ys.length t (a,b) =
      wordMul (wC (zw ys.length) []) (Sm μ 0) (Sm μ ys.length) ((),t) (((),a),((),b))
    rw [wordCross_nil_right]
    simp only [wordMul, Matrix.of_apply, sum_wordL_nil, stringMul, mul_one, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | cons x xs ih =>
    have he : Sp (x :: xs) ys =
        (Equiv.prodCongr (Equiv.refl (Z₀).L) (Sp xs ys)).trans (Equiv.prodAssoc _ _ _).symm :=
      chart_mul_split_cons M xfer roots conj keep positive d hpc (Za xs ys) (Za (x :: xs) ys)
    change Sm μ ((xs ++ ys).length + 1) =
      (wordMul (wC (zw ys.length) (zw (xs.length + 1))) (Sm μ (xs.length + 1)) (Sm μ ys.length)).submatrix
        (Sp (x :: xs) ys) (Equiv.prodCongr (Sp (x :: xs) ys) (Sp (x :: xs) ys))
    rw [chart_mul_cons, chart_mul_cons, chart_past_append M xfer roots conj keep positive d lxfer hpc xs ys,
      chart_past_cons, ih, chart_mul_reindex, chart_mul_reassoc, he]
    rfl

end SymPlGH.Paper.Section15Steps
