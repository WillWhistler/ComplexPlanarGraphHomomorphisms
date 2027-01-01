module

public import SymPlGH.Paper.Section15PiecesChartStringRangeCut
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesStringRight1572

/-!
# Absorption of the tail projection

After splitting off the first piece, a matching right cut inserts the
next left cut on the tail. The resulting tail projection acts as the
identity on either side of the cut string.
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

private theorem chart_absorb_idem {Y : Type} [Fintype Y] (A B : Matrix Y Y ℂ)
    (hA : A * A = A) (hB : B * B = B) (h : B * A = A * B) :
    A * B * (A * B) = A * B := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A B A, h, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB]

private theorem chart_absorb_tail {Y : Type} [Fintype Y] (g G A B : Matrix Y Y ℂ)
    (h : g * A = g * B) (hg : g * B = B * g) (hG : G * A = A * G)
    (hA : A * A = A) (hB : B * B = B) :
    B * (g * A) = g * A ∧ (g * A) * B = g * A ∧ A * (G * A) = G * A := by
  rw [h]
  exact ⟨by rw [← Matrix.mul_assoc, ← hg, Matrix.mul_assoc, hB],
    by rw [Matrix.mul_assoc, hB],
    by rw [← Matrix.mul_assoc, ← hG, Matrix.mul_assoc, hA]⟩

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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)
local notation "IdW" => fun n => (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

local notation "Tail" => fun f (xs : List (Cs.X pieceSort)) => AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs)
local notation "Cut" => fun e x (xs : List (Cs.X pieceSort)) => (LC e (PP x) ⊗ₖ (IdW) xs.length) * AD (PS xs)
local notation "Full" => fun x (xs : List (Cs.X pieceSort)) => (PP x ⊗ₖ (IdW) xs.length) * AD (PS xs)

/-- In split coordinates the carried projection of the next cut fixes
the cut string on both sides. The uncut tail fixes the uncut string. -/
theorem chart_string_absorb (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (hc : Cp e) (hf : Cp f) (hee : LC e (PP x) = RC f (PP x)) :
    (Tail) f xs * (Cut) e x xs = (Cut) e x xs ∧
      (Cut) e x xs * (Tail) f xs = (Cut) e x xs ∧
      AD (PS xs) * (Full) x xs = (Full) x xs := by
  have h : (Cut) e x xs = (LC e (PP x) ⊗ₖ (IdW) xs.length) * (Tail) f xs := by
    let t := doubledSplit (q := q) (k := k) xs.length
    apply Matrix.submatrix_injective t.surjective t.surjective
    exact (chart_split_left M xfer roots conj keep positive d lxfer hpc R e x xs).symm.trans
      (chart_string_cut_next M xfer roots conj keep positive d lxfer hpc R x xs hc hf hee)
  have hS := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs
  have hd := chart_absorb_idem _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hf xs)
    hS (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs f)
  refine chart_absorb_tail _ _ _ _ h
    (chart_string_cut_comm M xfer roots conj keep positive d lxfer hpc R x xs hc hf)
    (chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R (PP x)
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (PS xs)
      (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs)) ?_ ?_
  · rw [← afterDoubled_mul, hS]
  · dsimp only
    rw [← afterDoubled_mul, hd]

end SymPlGH.Paper.Section15Steps
