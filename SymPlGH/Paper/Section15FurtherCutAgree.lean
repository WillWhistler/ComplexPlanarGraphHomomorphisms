module

public import SymPlGH.Paper.Section15FurtherCutProjection
public import SymPlGH.Paper.Section15PiecesFurtherCut
public import SymPlGH.Paper.Section15PiecesT2_1572Lifts

/-!
# Agreement of a further cut at both ends of the numbered piece

One central element implements the cut from either side. It acts by a scalar
on each minimal central block. Wherever the cut meets the block its idempotence
forces that scalar to be one.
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

section Family

open SymPlGH.Evaluation.Odd.Codes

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

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k) (hper : 2 < period)

local notation "DW" => strType q [false, true]
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "NA" => frobNumberingAlgebra R

/-- The idempotence needed in the scalar test is the idempotence of the cut itself. -/
private theorem agree_on_cut {I : Type} [Fintype I] [DecidableEq I] {B Z T Y : Matrix I I ℂ} {c : ℂ}
    (hs : B * Z = c • B) (hsel : T = Z * Y) (hi : T * T = T) (hl : Y * T = T) (hr : T * Y = T)
    (hne : B * T ≠ 0) : B * T = B * Y := by
  have h := SymPlGH.Paper.Section15.furtherCut_eq B Z T Y c hs (hr.trans hsel) (hr.trans hl.symm) hi
  rw [hr] at h
  exact h hne

/-- On each minimal central summand met on either side, the further cut agrees with the piece there. -/
theorem numberedFurtherCut_agree {x : Cs.X pieceSort} {Q : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (h : NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x Q)
    (e : Fin k → ℂ) (hk : (NA).IsCentralProj e)
    (hmin : ∀ e', (NA).IsCentralProj e' → (NA).Le e' e → e' = 0 ∨ e' = e) :
    (NL e * (Q * GG x) ≠ 0 → NL e * (Q * GG x) = NL e * GG x) ∧
    (NR e * (Q * GG x) ≠ 0 → NR e * (Q * GG x) = NR e * GG x) := by
  obtain ⟨-, -, hi, hl, hr, -, z, hz, -, hzL, hzR⟩ := h
  have hzc : (NA).IsCentralElem z := frobNumbering_central_of R hz
  obtain ⟨c, hc⟩ := NumberingAlgebra.central_mul_minimal (frobNumberingAlgebra_laws R) hzc hk hmin
  have hL : NL e * NL z = c • NL e := by
    rw [← numLeft_prod, ← frobNumberingAlgebra_nprod, ← hzc e, hc]
    rw [numLeft, numLeft, leftMulR_smul', Matrix.smul_kronecker]
  have hR : NR e * NR z = c • NR e := by
    rw [← numRight_prod, ← frobNumberingAlgebra_nprod, hc, numRight_smul]
  exact ⟨agree_on_cut hL hzL hi hl hr, agree_on_cut hR hzR hi hl hr⟩

end Family

end SymPlGH.Paper.Section15Steps
