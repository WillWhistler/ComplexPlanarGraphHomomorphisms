module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Continuing a string from its endpoint

The endpoint of a running string is again minimal. A numbered cut there
gives a setting for the empty string, and a further run can be appended.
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

section Runs

variable {Z Y : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Y] {A : CutAlgebra Z Y}
  {MinR : Z → Prop} {k₀ : Z} {L L' : List (Y × Z)}

/-- A run from a minimal projection ends at a minimal projection. -/
theorem chart_string_runs_end (hk₀ : MinR k₀) (hL : A.StringRuns MinR k₀ L) :
    MinR (CutAlgebra.stringEnd k₀ L) := by
  induction L generalizing k₀ with
  | nil => exact hk₀
  | cons p L ih =>
    obtain ⟨G, k₁⟩ := p
    obtain ⟨_, _, hk₁, htail⟩ := hL
    exact ih hk₁ htail

/-- A run from the endpoint continues the original run. -/
theorem chart_string_runs_append (hL : A.StringRuns MinR k₀ L)
    (hL' : A.StringRuns MinR (CutAlgebra.stringEnd k₀ L) L') : A.StringRuns MinR k₀ (L ++ L') := by
  induction L generalizing k₀ with
  | nil => exact hL'
  | cons p L ih =>
    obtain ⟨G, k₁⟩ := p
    obtain ⟨heq, hne, hk₁, htail⟩ := hL
    exact ⟨heq, hne, hk₁, ih htail hL'⟩

end Runs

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RunS" => (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns MinR

variable (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ}
  (h : TSe O L k₀ e f)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kend" => CutAlgebra.stringEnd k₀ (L.map fun a => (Pr a.1, a.2))

include h in
/-- The empty string at the endpoint has both cuts equal to the original final cut. -/
theorem chart_reading_setting_end : TSe O [] Kend f f := by
  obtain ⟨hlr, hrl, hclose, honto, hk₀, hL, _, hf, _, _⟩ := h
  refine ⟨hlr, hrl, hclose, honto, chart_string_runs_end hk₀ hL, trivial, hf, hf, ?_, ?_⟩
  · change (leftMulR (frobRegAlg R) f ⊗ₖ _) * 1 = 1 * (rightMulR (frobRegAlg R) f ⊗ₖ _)
    rw [Matrix.mul_one, Matrix.one_mul, ← hf.1.1]
  · change 1 * (rightMulR (frobRegAlg R) f ⊗ₖ _) ≠ 0
    rw [Matrix.one_mul, ← hf.1.1]
    intro hzero
    have hz : leftMulR (frobRegAlg R) f = 0 := by
      ext a b
      have hx := congrArg (fun B => B (a, ()) (b, ())) hzero
      simpa only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] using hx
    apply hf.2.2.2.2.1
    rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R) f, hz, Matrix.zero_mulVec]

include h in
/-- A string running from the final cut's root gives a run on the appended list. -/
theorem chart_reading_runs_append (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : RunS Kend (L'.map fun p => (Pr p.1, p.2))) :
    RunS k₀ ((L ++ L').map fun p => (Pr p.1, p.2)) := by
  rw [List.map_append]
  exact chart_string_runs_append h.2.2.2.2.2.1 hL'

end SymPlGH.Paper.Section15Steps
