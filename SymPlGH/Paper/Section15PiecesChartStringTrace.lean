module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs
public import SymPlGH.Paper.Section15PiecesChartStringHerm

/-!
# The trace of a cut string

Lemma 15.74 gives nonvanishing at the initial cut of any running string.
For two orthogonal projections, the trace of the product is its squared
Hilbert–Schmidt norm.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

private theorem chart_trace_prod_ne {Y : Type} [Fintype Y]
    (A B : Matrix Y Y ℂ) (hA : A * A = A) (hA' : Aᴴ = A) (hB : B * B = B) (hB' : Bᴴ = B)
    (hne : A * B ≠ 0) : Matrix.trace (A * B) ≠ 0 := by
  intro h
  apply hne
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul, hB', hA',
    Matrix.mul_assoc B A, Matrix.trace_mul_comm B, ← Matrix.mul_assoc A A B, hA, Matrix.mul_assoc, hB]
  exact h

/-- The identity of the cut string has nonzero trace for every string running from the root. -/
theorem chart_string_trace_ne_printed (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) :
    Matrix.trace ((leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord (L'.map Prod.fst).length))
        (strType q (doubledWord (L'.map Prod.fst).length)) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst)) ≠ 0 := by
  obtain ⟨hleft, hright, ⟨r, hr0, htr⟩, -, hk₀, -, he, -⟩ := h
  obtain ⟨_, ⟨_, heq, hne⟩, _⟩ := (lemma_15_74_printed_of_leftright M xfer roots conj keep positive d
    lxfer hpc hper R O hleft hright hr0 (fun x => (htr x).1) L' hk₀ hL').1 e he
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
    ⟨he.1.1, he.2.2.1, he.2.1⟩
  exact chart_trace_prod_ne _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc (L'.map Prod.fst))
    (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc (L'.map Prod.fst))
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst))
    (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst))
    (heq.trans_ne hne)

end SymPlGH.Paper.Section15Steps
