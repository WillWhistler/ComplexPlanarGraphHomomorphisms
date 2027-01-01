module

public import SymPlGH.Paper.Section15StepsHostCommHost
public import SymPlGH.Paper.Section15StepsShoreChartsMembers
public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferRange
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct

/-!
# Lemma 15.35, the passage of the fine classes through the host

The host uses the two physical terminals of the leg and its dual. The self-passage and the
four-cycle give the copying and unit laws. The map in these charts is the local bank member
`hostZPass_mem`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

section Passage

variable {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The blocks of the host passage form a magic unitary. -/
theorem hostZPass_magic : CheckerboardBlockProjections (hostZPass M) := by
  rw [hostPass_eq_successive]
  exact (fineSelf_magic M).successiveCarrier (fourCycleS_blocks charts.right charts.rightForm M.hadamard).1

/-- The fine classes pass through the host by a unitary satisfying the copy and unit laws. -/
theorem hostZPass_isPassage : StepsDualYB.IsPassage (hostZPass M) := by
  have h := hostZPass_magic M
  exact (MagicUnitary.passage_iff_magicEntries _).2 ⟨h.hermitian, h.idempotent, h.rowSum, h.columnSum⟩

/-- At the original host hypotheses, the commutant identification and all the passage laws. -/
theorem lemma_15_35_host_passage (k : ℕ) (r : Fin k) :
    type_of% (lemma_15_35_host_full M k r) ∧ StepsDualYB.IsPassage (hostZPass M) ∧
      PassageOnRange 1 (hostZPass M) ∧ CheckerboardBlockProjections (hostZPass M) :=
  ⟨lemma_15_35_host_full M k r, hostZPass_isPassage M, hostZPass_onRange M, hostZPass_magic M⟩

end Passage

section Realisation

variable [NeZero period] {S : ChargedSupportInputs D period pair}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- The fine classes of rows on their terminal of degree zero. -/
def hostFineRows : WordChart LP pair.rightSupport :=
  ⟨1, shores (leftHostAL M).word, currents (leftHostAL M).word, dChart M, d_iso M⟩

/-- The host on the two terminals of the physical leg and its dual in the chart of Lemma 15.35. -/
def hostZWord : WordChart LP (pair.rightSupport × Fin q) :=
  ⟨1 + 1, Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))),
    Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))),
    zChart (D := D) (period := period) (S := S), z_iso M⟩

include xfer roots conj keep positive in
/-- Both host wires, the passage and its adjoint are realisable on their actual boundaries. -/
theorem hostZPass_realisable :
    (hostFineRows M).Realisable (hostFineRows M) 1 ∧
    (hostZWord M).Realisable (hostZWord M) 1 ∧
    ((hostFineRows M).tensor (hostZWord M)).Realisable ((hostZWord M).tensor (hostFineRows M)) (hostZPass M) ∧
    ((hostZWord M).tensor (hostFineRows M)).Realisable ((hostFineRows M).tensor (hostZWord M)) (hostZPass M)ᴴ := by
  have h := hostZPass_mem M xfer roots conj keep positive
  exact ⟨leftFine_wire M xfer, z_wire M xfer roots conj keep positive, h, local_adjoint C conj keep h⟩

include xfer roots conj keep positive in
/-- The same passage in the fine wire of any fine code datum on the given shores. -/
theorem hostZPass_realisable_at (d : FineCodeData M.X S.charts.right S.charts.left) :
    ((shoreFineWires M d).wordL.tensor (hostZWord M)).Realisable
      ((hostZWord M).tensor (shoreFineWires M d).wordL) (hostZPass M) := by
  have h := hostZPass_mem M xfer roots conj keep positive
  rw [leftHostAL_currents] at h
  rw [fineWordL_eq M d]
  exact h

include xfer roots conj keep positive in
/-- Lemma 15.35 with a realisable passage of the fine classes through the host. -/
theorem lemma_15_35_full (k : ℕ) (r : Fin k) :
    type_of% (lemma_15_35_host_passage M k r) ∧
    type_of% (hostZPass_realisable M xfer roots conj keep positive) ∧
    ∀ d : FineCodeData M.X S.charts.right S.charts.left,
      ((shoreFineWires M d).wordL.tensor (hostZWord M)).Realisable
        ((hostZWord M).tensor (shoreFineWires M d).wordL) (hostZPass M) :=
  ⟨lemma_15_35_host_passage M k r, hostZPass_realisable M xfer roots conj keep positive,
    hostZPass_realisable_at M xfer roots conj keep positive⟩

end Realisation

end SymPlGH.Paper.Section15Steps.Corner
