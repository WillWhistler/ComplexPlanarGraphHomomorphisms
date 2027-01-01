module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumRange
public import SymPlGH.Evaluation.Odd.Fine.FineCutVacuumFibre

/-!
# The vacuum of the fine cut as a range vacuum of the host (Lemma 15.17)

Lemma 15.17 (the vacuum `C_0 = B` of the matching cut with its symmetry, read in
the super fibre; one block dimension `d_B` by the powers rule, the
statements on the host with an `X` leg at the cut).

At a passing component of the two opened fine strands, with the crossings of the fine cut
(`FineCodeData.fineCutCrossings`), the trace functionals and the finite-dimensional arrows of the balanced word
category (`BalObj.traceRowState`, `BalObj.hom_finiteDimensional`): when the two positive closures of each strand
cup agree (`CupClosures`) and the diagram `G` of the vacuum has finite power rays on the host,
the vacuum of the fine cut is a range vacuum on the host `H = D_R ⊗ D_L` with the vacuum projection `Π_0`, the
vacuum product, the vacuum unit and the restricted host cable, of the dimension of a `VacuumBlocksRead` of its
graded blocks (`FineCodeData.exists_cutVacuumRangeCentre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents Matrix SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.CopyPartition
  SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- **The vacuum of the fine cut on the range of its vacuum projection**, as a `CutVacuumCentre` of the crossings
of the fine cut, together with a `VacuumBlocksRead` of its dimension. -/
theorem exists_fineCutVacuumCentre
    (hclos : (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).CupClosures)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).vacG ^ (n + 1)).asHom).Finite) :
    ∃ (W : CutVacuumCentre (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).toCutCrossingsCore)
      (B : VacuumBlocksRead), W.V.dB = (B.dB : ℝ) :=
  (d.fineCutCrossings R hV hp pass hk full vacR vacL hzR hzL hmin).exists_cutVacuumCentre
    BalObj.traceRowState BalObj.hom_finiteDimensional hclos hG

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
