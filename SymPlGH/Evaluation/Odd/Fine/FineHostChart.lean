module

public import SymPlGH.Evaluation.Odd.Fine.FineCutStrands
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Fine.HostChartFlat

/-!
# The chart of the host at the fine data (Lemma 15.16, Lemma 15.17)

Lemma 15.16 (the fine host `D_R ⊗ D_L` with the twisted product), Lemma 15.16,
Lemma 15.17.

At a component of the fine opening, the passage `τ = openedExch false true` of the opened `D_L` through
the opened `D_R` passes the product and the unit of `D_R`, and its adjoint `openedExch true false`
passes those of `D_L` (`FineNatural.mul_nat`, `unit_nat`, read through the detector of a strand); it is
unitary (`openedExch_unitary`). So the host of the two opened strands is a special dagger Frobenius
algebra (`FineCodeData.cutStrands_twistPassage`, `CutStrands.hostFrobeniusLaws`), and with the flat
standardness (Section 15) and the trivial centre of the flat host (Lemma 15.16, Lemma 15.17)
it has a chart read by blocks for every block chart of the corner reference
(`FineCodeData.exists_cutComponent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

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

/-- **The passage of the fine host passes both strands** (Lemma 15.16): `τ` passes the product and the
unit of the opened `D_R`, its adjoint those of the opened `D_L`, and `τ` is unitary. -/
theorem cutStrands_twistPassage :
    TwistPassage (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KR.A
      (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).KL.A
      (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).τ where
  unitary := (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).τ_unitary
  unitary' := (d.openedExch_unitary R hV hp pass false true).2
  natR := by
    have h := d.mul_nat R hV hp pass false true
    unfold DetectorPassage.Natural at h
    exact h
  natL' := by
    have h := d.mul_nat R hV hp pass true false
    unfold DetectorPassage.Natural at h
    have e1 : ((d.codeExchange R hV hp pass).detector true).pass (d.codeAlgebra R hV hp pass false).obj =
        (d.codeDagger R hV hp pass).adjoint (d.openedExch R hV hp pass false true) :=
      d.openedExch_back R hV hp pass
    have e2 : ((d.codeExchange R hV hp pass).detector true).pass
        ((d.codeAlgebra R hV hp pass false).obj ⊗ (d.codeAlgebra R hV hp pass false).obj) =
        cablePass' (((d.codeExchange R hV hp pass).detector true).pass (d.codeAlgebra R hV hp pass false).obj)
          (((d.codeExchange R hV hp pass).detector true).pass (d.codeAlgebra R hV hp pass false).obj) := rfl
    rw [e2, e1] at h
    exact h
  unitR := by
    have h := d.unit_nat R hV hp pass false true
    unfold DetectorPassage.Natural at h
    exact h
  unitL' := by
    have h := d.unit_nat R hV hp pass true false
    unfold DetectorPassage.Natural at h
    have e1 : ((d.codeExchange R hV hp pass).detector true).pass (d.codeAlgebra R hV hp pass false).obj =
        (d.codeDagger R hV hp pass).adjoint (d.openedExch R hV hp pass false true) :=
      d.openedExch_back R hV hp pass
    rw [e1] at h
    exact h

/-- **The fine host is a special dagger Frobenius algebra** (Lemma 15.16). -/
theorem cutStrands_hostFrobeniusLaws :
    (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.FrobeniusLaws :=
  CutStrands.hostFrobeniusLaws _ (d.cutStrands_twistPassage R hV hp pass hk full vacR vacL hzR hzL hmin)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
