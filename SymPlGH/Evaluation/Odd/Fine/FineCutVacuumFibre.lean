module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumFibre
public import SymPlGH.Evaluation.Odd.Fine.FineCutCrossings

/-!
# The super fibre functor of the vacuum ranges at the fine cut (Lemma 15.17)

Lemma 15.17 (the super fibre functor of the symmetric family at the matching cut),
Section 44 (the balanced word category with the trace functionals of the matrices).

The balanced word category is a positive dagger category with finite-dimensional arrows: the trace of the
matrix of an endomorphism is a faithful positive functional (`BalObj.traceRowState`) and the arrows between
two words are matrices (`BalObj.hom_finiteDimensional`). So the vacuum ranges of the two opened fine strands
at a passing component carry the unitary super fibre of Lemma 15.17
(`FineCodeData.exists_cutVacuumFibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

namespace BalObj

open CategoryTheory SymPlGH.Evaluation.Odd.Chains

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

/-- **The trace functional of an object of the balanced word category**: the trace of the matrix of an
endomorphism, faithful and positive. -/
def traceRowState (X : BalObj A) : (BalObj.monoidalDagger A).toComplexDagger.RowState X where
  functional := (BimCat.bimRowState X.bo).functional
  hermitian a := (BimCat.bimRowState X.bo).hermitian a
  positive Y f := (BimCat.bimRowState X.bo).positive Y.bo f
  faithful Y f hf := (BimCat.bimRowState X.bo).faithful Y.bo f hf

/-- **The arrows between two words of the balanced word category form a finite-dimensional space.** -/
theorem hom_finiteDimensional (X Y : BalObj A) : FiniteDimensional ℂ (X ⟶ Y) :=
  BimCat.bim_finiteDimensional X.bo Y.bo

end BalObj

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents Matrix SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.CopyPartition
  SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record

attribute [local instance] StrandComponent.positionGroup
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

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

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
