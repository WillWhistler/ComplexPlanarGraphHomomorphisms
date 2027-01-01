module

public import SymPlGH.Evaluation.Odd.Fine.FineReader

/-!
# The opened fine strand is a strand component at the fine palette (Section 15)

See Section 15.

The point class of the opened bank of the fine strand contains the product, unit, whole reader, COPY,
counit, passages and unit sum of the opened code, so the opened fine strand at a component is a strand
component (`fineStrandComponent`), with the component data as the only hypotheses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opened fine strand at a component is a strand component** at the fine palette (Lemma 15.16):
the point class of the opened bank of the fine strand contains every arrow of the opened code. -/
def fineStrandComponent (hk : 0 < (cornerRefFrobenius hV).k)
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (p : Bool)
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentOfBank R hV hp pass (d.fineOpenedBank R hV hp pass full) p hk full vac hz hmin
    (d.unit_act R hV hp pass full p) (d.mul_act R hV hp pass full p) (d.reader_act R hV hp pass full p)
    (d.copy_act R hV hp pass full p) (d.counit_act R hV hp pass full p) (d.passStrand_act R hV hp pass full p)
    (d.passCode_act R hV hp pass full p) (d.unitSum_act R hV hp pass full p)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
