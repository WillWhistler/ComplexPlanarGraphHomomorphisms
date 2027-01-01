module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputs
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie
public import SymPlGH.Even.Record.EvenOldLetters

/-!
# The ties of the member frame at the charged record inputs

Lemmas 13.19 and 15.19.

The fields of the physical closure at the resolution member frame take ties between the record datum and the
slot resolution: the product of the datum is the compressed frame product, and its passage through each
letter is the compressed passage through the carrier of the letter. At the charged inputs both hold by
construction: the datum is read in the record field from the complex datum, whose product is
`F.compMulOf sort R.ι` and whose passage through an old letter is the compressed passage through its carrier
(`ofOld_passage`). With `wordPassage_tie` the passages through all words follow.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- **The product of the record datum is the compressed frame product.** -/
theorem datum_mul_tie (r r₁ r₂ : Fin k) :
    X.L.complexEmbedding (X.toInputs.datum.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂) :=
  ComplexRecordData.emb_mul X.complexData X.L X.f X.hf r (r₁, r₂)

/-- **The passage of the record datum through a letter is the compressed passage through its carrier.** -/
theorem datum_passage_tie (a : Fin (Charged.dLetters period)) (y'' : Fin qP) (r r' : Fin k) (y : Fin qP) :
    X.L.complexEmbedding (X.toInputs.datum.passage a (y'', r) (r', y)) =
      F.compPass (chargedDCarrier period V W a) sort R.ι (y'', r) (r', y) := by
  refine (ComplexRecordData.emb_passage X.complexData X.L X.f X.hf a (y'', r) (r', y)).trans ?_
  exact congrFun (congrFun (ofOld_passage (2 * period) (fun _ => qP) (chargedCarrier period V W)
    (Charged.dual period) sort R.ι (Charged.chargeOf period a)) (y'', r)) (r', y)

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
