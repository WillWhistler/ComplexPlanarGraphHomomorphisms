module

public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWireCoords
public import SymPlGH.Evaluation.Odd.Record.ChargedFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record cup at the wire of the fused charged datum is the coordinate cup (Lemmas 13.19 and 15.17)

Lemma 15.17 (the wire `V = l(s, −e)` with `V^v` its dual), Lemma 13.19 (the
cup and the cap of the carriers), Lemma 15.7 (the charged letters and their genuine cups).

The cups of the charged datum are the genuine cups (`chargedInputs_cups`); read through the section `f` of the complex
embedding on the entries of the datum and through the letters of the wire, the record cup at the wire of the fused
charged datum is `δ` in the coordinates of the leg (`ChargedInputData.fusedWire_cup_emb`): the coordinate cup
`COPY 1ᵀ` of the carriers (`coordinateCopy_mul_onesRow_apply`, `ChargedInputData.fusedWire_cup_coordinateCup`), the
adjoint of the coordinate cap `1 COPYᵀ` (`ChargedInputData.fusedWire_cup_coordinateCap`). These are the record cups of
`cupChainWire_dualCoev` and `cupChainWire_adj_dualEv` at the two shores.
-/

noncomputable section
set_option autoImplicit false

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

namespace SymPlGH.Evaluation.Odd.Record

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.ChargedInputData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

end SymPlGH.Evaluation.Odd.Record.ChargedInputData
