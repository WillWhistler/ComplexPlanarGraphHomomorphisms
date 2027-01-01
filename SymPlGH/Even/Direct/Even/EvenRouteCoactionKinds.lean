module

public import SymPlGH.Even.Direct.Even.EvenRouteCoactionReaders
public import SymPlGH.Even.Direct.Even.EvenRouteReaders

/-!
# The coactions of the names of the even datum, by kind

See Lemmas 13.19, 13.23 and 14.37 and Section 14.

For each kind of name of the even datum (`EvenRouteReaders`) the coactions of the readers of its two
orientations are members of the local palette with extended coefficients, at the placement of the code
(`ExchangeFamily.localPlacement`) and at the placement of the name moved to the letter coordinates
(`PortPlacement.conj`) or its genuine mate: the hypothesis of `EvenDatumCore.memCoaction_of_names`.

* A physical rail (`railNameCarriers`), on one port of its shore with the pin chart of its colours
  (`railPinPlacement`, `railPinLocalPlacement`): the forward reader is the point reader of the probe
  passage at a point `p`, whose coaction is the adjoint of the passage after the state `e_p`
  (`railReader_coactionPorts`, on the residue palette, where the mirror gives the adjoint); the mate is
  read by the constant reader at `p`, whose coaction is `e_p` beside the identity
  (`railName_coactionMem`). The state `e_p` of the point is a member at the chart of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace ExchangeFamily

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {σ : Type} [Fintype σ] [DecidableEq σ]
  (E : ExchangeFamily R σ)

/-- **The placement of a code on the residue palette** (Lemma 14.24): its word with the currents `0`, its
isometric chart, its placed identity. -/
def residuePlacement (s : σ) : PortPlacement R (E.X s) :=
  PortPlacement.ofWire (E.len s) (E.word s) 0 (E.chart s) (E.isometry s) (E.wire s)

end ExchangeFamily

section Rail

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s)
    (E.chart s))
  {Ex : ExactFieldPresentation} (period : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

include control in
/-- **The placed identity of a strand on one port** (Theorem 14.1): the wire of the encoder control. -/
theorem railPin_wire : (1 : Matrix I I ℂ) ∈ D.residuePalette.currentCodeMapBank (fun _ : Fin 1 => side)
    (fun _ : Fin 1 => side) 0 0 (physicalPinChart (singleHostNumbering colour))
    (physicalPinChart (singleHostNumbering colour)) :=
  ⟨control.wire, control.wireScale, control.wireScale.ne_zero, by
    rw [MarkedCheckerboardWrapper.table_map_encoderControlWire control, Matrix.mul_one]⟩

/-- **A strand on one port of its shore** (Lemma 14.37), on the residue palette: the current `0` and the
pin chart of its colours. -/
def railPinPlacement : PortPlacement D.residuePalette I :=
  PortPlacement.ofWire 1 (fun _ => side) 0 (physicalPinChart (singleHostNumbering colour))
    (physicalPinChart_isometry _) (railPin_wire D control)

/-- **A strand on one port of its shore**, on the local palette with extended coefficients. -/
def railPinLocalPlacement : PortPlacement (localExt D.residuePalette period lift) I :=
  PortPlacement.ofWire 1 (fun _ => side) 0 (physicalPinChart (singleHostNumbering colour))
    (physicalPinChart_isometry _) (currentCodeMapBank_toLocal period lift keepLift (railPin_wire D control))

/-- **The passage of a code through a strand is a member** (Lemma 14.24): the placed probe passage, at the
pin chart of the strand. -/
theorem railCarrier_pass_mem (s : σ) :
    (railCarrier D E M edge left right conjK keep finite control U).pass s ∈
      D.residuePalette.currentCodeMapBank (Fin.append (E.word s) (fun _ : Fin 1 => side))
        (Fin.append (fun _ : Fin 1 => side) (E.word s)) (Fin.append 0 0) (Fin.append 0 0)
        (orderedProductChart (E.chart s) (physicalPinChart (singleHostNumbering colour)))
        (orderedProductChart (physicalPinChart (singleHostNumbering colour)) (E.chart s)) := by
  rw [append_zero_currents, append_zero_currents]
  exact ⟨(U s).placement, (U s).placementScale, (U s).placementLive, (U s).placementRead⟩

/-- **The coaction of the point reader of a strand is a member** (Lemmas 13.19 and 13.23) on the residue
palette, when the state of the point is. -/
theorem railReader_coactionPorts (s : σ) (p : E.X s)
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s p)
    (point : codePointColumn p ∈ D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (E.word s) 0 0
      (emptyChart q) (E.chart s)) :
    CoactionPorts (ExchangeFamily.residuePlacement E s) (railPinPlacement D control)
      (railReader D E M edge left right conjK keep finite control U s p flips).proj :=
  coactionPorts_pointReader (fun h => D.residuePalette.currentCodeMapBank_adjoint M edge left right conjK keep h)
    (railCarrier D E M edge left right conjK keep finite control U) s p flips _ _
    (railCarrier_pass_mem D E M edge left right conjK keep finite control U s) point

/-- **The coactions of the two orientations of a rail are members** (Lemmas 13.19, 13.23 and 14.37) of
the local palette with extended coefficients: the point reader at the strand moved to the letter
coordinates, the constant reader at its genuine mate. -/
theorem railName_coactionMem (s : σ) (p : E.X s)
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s p)
    (point : codePointColumn p ∈ D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (E.word s) 0 0
      (emptyChart q) (E.chart s))
    {n : ℕ} (V : Matrix (Fin n) I ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement E period lift keepLift s)
      (cond o ((railPinLocalPlacement D control period lift keepLift).conj V iso coiso).mate
        ((railPinLocalPlacement D control period lift keepLift).conj V iso coiso))
      ((railNameCarriers D E M edge left right conjK keep finite control U s p flips V iso coiso).reader o).proj := by
  have hc : (ExchangeFamily.localPlacement E period lift keepLift s).current =
      D.residuePalette.loosenCurrent period ∘ (0 : Fin (E.len s) → D.residuePalette.PortCurrent) := by
    funext i
    exact (D.residuePalette.loosenCurrent_zero period).symm
  have hl : (railPinLocalPlacement D control period lift keepLift).current =
      D.residuePalette.loosenCurrent period ∘ (0 : Fin 1 → D.residuePalette.PortCurrent) := by
    funext i
    exact (D.residuePalette.loosenCurrent_zero period).symm
  have forward := coactionMem_localExt period lift keepLift (ExchangeFamily.localPlacement E period lift keepLift s)
    (railPinLocalPlacement D control period lift keepLift) _ _ hc hl
    (railReader_coactionPorts D E M edge left right conjK keep finite control U s p flips point)
  have mate := (coactionPorts_constReader (ExchangeFamily.localPlacement E period lift keepLift s)
    (railPinLocalPlacement D control period lift keepLift).mate p
    (currentCodeMapBank_toLocal period lift keepLift point)).mem
  unfold railNameCarriers
  exact NameCarriers.ofCarrier_coactionMem (railCarrier D E M edge left right conjK keep finite control U) V iso
    coiso s (railReader D E M edge left right conjK keep finite control U s p flips)
    ((CodeFamily.Carrier.mate (railCarrier D E M edge left right conjK keep finite control U)).constReader s p
      flips) False False _ _ _ _
    (ExchangeFamily.localPlacement E period lift keepLift s) (railPinLocalPlacement D control period lift keepLift)
    forward mate o

end Rail

end SymPlGH.Record.Direct
