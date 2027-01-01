module

public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Even.Direct.Even.EvenRootPlacement
public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs
public import SymPlGH.Problem.Local.LocalPeriodRawType
public import SymPlGH.Problem.Native.NativeReferenceCoefficientExtension

/-!
# The actual elements of the route datum

Lemma 14.24 (of the regular frame, its projection imposed once at the exterior, Lemma 13.28) and Section 13.

The actual elements of the regular range of the route datum are those of the codes of the local family placed on the
local palette with extended coefficients (`ExchangeFamily.localPlacement`): the compressions of the member frame states
of their frame cable (`frameActuals`). The identities, COPY products and crossings of the codes are members at these
placements (`PortPlacement.wordChart_wire`, `ExchangeFamily.localMul_mem`, `ExchangeFamily.localCross_mem`), and so are
their units once they are placed on the residue palette (`ExchangeFamily.localUnit_mem`); the palette has finitely many
rays at every word (`localExt_rays_finite`), and the charts of the codes are algebraic (`localChart_algebraic`).

* `routeActuals`: the actual elements of the route datum.
* `routeActuals_act`: they are the actual elements of the placement of the codes, so the actual elements of the datum
  built from them are those of the code placement (`ActualsOfPlacement` holds by definition).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

/-- **The local palette with extended coefficients has finitely many rays at every word**: its rays lie in those of the
residue palette, when the entries of the block are roots of unity of the period, and extending the coefficients keeps
finitely many rays. -/
theorem localExt_rays_finite {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (per : ℕ)
    (periodic : ∀ x y, P.block x y ^ per = 1) {Ex : ExactFieldPresentation} (lift : P.field.K →+* Ex.K)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays R word).Finite) {m : ℕ} (w : Fin m → Bool) :
    (ResidueBoundaryGadget.rays (localExt R per lift) w).Finite :=
  ResidueBoundaryGadget.finite_rays_coefficientExtend lift
    ((finite m w).subset (ResidueBoundaryGadget.phaseLoosened_rays_subset R per w periodic))

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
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
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (per : ℕ) (periodic : ∀ x y, D.presentation.block x y ^ per = 1) {Ex : ExactFieldPresentation}
  (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **The actual elements of the route datum** (for Lemma 14.32): the compressions of the member frame states of
the frame cable of the local codes, placed on the local palette with extended coefficients, when the unit of every code
is placed on the residue palette. -/
def routeActuals {n : ℕ} (sort : Fin (n + 2) → LocalCode (ClassVariant D DL DR C)) {k : ℕ}
    (Rs : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).SlotResolution sort k)
    (algι : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
    (codeUnit : ∀ s, unitColumn ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).X s) ∈
      D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0)
        ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).word s) 0 0 (emptyChart q)
        ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart s)) :
    RangeActuals Rs :=
  frameActuals Rs
    (fun s => (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s).word)
    (fun s => (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s).wordChart)
    (fun s => (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s).wordChart_iso)
    (fun s => (ExchangeFamily.localPlacement (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s).wordChart_wire)
    (fun s => ExchangeFamily.localMul_mem (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift M edge left right conjK keep s)
    (fun s t => ExchangeFamily.localCross_mem (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s t)
    (fun s => ExchangeFamily.localUnit_mem (variantFamily D DL DR C ex opposite fixes probes
      (V := ClassVariant D DL DR C)) per lift keepLift s (codeUnit s))
    (localExt_rays_finite per periodic lift finite _)
    (fun s _ x => localChart_algebraic D DL DR C ex opposite fixes probes s _ x)
    algι

end SymPlGH.Record.Direct
