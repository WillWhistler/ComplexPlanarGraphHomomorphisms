module

public import SymPlGH.Problem.Initial.InitialSharedSignedSquareWidths
public import SymPlGH.Problem.Initial.InitialNativeRailEnds

/-!
# Read the original paid square at both common target arms

The two exact occupied reads determine the marked incoming
currents and the paid table in the original shared atlas.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope FramedProductData
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Bridge.RotationWheel
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (e : PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.success)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "enc[" key "]" => (roster).encoding key
local notation "cut[" e "]" => (roster).encoding ((slot) e)
local notation "v" => Sum.inr (Sum.inl e)
local notation "site" => Sum.inl (v)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)
local notation "Port" => EntranceSitePort (G) (Width) (site)
local notation "Kind" => RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (target : MixedEntranceRail (H := PublicBlackDart x.val.val.val.val.graph × Fin 2)
    (mixedSignedComparisonWidths (initialMixedSourceRoster ML MR DL DR M C divides)
      (initialMixedSourceSlot MR DR M C divides twoPower x)
      (initialMixedSourceSlot MR DR M C divides twoPower x) (fun _ => rfl)) → Bool)

local notation "side" => target ∘ mixedEntranceSeam (G) (W) (site)

private def targetPort (b : Bool) (i : Fin (cut[(e,b)]).arity) : Port :=
  ⟨⟨(.inl (e,b),true),i⟩, checkerboardNativeSignedRail_dst graph (run).success (run).seed (e,b)⟩

omit twoPower x e measured A target in
private theorem chartRead {t u : Kind} (same : t = u) (i : Fin (enc[u]).arity) :
    let h := congrArg (fun y => ((roster).encoding y).arity) same
    ((enc[t]).word (Fin.cast h.symm i),(enc[t]).currents (Fin.cast h.symm i)) =
      ((enc[u]).word i,(enc[u]).currents i) := by
  subst u
  rfl

local notation "port[" b "," i "]" => targetPort ML MR DL DR M C divides twoPower x e b i
local notation "lengthEq" eq => congrArg (fun y => ((roster).encoding y).arity) eq
private def squarePlaced (l r : RightCarryLabel period phasePeriod) (p : l.power.val = 1) (q : r.power.val = 1) :=
  (initialSharedSignedSquare ML MR DL DR M C divides l r p q).placed

local notation "paid[" l "," r "," p "," q "]" => squarePlaced ML MR DL DR M C divides l r p q

end SymPlGH.Record
