module

public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.Initial.InitialLeftMixedPiece
public import SymPlGH.Problem.Initial.InitialLeftNumberedCaps
public import SymPlGH.Problem.Entrance.EntranceOriginalVertexPorts
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord
public import SymPlGH.Problem.Initial.InitialMixedSourceCutRead
public import SymPlGH.Problem.Original.OriginalMixedOutletCurrents

/-!
# Place the actual paid left graph at the original measured cap

Each old encoded lane uses the common signed ribbon of that
arm. The two adjacent physical hosts keep their original
single-lane rails and measured sockets.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical BigOperators
open PlanarCounting.Statement (toPlanarHomGraph)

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
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "node" => (Sum.inl (site))
local notation "plate" => (Sum.inl (node))
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase M.large divides
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2)
  (mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl))
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (base) m j
local notation "enc[" j "]" => (roster).encoding (.inl tag[j])
local notation "caps" => initialLeftSiteNumberedCaps D x v
local notation "old" => initialLeftMixedOrderedPiece ML MR DL DR M C divides twoPower x v F
local notation "Ports" => InitialLeftMixedPort ML MR DL DR M C divides twoPower x v
local notation "blockWidth" => fun j : Fin m => (enc[j]).arity+2

private theorem near_width (j : Fin m) : (Width) ((caps) (j,0)).val.1 = (enc[j]).arity := by
  rw [initialLeftSiteNumberedCaps_signed]
  exact congrArg (fun k => ((roster).encoding k).arity)
    (initialMixedSourceSlot_left MR DR M C divides twoPower x v j)

private theorem host_width (j : Fin m) (i : Fin 2) : (Width) ((caps) (j,i.succ)).val.1 = 1 := by
  rw [initialLeftSiteNumberedCaps_host]
  rfl

set_option maxHeartbeats 1050000 in
theorem InitialLeftMixedAtlas.fits (j : Fin m) : (blockWidth) j = ∑ t, (Width) ((caps) (j,t)).val.1 := by
  rw [Fin.sum_univ_three]
  change (enc[j]).arity+2 = (Width) ((caps) (j,0)).val.1 +
    (Width) ((caps) (j,(0 : Fin 2).succ)).val.1 + (Width) ((caps) (j,(1 : Fin 2).succ)).val.1
  rw [near_width ML MR DL DR M C divides twoPower x v,host_width,host_width]
open InitialLeftMixedAtlas

private theorem printed (i : Fin (old).width) : (finSigmaFinEquiv ((old).order i)).val = i.val := by
  have rank (p : Ports) : ((old).order.symm p).val = (finSigmaFinEquiv p).val := rfl
  exact (rank ((old).order i)).symm.trans (congrArg Fin.val ((old).order.symm_apply_apply i))

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "Port" => EntranceSitePort (G) (Width) (plate)
local notation "piece[" names "]" => namedOriginalVertexPiece (width := (Width)) (v := (node))
  (local_width := (blockWidth)) (old) names

local notation "marks" => initialLeftMixedPortMark ML MR DL DR M C divides twoPower x v

attribute [local irreducible] initialLeftMixedOrderedPiece initialLeftMixedBody initialMixedSourceSlot
  initialMixedSourceRoster initialLeftMixedPortMark

local notation "edge[" j "]" => initialLeftSiteSignedRail D x v j
local notation "host[" j "," i "]" => initialLeftSitePhysicalHost D x v j i
local notation "cut[" j "]" => initialMixedLeftCutRead ML MR DL DR M C divides twoPower x v j

omit [Nonempty (Fin q)] in
private theorem exact_lane {laneWidth : Wire × Bool → ℕ} {a b : Wire × Bool} (name : a = b)
    {n : ℕ} (aWidth : laneWidth a = n) (bWidth : laneWidth b = n) (i : Fin n) :
    (⟨a,Fin.cast aWidth.symm i⟩ : EntranceFineLane laneWidth) = ⟨b,Fin.cast bWidth.symm i⟩ := by
  subst b
  rfl

/-- If the names place every cap port at its cap address, the `i`-th arm port of block `j` is named
    port `i` of the left rail of `edge[j]`. -/
theorem armAddress (names : Ports ≃ Port)
    (placed : ∀ (j : Fin m) (k : Fin 3) (i : Fin ((Width) ((caps) (j,k)).val.1)),
      let p : Ports := ⟨j,Fin.cast (fits ML MR DL DR M C divides twoPower x v j).symm (finSigmaFinEquiv ⟨k,i⟩)⟩
      (names p).val = ⟨((caps) (j,k)).val.1,i⟩) (j : Fin m) (i : Fin (enc[j]).arity) :
    (names ⟨j,Fin.castAdd 2 i⟩).val = ⟨(.inl edge[j],false),Fin.cast (cut[j]).width.symm i⟩ := by
  let k : Fin ((Width) ((caps) (j,0)).val.1) := Fin.cast (near_width ML MR DL DR M C divides twoPower x v j).symm i
  have position : Fin.cast (fits ML MR DL DR M C divides twoPower x v j).symm
      (finSigmaFinEquiv ⟨(0 : Fin 3),k⟩) = Fin.castAdd 2 i := by
    apply Fin.ext
    simp only [Fin.val_cast,finSigmaFinEquiv_apply,Fin.val_castAdd,Fin.val_zero,Finset.sum_of_isEmpty,zero_add,k]
  have named := placed j 0 k
  dsimp only at named
  rw [position] at named
  exact named.trans (exact_lane x (initialLeftSiteNumberedCaps_signed D x v j)
    (near_width ML MR DL DR M C divides twoPower x v j) (cut[j]).width i)

local notation "signedWidths" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "read[" e "]" => (roster).encoding ((slot) e)
local notation "hostCharge" => fun (h : PublicBlackDart graph × Fin 2) =>
  if h.2 = 0 then (1 : D.residuePalette.PortCurrent) else -1

variable (target : MixedEntranceRail (H := PublicBlackDart x.val.val.val.val.graph × Fin 2)
  (mixedSignedComparisonWidths (initialMixedSourceRoster ML MR DL DR M C divides)
    (initialMixedSourceSlot MR DR M C divides twoPower x) (initialMixedSourceSlot MR DR M C divides twoPower x)
        (fun _ => rfl)) → Bool)

local notation "role" => target ∘ mixedEntranceSeam (G) (signedWidths) (.inl (node))

end SymPlGH.Record
