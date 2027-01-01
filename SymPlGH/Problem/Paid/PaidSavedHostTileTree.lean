module

public import SymPlGH.Problem.NativeSeam.NativeSeamTileDisks
public import SymPlGH.Problem.Projected.ProjectedHostPlacedLinks
public import SymPlGH.Problem.SavedHostMeasuredTree
public import SymPlGH.Problem.Body.BodySpanningForest
public import SymPlGH.Source.Checkerboard.CheckerboardCornerForest
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected

/-!
# The actual tile support of an occupied paid host interval
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set SymPlGH.Source
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} (A : NativeSeamPlacement R Port W)

/-- Every pin of a located factor ends at the factor's site. -/
theorem LocatedFactor.owner_atPin {n : ℕ} {word : Fin n → Bool} {G : ResidueBoundaryGadget R word}
    (F : A.LocatedFactor G) (i : Fin n) : (A.ends.symm (F.atPin i)).1 = F.site :=
  congrArg Sigma.fst (A.ends.symm_apply_apply ⟨F.site,F.measured.order i⟩)

/-- Keep the selected tile owners and the connectors whose two ends
belong to them. -/
def internalTileSubgraph (chosen : Set S) : SelectedSubgraph A.tileConnectorGraph where
  vertices := chosen
  edges := A.internalWires chosen
  source_mem := fun _ inside => inside false
  target_mem := fun _ inside => inside true

/-- Two opposite ends of one retained connector link their actual
tile owners inside the selected set. -/
theorem internalTileSubgraph_across {chosen : Set S} {p r : W × Bool}
    (mate : r = (p.1,!p.2)) (first : (A.ends.symm p).1 ∈ chosen)
    (last : (A.ends.symm r).1 ∈ chosen) :
    (A.internalTileSubgraph chosen).Reachable (A.ends.symm p).1 (A.ends.symm r).1 := by
  subst r
  obtain ⟨w,b⟩ := p
  cases b
  · exact .forward w (fun side => Bool.rec first last side)
  · exact .backward w (fun side => Bool.rec last first side)

end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.TwoSorted.NativeSeamPlacement.HostSocketLink

open PlanarHom MultiGraph Set
open SymPlGH.Source SymPlGH.Source.MapCode
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}

local notation "G" => A.tileConnectorGraph

end SymPlGH.TwoSorted.NativeSeamPlacement.HostSocketLink

namespace SymPlGH.Record.SavedHostTree.MeasuredSavedHost

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeSeamPlacement PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Set
open scoped Classical

variable {q period phasePeriod n : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {chart : C.OriginalHostPacketChart L}
  {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  {directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large)}
  {fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1)}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement D.residuePalette Port W}
  {tree : SavedHostTree} {inputs : Fin (paidIntervalWidth directory fringe tree) → W × Bool}
  {outputs : Fin 2 → W × Bool} {sites : Set S}

end SymPlGH.Record.SavedHostTree.MeasuredSavedHost
