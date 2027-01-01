module

public import SymPlGH.Problem.SavedHostMeasuredFactorRow
public import SymPlGH.Problem.SavedHostBoundaryNames
public import SymPlGH.Problem.SavedHostMeasuredTree
public import SymPlGH.Problem.PlaneOrientation
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredRetainedRoom

/-!
# Retain a whole measured saved host across another site's replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.TwoSorted.NativeSeamPlacement

namespace RetainedFactors

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {selected : Set S}

end RetainedFactors

namespace RetainedMeasuredFactors

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z U Y : Type} {Port : S → Type} {Other : T → Type} {Last : U → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {C : NativeSeamPlacement R Last Y} {selected : Set S} {next : Set T}
  (read : RetainedMeasuredFactors A B selected) (later : RetainedFactors B C next)

/-- Every retained factor uses its original room. -/
def ReadsRooms : Prop :=
  ∀ (s : {site : S // site ∉ selected}) {a : ℕ} {word : Fin a → Bool}
    {G : ResidueBoundaryGadget R word} (F : A.MeasuredFactor s.val G),
    (read.factor s F).room = F.room

end RetainedMeasuredFactors

namespace LocatedFactor

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {selected : Set S} {word : Fin n → Bool} {G : ResidueBoundaryGadget R word}

/-- A located factor outside the selected sites, transported to the retained placement. -/
def transport (tile : A.LocatedFactor G) (read : RetainedMeasuredFactors A B selected)
    (outside : tile.site ∉ selected) : B.LocatedFactor G :=
  ⟨read.site ⟨tile.site,outside⟩,read.factor ⟨tile.site,outside⟩ tile.measured⟩

end LocatedFactor
end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeSeamPlacement
open Set PlanarHom MultiGraph
open scoped Classical

variable {q period phasePeriod n : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  (chart : C.OriginalHostPacketChart L)
  {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  (directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large))
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1))

namespace MeasuredSavedHost

variable {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement D.residuePalette Port W} {B : NativeSeamPlacement D.residuePalette Other Z}
  {tree : SavedHostTree}
  {enter : Fin (paidIntervalWidth directory fringe tree) → W × Bool}
  {exit : Fin 2 → W × Bool} {used selected : Set S}

section WordDirectory

variable {m : ℕ} {newTape : WordDag ℕ m} {newPorts : ℕ → PortRow D.residuePalette}
  (next : ℕ → NativeArchivedHostStrip newTape newPorts (C.source L) (nativeSourceOne C.large))

private abbrev wordWidth (read : PaidIntervalRead chart) := read.1.val.arity

variable (bound : ℕ) (same : ∀ j < bound, (next j).sourceOneSegment = (directory j).sourceOneSegment)

end WordDirectory

end MeasuredSavedHost
end SymPlGH.Record.SavedHostTree
