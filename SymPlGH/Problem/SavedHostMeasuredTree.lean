module

public import SymPlGH.Problem.Paid.PaidSavedHostInterval
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds
public import SymPlGH.Problem.Projected.ProjectedHostPlacedLinks
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredHostProductBand

/-!
# The actual tiles and binary seams of a paid saved host
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {n : ℕ} {word : Fin n → Bool} {selected : Set S}

/-- A numbered gadget at its one measured site. -/
structure LocatedFactor (A : NativeSeamPlacement R Port W) (G : ResidueBoundaryGadget R word) where
  site : S
  measured : A.MeasuredFactor site G

namespace LocatedFactor

variable {G : ResidueBoundaryGadget R word} (F : A.LocatedFactor G)

/-- The wire end of the `i`-th pin of a located factor. -/
def atPin (i : Fin n) : W × Bool := A.ends ⟨F.site,F.measured.order i⟩

/-- A located factor outside the selected sites, carried to the retained placement. -/
def retain (keep : RetainedFactors A B selected) (live : F.site ∉ selected) : B.LocatedFactor G :=
  ⟨keep.site ⟨F.site,live⟩,keep.factor ⟨F.site,live⟩ F.measured⟩

/-- Retaining a factor renames each pin by the kept end name. -/
theorem retain_atPin (keep : RetainedFactors A B selected) (reads : keep.ReadsEnds)
    (live : F.site ∉ selected) (i : Fin n) :
    (F.retain keep live).atPin i = keep.endName (F.atPin i) :=
  reads ⟨F.site,live⟩ F.measured i

end LocatedFactor

namespace RetainedFactors

/-- The identity retention of a placement. -/
def identity (A : NativeSeamPlacement R Port W) (selected : Set S) :
    RetainedFactors A A selected where
  wire := Function.Embedding.refl _
  site := ⟨Subtype.val,Subtype.val_injective⟩
  shore _ := rfl
  curve _ := rfl
  factor _ {_} {_} {_} measured := measured

variable (read : RetainedFactors A B selected)

end RetainedFactors
end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeSeamPlacement
open Set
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

/-- The number of input pins of the actual saved paid interval. -/
abbrev paidIntervalWidth (tree : SavedHostTree) : ℕ :=
  (tree.nativePassageWord L V directory (fun f => (fringe f).entry.sourceOneSegment)).val.arity

include chart in
/-- The paid interval width of a binary node is the sum of the widths of its children. -/
theorem paidIntervalWidth_binary (tag : Unit) (hints : List Unit) (first last : SavedHostTree) :
    paidIntervalWidth directory fringe (.binary tag hints first last) =
      paidIntervalWidth directory fringe first + paidIntervalWidth directory fringe last := by
  have count := congrArg List.length (paidInterval_binary_numbered chart directory fringe tag hints first last).2
  simp only [List.length_ofFn] at count
  exact Nat.add_right_cancel count

variable {S W : Type} {Port : S → Type} (A : NativeSeamPlacement D.residuePalette Port W)

local notation "Width[" t "]" => paidIntervalWidth directory fringe t
local notation "Paid[" t "]" => (paidInterval chart directory fringe t).placed.gadget
local notation "Product" => (originalHostPaidProduct chart).placed.gadget
local notation "E" => W × Bool

include chart in
/-- The original input list of a binary node is the ordered sum of
the two children's input lists. -/
def appendPlacedInputs (tag : Unit) (hints : List Unit) (first last : SavedHostTree)
    (l : Fin Width[first] → E) (r : Fin Width[last] → E) :
    Fin Width[.binary tag hints first last] → E :=
  fun i => Fin.addCases l r (Fin.cast (paidIntervalWidth_binary chart directory fringe tag hints first last) i)

set_option maxRecDepth 2600 in
/-- The measured tree uses a whole tile at a leaf or unary strip.
At a binary node it stores the retained product and all four directed
connections to its actual child outlets. -/
inductive MeasuredSavedHost : (tree : SavedHostTree) → (Fin Width[tree] → E) → (Fin 2 → E) → Set S → Type
  | leaf (name : Option ArchivedHostFringe) (hints : List Unit)
      (tile : A.LocatedFactor Paid[.leaf name hints]) :
      MeasuredSavedHost (.leaf name hints)
        (fun i => tile.atPin (Fin.castAdd 2 i.rev)) (fun i => tile.atPin (Fin.natAdd Width[.leaf name hints] i))
            {tile.site}
  | unary (address : ℕ) (hints : List Unit) (child : SavedHostTree)
      (tile : A.LocatedFactor Paid[.unary address hints child]) :
      MeasuredSavedHost (.unary address hints child)
        (fun i => tile.atPin (Fin.castAdd 2 i.rev))
        (fun i => tile.atPin (Fin.natAdd Width[.unary address hints child] i)) {tile.site}
  | binary (tag : Unit) (hints : List Unit) {first last : SavedHostTree}
      {inL : Fin Width[first] → E} {inR : Fin Width[last] → E} {outL outR : Fin 2 → E} {usedL usedR : Set S}
      (l : MeasuredSavedHost first inL outL usedL) (r : MeasuredSavedHost last inR outR usedR)
      (product : A.LocatedFactor Product)
      (apart : Disjoint usedL usedR) (fresh : product.site ∉ usedL ∪ usedR)
      (joins : ∀ i : Fin 2,
        let p := product.atPin (Fin.castAdd 2 (Fin.castAdd 2 i).rev)
        let t := product.atPin (Fin.castAdd 2 (Fin.natAdd 2 i).rev)
        outL i = (p.1,!p.2) ∧ outR i = (t.1,!t.2)) :
      MeasuredSavedHost (.binary tag hints first last)
        (appendPlacedInputs chart directory fringe tag hints first last inL inR)
        (fun i => product.atPin (Fin.natAdd 4 i)) (insert product.site (usedL ∪ usedR))

namespace MeasuredSavedHost

variable {chart directory fringe A} {tree : SavedHostTree}
  {enter : Fin (paidIntervalWidth directory fringe tree) → W × Bool} {exit : Fin 2 → W × Bool} {sites : Set S}

/-- The occupied factor locations in the original product order.
The vacant identity contributes no occupied location. -/
def occupied (body : MeasuredSavedHost chart directory fringe A tree enter exit sites) :
    List (Σ t : SavedHostTree, A.LocatedFactor Paid[t]) :=
  MeasuredSavedHost.rec
    (motive := fun _ _ _ _ _ => List (Σ t : SavedHostTree, A.LocatedFactor Paid[t]))
    (fun name hints tile => match name, tile with
      | none, _ => []
      | some f, F => [⟨.leaf (some f) hints,F⟩])
    (fun address hints child tile => [⟨.unary address hints child,tile⟩])
    (fun _ _ {_ _ _ _ _ _ _ _} _ _ _ _ _ _ left right => left ++ right)
    body

end MeasuredSavedHost
end SymPlGH.Record.SavedHostTree
