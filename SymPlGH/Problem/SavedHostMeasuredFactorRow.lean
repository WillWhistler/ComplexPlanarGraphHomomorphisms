module

public import SymPlGH.Problem.SavedHostMeasuredTree

/-!
# Read the measured factor row through the actual host product seams
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeSeamPlacement
open Set

section Links

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}

local notation "Pin" => W × Bool

/-- Host socket links between two pins that avoid the sites outside `used`. -/
abbrev Within (A : NativeSeamPlacement R Port W) (used : Set S) (first last : Pin) :=
  {link : A.HostSocketLink first last // link.Avoids usedᶜ}

/-- The concatenation of two links within the used sites. -/
def Within.join {used : Set S} {first middle last : Pin} :
    Within A used first middle → Within A used middle last → Within A used first last :=
  fun l r => ⟨.join l.val r.val,⟨l.property,r.property⟩⟩

/-- A link that stays in a set of sites stays in every larger set. -/
theorem within_mono {used next : Set S} (sub : used ⊆ next)
    {first last : Pin} {link : A.HostSocketLink first last} (safe : link.Avoids usedᶜ) :
    link.Avoids nextᶜ := by
  induction link with
  | tile site _ _ => exact fun off => safe (fun on => off (sub on))
  | connector wire _ => exact fun b off => safe b (fun on => off (sub on))
  | join l r lh rh => exact ⟨lh safe.1,rh safe.2⟩

/-- The link through a located factor between two of its pins. -/
def Within.tile {used : Set S} {m : ℕ} {word : Fin m → Bool}
    {G : ResidueBoundaryGadget R word} (tile : A.LocatedFactor G) (site : tile.site ∈ used) (i j : Fin m) :
    Within A used (tile.atPin i) (tile.atPin j) :=
  ⟨.tile tile.site (tile.measured.order i) (tile.measured.order j),fun off => off site⟩

/-- The two links across a connector between its near and far pins. -/
def Within.connector {used : Set S} (near far : Pin) (read : near = (far.1,!far.2))
    (atNear : (A.ends.symm near).1 ∈ used) (atFar : (A.ends.symm far).1 ∈ used) :
    Within A used near far × Within A used far near := by
  subst near
  rcases far with ⟨wire,side⟩
  have safe : ∀ b, (A.ends.symm (wire,b)).1 ∉ usedᶜ := by
    intro b
    cases side <;> cases b
    · exact fun off => off atFar
    · exact fun off => off atNear
    · exact fun off => off atNear
    · exact fun off => off atFar
  cases side <;> exact ⟨⟨.connector wire _,safe⟩,⟨.connector wire _,safe⟩⟩

/-- A list of factor mouths between the two enclosing matrix pins.
Each link lies within the occupied product tree, and the empty
chain retains the path through any vacant unit tiles. -/
inductive HostFactorChain (A : NativeSeamPlacement R Port W) (used : Set S) :
    Pin → List (Pin × Pin) → Pin → Type
  | nil {first last : Pin} (edge : Within A used first last) : HostFactorChain A used first [] last
  | cons {first last : Pin} (pins : Pin × Pin) {rest : List (Pin × Pin)}
      (edge : Within A used first pins.1) (restEdges : HostFactorChain A used pins.2 rest last) :
      HostFactorChain A used first (pins :: rest) last

namespace HostFactorChain

variable {used next : Set S} {a b c : W × Bool} {xs ys : List ((W × Bool) × (W × Bool))}

/-- A factor chain within the used sites is within any larger set. -/
def mono (row : HostFactorChain A used a xs b) (sub : used ⊆ next) : HostFactorChain A next a xs b := by
  induction row with
  | nil edge => exact .nil ⟨edge.val,within_mono sub edge.property⟩
  | cons pins edge _ ih => exact .cons pins ⟨edge.val,within_mono sub edge.property⟩ ih

/-- A factor chain with a link prepended. -/
def prepend (edge : Within A used a b) (row : HostFactorChain A used b ys c) :
    HostFactorChain A used a ys c :=
  match row with
  | .nil last => .nil (edge.join last)
  | .cons pins first rest => .cons pins (edge.join first) rest

/-- The concatenation of two factor chains. -/
def append (left : HostFactorChain A used a xs b) (right : HostFactorChain A used b ys c) :
    HostFactorChain A used a (xs ++ ys) c := by
  induction left with
  | nil edge => exact right.prepend edge
  | cons pins edge _ ih => exact .cons pins edge (ih right)

/-- The link from the start of a factor chain to its first factor. -/
def atFirst (row : HostFactorChain A used a xs b) (i : Fin xs.length) (first : i.val = 0) :
    Within A used a (xs.get i).1 := by
  cases row with
  | nil _ => exact i.elim0
  | cons pins edge _ =>
    have h : i = 0 := Fin.ext first
    subst i
    exact edge

/-- The link from the last factor of a chain to its end. -/
def atLast (row : HostFactorChain A used a xs b) (i : Fin xs.length) (last : i.val+1 = xs.length) :
    Within A used (xs.get i).2 b := by
  induction row with
  | nil _ => exact i.elim0
  | cons pins edge rest ih =>
    revert last
    refine Fin.cases (fun last => ?_) (fun j last => ?_) i
    · cases rest with
      | nil close => exact close
      | cons _ _ _ => simp at last
    · exact ih j (Nat.add_right_cancel last)

/-- The link from a factor of a chain to the next factor. -/
def atNext (row : HostFactorChain A used a xs b) (i : Fin xs.length) (more : i.val+1 < xs.length) :
    Within A used (xs.get i).2 (xs.get ⟨i.val+1,more⟩).1 := by
  induction row with
  | nil _ => exact i.elim0
  | cons pins edge rest ih =>
    revert more
    refine Fin.cases (fun more => ?_) (fun j more => ?_) i
    · cases rest with
      | nil _ => simp at more
      | cons nextPins nextEdge _ => exact nextEdge
    · exact ih j (Nat.lt_of_succ_lt_succ more)

/-- An empty factor chain is a single link. -/
def atEmpty (row : HostFactorChain A used a xs b) (empty : xs = []) : Within A used a b := by
  subst xs
  cases row with
  | nil edge => exact edge

end HostFactorChain

/-- The placed factor row and the two actual walks to the root
matrix pins. The placements of the intermediate product tiles
certify that all these walks stay in the opened host. -/
structure PlacedSavedHostRow (A : NativeSeamPlacement R Port W)
    (factors : List ProjectedHostTree) (exit : Fin 2 → W × Bool) (used : Set S) where
  row : PlacedHostFactorRow A factors
  first : ∀ i, i.val = 0 → {p : A.HostSocketLink (exit 0) (row.sockets i).1 // p.Avoids usedᶜ}
  last : ∀ i, i.val+1 = factors.length → {p : A.HostSocketLink (row.sockets i).2 (exit 1) // p.Avoids usedᶜ}
  empty : factors = [] → {p : A.HostSocketLink (exit 0) (exit 1) // p.Avoids usedᶜ}
  within : ∀ i next, (row.link i next).Avoids usedᶜ

end Links

namespace MeasuredSavedHost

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
  {tree : SavedHostTree} {enter : Fin (paidIntervalWidth directory fringe tree) → W × Bool}
  {exit : Fin 2 → W × Bool} {used : Set S}

local notation "Width[" t "]" => paidIntervalWidth directory fringe t

local notation "Occupied" => Σ t : SavedHostTree, A.LocatedFactor (paidInterval chart directory fringe t).placed.gadget

local notation "RowOf[" t "]" =>
  occupiedProjectedHostFactors (projectedHostFactors (SavedHostTree.withProjectorMarks t))

end MeasuredSavedHost
end SymPlGH.Record.SavedHostTree
