module

public import SymPlGH.Problem.Native.NativeOrderedCopyRetention
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFork
public import SymPlGH.Source.Checkerboard.CheckerboardCornerForest

/-!
# The exact connector tree of a measured COPY inventory
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open PlanarHom.MultiGraph SymPlGH.Source Relation Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {old next : A.MeasuredCopyInventory side} {wires more : Set W}

local notation "G" => A.tileConnectorGraph
local notation "New" => B.tileConnectorGraph
local notation "Owner" => fun e => (A.ends.symm e).1

/-- The chosen connector names span the entire paid inventory and
contain no cycle. The same names can thicken its ordered contour. -/
structure ConnectorTree (old : A.MeasuredCopyInventory side) (wires : Set W) : Prop where
  forest : NamedEdgeForest (G).src (G).dst wires
  spans : ∀ c ∈ old.region, NamedEdgeConnected (G).src (G).dst wires old.root c

/-- The connector subgraph of a COPY inventory. -/
def connectorSubgraph (old : A.MeasuredCopyInventory side) (wires : Set W)
    (internal : ∀ w ∈ wires, ∀ b, (Owner) (w,b) ∈ old.region) : SelectedSubgraph (G) where
  vertices := old.region
  edges := wires
  source_mem w on := internal w on false
  target_mem w on := internal w on true

/-- In a connector tree, the internal wires connect all owners. -/
theorem ConnectorTree.reachable (tree : old.ConnectorTree wires)
    (internal : ∀ w ∈ wires, ∀ b, (Owner) (w,b) ∈ old.region) (c : S) (live : c ∈ old.region) :
    (old.connectorSubgraph wires internal).Reachable old.root c :=
  ((old.connectorSubgraph wires internal).reachable_iff_namedEdgeConnected old.rootIn).mpr (tree.spans c live)

/-- A single tile has a connector tree. -/
theorem ConnectorTree.single {s : S} (tile : A.MeasuredCopyTile side s) :
    (MeasuredCopyInventory.single tile).ConnectorTree ∅ where
  forest := fun _ absent => absent.elim
  spans c live := by
    change c ∈ ({s} : Finset S) at live
    rw [Finset.mem_singleton.mp live]
    exact .refl _

private theorem join_separated_forest {left right : Finset S} {w : W}
    (first : NamedEdgeForest (G).src (G).dst wires) (last : NamedEdgeForest (G).src (G).dst more)
    (endsLeft : ∀ e ∈ wires, ∀ b, (Owner) (e,b) ∈ left)
    (endsRight : ∀ e ∈ more, ∀ b, (Owner) (e,b) ∈ right)
    (apart : Disjoint left right) (source : (G).src w ∈ left) (target : (G).dst w ∈ right) :
    NamedEdgeForest (G).src (G).dst (insert w (wires ∪ more)) := by
  let part (s : S) := decide (s ∈ right)
  have atLeft (s : S) (used : s ∈ left) : part s = false := by
    exact decide_eq_false (fun other => Finset.disjoint_left.mp apart used other)
  have atRight (s : S) (used : s ∈ right) : part s = true := decide_eq_true used
  exact MapCode.namedEdgeForest_join_separated_sides first last part
    (fun e on => ⟨atLeft _ (endsLeft e on false),atLeft _ (endsLeft e on true)⟩)
    (fun e on => ⟨atRight _ (endsRight e on false),atRight _ (endsRight e on true)⟩)
    (atLeft _ source) (atRight _ target)

/-- Join two disjoint paid trees using the same opposite ends of the
one physical connector already used by the inventory join. -/
theorem ConnectorTree.join (first : old.ConnectorTree wires) (last : next.ConnectorTree more)
    (endsLeft : ∀ e ∈ wires, ∀ b, (Owner) (e,b) ∈ old.region)
    (endsRight : ∀ e ∈ more, ∀ b, (Owner) (e,b) ∈ next.region)
    (apart : Disjoint old.region next.region) {p r : W × Bool} (paired : r = (p.1,!p.2))
    (inLeft : (Owner) p ∈ old.region) (inRight : (Owner) r ∈ next.region) :
    (old.join next p r paired inLeft inRight).ConnectorTree (insert p.1 (wires ∪ more)) := by
  let joined := insert p.1 (wires ∪ more)
  refine ⟨?_,?_⟩
  · subst r
    obtain ⟨w,b⟩ := p
    cases b
    · exact join_separated_forest first.forest last.forest endsLeft endsRight apart inLeft inRight
    · simpa only [Set.union_comm] using
        join_separated_forest last.forest first.forest endsRight endsLeft apart.symm inRight inLeft
  · intro s used
    change s ∈ old.region ∪ next.region at used
    have keepLeft : wires ⊆ joined := fun _ h => Set.mem_insert_of_mem _ (Or.inl h)
    have keepRight : more ⊆ joined := fun _ h => Set.mem_insert_of_mem _ (Or.inr h)
    have across : NamedEdgeConnected (G).src (G).dst joined ((Owner) p) ((Owner) r) := by
      have used : p.1 ∈ joined := Set.mem_insert _ _
      subst r
      obtain ⟨w,b⟩ := p
      cases b
      · exact .rel _ _ ⟨w,used,rfl,rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨w,used,rfl,rfl⟩)
    rcases Finset.mem_union.mp used with here | here
    · exact namedEdgeConnected_mono _ _ keepLeft _ _ (first.spans s here)
    · exact .trans _ ((Owner) p) _ (namedEdgeConnected_mono _ _ keepLeft _ _ (first.spans _ inLeft))
        (.trans _ ((Owner) r) _ across
          (namedEdgeConnected_mono _ _ keepRight _ _
            (.trans _ next.root _ (.symm _ _ (last.spans _ inRight)) (last.spans s here))))

private theorem liftPath {U V : Type} {u : U → U → Prop} {v : V → V → Prop} (read : U → V)
    (steps : ∀ x y, u x y → v (read x) (read y)) :
    ∀ x y, EqvGen u x y → EqvGen v (read x) (read y) := by
  intro x y path
  induction path with
  | rel x y h => exact .rel _ _ (steps x y h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ first last => exact .trans _ _ _ first last

/-- A moved root carries its tree of actual connectors through the
same endpoint embedding used to retain the measured inventory. -/
theorem ConnectorTree.retain (tree : old.ConnectorTree wires)
    (internal : ∀ w ∈ wires, ∀ b, (Owner) (w,b) ∈ old.region)
    {edited : Set S} (keep : RetainedFactors A B edited) (live : ∀ c ∈ old.region, c ∉ edited)
    (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    (old.retainInOriginalRooms keep live ports ends regions).ConnectorTree (keep.wire '' wires) := by
  let moved (c : S) := if here : c ∈ old.region then keep.site ⟨c,live c here⟩
    else keep.site ⟨old.root,live old.root old.rootIn⟩
  let restore (s : T) := if here : s ∈ range keep.site then
    (Classical.choose here : {c : S // c ∉ edited}).val else old.root
  have movedAt (c : S) (here : c ∈ old.region) : moved c = keep.site ⟨c,live c here⟩ :=
    dite_eq_left here
  have restoreAt (c : S) (here : c ∈ old.region) : restore (moved c) = c := by
    rw [movedAt c here]
    let seat : {c : S // c ∉ edited} := ⟨c,live c here⟩
    have on : keep.site seat ∈ range keep.site := ⟨seat,rfl⟩
    change (if h : keep.site seat ∈ range keep.site then (Classical.choose h : {c : S // c ∉ edited}).val
      else old.root) = c
    rw [dite_eq_left on]
    exact congrArg Subtype.val (keep.site.injective (Classical.choose_spec on))
  have movedEnd (w : W) (used : w ∈ wires) (b : Bool) :
      (B.ends.symm (keep.wire w,b)).1 = moved ((Owner) (w,b)) := by
    rw [movedAt _ (internal w used b)]
    exact keep.owner_atEndName ports (w,b) (live _ (internal w used b))
  have originalEnd (w : W) (used : w ∈ wires) (b : Bool) :
      restore ((B.ends.symm (keep.wire w,b)).1) = (Owner) (w,b) := by
    rw [movedEnd w used b,restoreAt _ (internal w used b)]
  refine ⟨?_,?_⟩
  · rintro _ ⟨w,used,rfl⟩ cycle
    apply tree.forest w used
    have step (u v : T) (path : NamedEdgeStep (New).src (New).dst (keep.wire '' wires \ {keep.wire w}) u v) :
        NamedEdgeStep (G).src (G).dst (wires \ {w}) (restore u) (restore v) := by
      rcases path with ⟨_,⟨⟨e,live,eq⟩,different⟩,rfl,rfl⟩
      subst eq
      refine ⟨e,⟨live,fun equal => different (congrArg keep.wire equal)⟩,?_,?_⟩
      · exact (originalEnd e live false).symm
      · exact (originalEnd e live true).symm
    have lifted := liftPath restore step _ _ cycle
    rw [show restore ((New).src (keep.wire w)) = (G).src w from originalEnd w used false,
      show restore ((New).dst (keep.wire w)) = (G).dst w from originalEnd w used true] at lifted
    exact lifted
  · intro s present
    obtain ⟨c,rfl⟩ := (old.mem_retain_iff keep live ports s).mp present
    have step (u v : S) (path : NamedEdgeStep (G).src (G).dst wires u v) :
        NamedEdgeStep (New).src (New).dst (keep.wire '' wires) (moved u) (moved v) := by
      rcases path with ⟨e,used,rfl,rfl⟩
      exact ⟨keep.wire e,⟨e,used,rfl⟩,movedEnd e used false,movedEnd e used true⟩
    have movedPath := liftPath moved step _ _ (tree.spans c.val c.property)
    rw [movedAt _ old.rootIn,movedAt _ c.property] at movedPath
    exact movedPath

variable {firstWord lastWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor copyGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
