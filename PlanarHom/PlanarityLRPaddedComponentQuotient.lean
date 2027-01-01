module

public import PlanarHom.PaddedTreePortsQuotient
public import PlanarHom.PlanarityLRComponentPaddedTree
public import PlanarHom.PlanarityLRComponentGraph

/-!
# Original component occurrence labels after port-path collapse

The retained edges of the padded LR component split into non-tree matching
occurrences and selected-tree occurrences. These two classes partition the
original edge occurrences in that DFS component. The quotient incidence
therefore has the original component's edge endpoints.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRRawConstraints PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRPaddedComponentQuotient.selectedBits := (decideAligned g).2
open PlanarityLRPaddedComponentQuotient
abbrev PlanarityLRPaddedComponentQuotient.root := componentRoot g (dartHost g base)

/-- Retained matching and tree occurrences have their original occurrence
indices in the computed DFS component. -/
def componentRetainedToEdge :
    NonTreeOccurrence g hg base ⊕ componentTreeEdge g base →
      ComponentEdge g (root g base)
  | .inl e => ⟨e.val, by
      have hp := (mem_componentPortWord g hg (selectedBits g) base
        (typedOutward g e.val)).mp e.property
      simpa only [dartHost_typedOutward] using hp.1.symm⟩
  | .inr e => ⟨e.val, e.property.2⟩

theorem componentRetainedToEdge_injective :
    Function.Injective (componentRetainedToEdge g hg base) := by
  intro x y h
  cases x with
  | inl e =>
      cases y with
      | inl f =>
          have he : e.val = f.val := by
            apply Fin.ext
            exact congrArg (fun z : ComponentEdge g (root g base) => z.val.val) h
          exact congrArg Sum.inl (Subtype.ext he)
      | inr f =>
          have he : e.val = f.val := by
            apply Fin.ext
            exact congrArg (fun z : ComponentEdge g (root g base) => z.val.val) h
          have hn := (mem_componentPortWord g hg (selectedBits g) base
            (typedOutward g e.val)).mp e.property |>.2
          have ht := f.property.1
          rw [he] at hn
          cases hn.symm.trans ht
  | inr e =>
      cases y with
      | inl f =>
          have he : e.val = f.val := by
            apply Fin.ext
            exact congrArg (fun z : ComponentEdge g (root g base) => z.val.val) h
          have ht := e.property.1
          have hn := (mem_componentPortWord g hg (selectedBits g) base
            (typedOutward g f.val)).mp f.property |>.2
          rw [he] at ht
          cases ht.symm.trans hn
      | inr f =>
          have he : e.val = f.val := by
            apply Fin.ext
            exact congrArg (fun z : ComponentEdge g (root g base) => z.val.val) h
          exact congrArg Sum.inr (Subtype.ext he)

theorem componentRetainedToEdge_surjective :
    Function.Surjective (componentRetainedToEdge g hg base) := by
  intro e
  by_cases ht : isTree g e.val.val = true
  · let t : componentTreeEdge g base := ⟨e.val, ht, e.property⟩
    exact ⟨.inr t, rfl⟩
  · have hn : isTree g e.val.val = false := by
      cases h : isTree g e.val.val <;> simp_all
    have hp : typedOutward g e.val ∈
        componentPortWord g hg (selectedBits g) base := by
      rw [mem_componentPortWord, dartHost_typedOutward]
      exact ⟨e.property.symm, hn⟩
    let n : NonTreeOccurrence g hg base := ⟨e.val, hp⟩
    exact ⟨.inl n, rfl⟩

/-- A label equivalence that retains every original component occurrence
once, without merging parallel edges or loops. -/
def componentRetainedEdgeEquiv :
    (NonTreeOccurrence g hg base ⊕ componentTreeEdge g base) ≃
      ComponentEdge g (root g base) :=
  Equiv.ofBijective (componentRetainedToEdge g hg base)
    ⟨componentRetainedToEdge_injective g hg base,
      componentRetainedToEdge_surjective g hg base⟩

@[simp] theorem componentRetainedEdgeEquiv_apply
    (x : NonTreeOccurrence g hg base ⊕ componentTreeEdge g base) :
    componentRetainedEdgeEquiv g hg base x =
      componentRetainedToEdge g hg base x :=
  Equiv.ofBijective_apply _ _ _

/-- The DFS orientation of the original component occurrences. The physical
input may store an edge in the opposite direction; planarity is unchanged
by reversing selected edge curves. -/
def componentDirectedGraph :
    MultiGraph (ComponentVertex g (root g base))
      (ComponentEdge g (root g base)) where
  src e := ⟨⟨source g e.val.val,
    (source_target_valid g hg e.val.isLt).1⟩, e.property⟩
  dst e := ⟨⟨target g e.val.val,
    (source_target_valid g hg e.val.isLt).2⟩,
    (source_target_componentRoot g hg e.val.isLt).symm.trans e.property⟩

/-- Collapsing the padded port paths and reindexing the retained edge
partition recovers the original DFS component's incidence exactly. -/
theorem componentRetainedGraph_reindex_eq_directedGraph :
    (MultiGraph.attachInsideToTree
        (nonTreeMatching g hg base)
        (componentSelectedTree g hg base)
        (componentPortHost g hg base)).reindex
        (Equiv.refl _)
        (componentRetainedEdgeEquiv g hg base) =
      componentDirectedGraph g hg base := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    obtain ⟨f, rfl⟩ := (componentRetainedEdgeEquiv g hg base).surjective e
    simp only [Equiv.refl_apply, Equiv.symm_apply_apply]
    cases f with
    | inl f =>
        apply Subtype.ext
        apply Fin.ext
        simp [attachInsideToTree, nonTreeMatching,
          componentPortHost, dartHost_typedOutward]
        simp only [componentRetainedToEdge]
    | inr f =>
        apply Subtype.ext
        apply Fin.ext
        simp [attachInsideToTree, componentSelectedTree]
        simp only [componentRetainedToEdge]
  · funext e
    obtain ⟨f, rfl⟩ := (componentRetainedEdgeEquiv g hg base).surjective e
    simp only [Equiv.refl_apply, Equiv.symm_apply_apply]
    cases f with
    | inl f =>
        apply Subtype.ext
        apply Fin.ext
        simp [attachInsideToTree, nonTreeMatching,
          componentPortHost, dartHost_reverse_typedOutward]
        simp only [componentRetainedToEdge]
    | inr f =>
        apply Subtype.ext
        apply Fin.ext
        simp [attachInsideToTree, componentSelectedTree]
        simp only [componentRetainedToEdge]

end PlanarHom.PlanarityLRRealization
