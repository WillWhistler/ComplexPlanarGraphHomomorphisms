module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Paper.Witnesses.SupportSplit

/-!
# The support split of a pinned value

Section 48, on a pinned plane input: for a connected input with an
edge, the pinned value `Z_M(G; τ)` is the sum of the block sums over the
support components of `M` containing every pinned colour, the classes of
isolated loopless colours omitted. A component with a shore function
contributes only when the input is bipartite, and then as the sum of the
oriented sums over the orientations of the input consistent with the pins. A
one-vertex edgeless input is summed directly.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ}

/-- The multigraph of a pinned plane input. -/
abbrev PinnedFaceInput.codeMultigraph (input : PinnedFaceInput q) :
    PlanarHom.MultiGraph (Fin input.graph.vertices) (Fin input.graph.edges.length) :=
  codeGraph input.graph input.valid

/-- The pinned value is the pinned graph sum of its multigraph with the matrix
of the presentation. -/
theorem pinnedValue_eq_pinnedSum (P : Presentation q) (input : PinnedFaceInput q) :
    pinnedValue P input = pinnedSum input.codeMultigraph P.interaction.table input.pins := by
  unfold pinnedValue pinnedSum homWeight PinsAgree
  exact Fintype.sum_equiv (Equiv.refl _) _ _
      fun σ => by dsimp only [Equiv.refl_apply]; split_ifs with h <;>
    first | exact (ite_eq_left h).symm | exact (ite_eq_right h).symm

theorem PinnedFaceInput.isConnected (input : PinnedFaceInput q) :
    IsConnected input.codeMultigraph :=
  input.connected

/-- **Support split of a pinned value** (Section 48). For a pinned
plane input with an edge, the pinned value is the sum of the block sums over
the support components of the matrix that contain every pinned colour and are
not the class of an isolated loopless colour. -/
theorem pinnedValue_eq_sum_blockSum (P : Presentation q) (input : PinnedFaceInput q)
    (hE : 0 < input.graph.edges.length) :
    pinnedValue P input =
      ∑ k ∈ Finset.univ.filter (fun k : SupportComponent P.interaction.table =>
          (∀ p ∈ input.pins, supportClass P.interaction.table p.2 = k) ∧
            ¬ IsIsolatedLooplessClass P.interaction.table k),
        blockSum input.codeMultigraph P.interaction.table input.pins k := by
  rw [pinnedValue_eq_pinnedSum]
  exact pinnedSum_eq_sum_live input.isConnected ⟨0, hE⟩ P.interaction.table input.pins

/-- **A bipartite component requires a bipartite input.** A support component
with a shore function contributes zero to the pinned value of an input without
a proper two-colouring. -/
theorem blockSum_pinned_eq_zero_of_not_bipartite (P : Presentation q) (input : PinnedFaceInput q)
    {k : SupportComponent P.interaction.table} {sh : Fin q → Fin 2}
    (hsh : IsShoreFunction P.interaction.table k sh)
    (hG : ¬ ∃ g, IsProperTwoColouring input.codeMultigraph g) :
    blockSum input.codeMultigraph P.interaction.table input.pins k = 0 :=
  blockSum_eq_zero_of_not_bipartite P.interaction.table hsh hG input.pins

/-- **Two orientations, filtered by the pins.** For a pinned plane input with
an edge and a proper two-colouring `g`, the block sum of a support component
with a shore function is the sum of the oriented sums over the orientations
`o` putting every pinned vertex on the shore of its colour. -/
theorem blockSum_pinned_eq_sum_orientations (P : Presentation q) (input : PinnedFaceInput q)
    (hE : 0 < input.graph.edges.length) {k : SupportComponent P.interaction.table}
    {sh : Fin q → Fin 2} (hsh : IsShoreFunction P.interaction.table k sh)
    {g : Fin input.graph.vertices → Fin 2} (hg : IsProperTwoColouring input.codeMultigraph g) :
    blockSum input.codeMultigraph P.interaction.table input.pins k =
      ∑ o ∈ Finset.univ.filter (fun o : Fin 2 => ∀ p ∈ input.pins, sh p.2 = g p.1 + o),
        orientedSum input.codeMultigraph P.interaction.table input.pins k sh g o := by
  have : Nonempty (Fin input.graph.vertices) := ⟨input.codeMultigraph.src ⟨0, hE⟩⟩
  exact blockSum_eq_sum_consistent input.isConnected P.interaction.table hsh hg input.pins

/-- A connected edgeless input has at most one vertex. -/
theorem PinnedFaceInput.eq_of_edgeless (input : PinnedFaceInput q)
    (hE : input.graph.edges.length = 0) (u v : Fin input.graph.vertices) : u = v :=
  eqvGen_of_edges input.isConnected (R := Eq) (fun _ => rfl) (fun _ _ h => h.symm)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun e : Fin input.graph.edges.length => absurd e.2 (by omega))
        u v

/-- **The one-vertex edgeless input** is summed directly: its pinned value is
the number of colours agreeing with every pin. -/
theorem pinnedValue_of_edgeless (P : Presentation q) (input : PinnedFaceInput q)
    (hE : input.graph.edges.length = 0) (hV : 0 < input.graph.vertices) :
    pinnedValue P input =
      ((Finset.univ.filter fun c : Fin q => ∀ p ∈ input.pins, c = p.2).card : P.field.K) := by
  rw [pinnedValue_eq_pinnedSum]
  exact pinnedSum_of_edgeless _ _ _ (fun e : Fin input.graph.edges.length => absurd e.2 (by omega))
      ⟨0, hV⟩
    (fun v => input.eq_of_edgeless hE v _)

/-- The input without vertices has pinned value one. -/
theorem pinnedValue_of_no_vertices (P : Presentation q) (input : PinnedFaceInput q)
    (hV : input.graph.vertices = 0) : pinnedValue P input = 1 := by
  rw [pinnedValue_eq_pinnedSum]
  have : IsEmpty (Fin input.graph.vertices) := by rw [hV]; infer_instance
  have : IsEmpty (Fin input.graph.edges.length) :=
    ⟨fun e => isEmptyElim (input.codeMultigraph.src e)⟩
  unfold pinnedSum homWeight
  rw [Fintype.sum_unique]
  rw [ite_eq_left (show PinsAgree input.pins default from fun p _ => isEmptyElim p.1)]
  exact Finset.prod_of_isEmpty _

end SymPlGH.Paper.Witnesses
