module

public import SymPlGH.Paper.Witnesses.PinnedInputs
public import SymPlGH.Paper.Witnesses.SupportSplitPinned

/-!
# Pinned values of a bipartite double by orientations

Section 48: a bipartite component requires a bipartite input and has
two possible orientations before pinning. For the bipartite double of a
rectangular block `B`, the pinned value of a connected input with a vertex is
zero unless the input has a proper shore (a two-colouring of its vertices by
shores with the ends of every edge on different shores), and for a proper shore
`s` it is the sum of the values of `B` with the shores `s` and `not s`. A shore
putting an edge inside one side gives value zero, so on a connected input
these two orientations are the only shores with a possibly nonzero value.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

variable {l r : ℕ}

/-- The bipartite double puts colours joined by a nonzero entry on different
shores. -/
theorem isShoreColouring_symmetricBlock {K : Type} [CommSemiring K] (B : Fin l → Fin r → K) :
    IsShoreColouring (SymPlGH.TwoSorted.symmetricBlock B) (fun c => isLeftColour c) := by
  intro i j h
  unfold isLeftColour
  unfold SymPlGH.TwoSorted.symmetricBlock at h
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp_all

/-- The value of a block on an input with shores is the shore sum of the
bipartite double. -/
theorem shorePinnedValue_eq_shoreSum {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) :
    shorePinnedValue B input =
      shoreSum input.input.codeMultigraph (SymPlGH.TwoSorted.symmetricBlock B) input.input.pins
        (fun c => isLeftColour c) input.shore := by
  unfold shorePinnedValue shoreSum homWeight PinsAgree
  exact Fintype.sum_equiv (Equiv.refl _) _ _
      fun σ => by dsimp only [Equiv.refl_apply]; split_ifs with h <;>
    first | exact (ite_eq_left h).symm | exact (ite_eq_right h).symm

/-- **Two orientations of a bipartite double.** If the matrix of `P` is the
bipartite double of `B`, then for a pinned plane input with a vertex and a
proper shore `s`, the pinned value is the sum of the values of `B` on the
input with shores `s` and `not s`. -/
theorem pinnedValue_double_eq_add (P : Presentation (l + r)) (B : Fin l → Fin r → P.field.K)
    (hP : P.interaction.table = SymPlGH.TwoSorted.symmetricBlock B)
        (input : PinnedFaceInput (l + r))
    (hV : 0 < input.graph.vertices) {s : Fin input.graph.vertices → Bool}
    (hs : IsProperShore input.codeMultigraph s) :
    pinnedValue P input =
      shorePinnedValue B ⟨input, s⟩ + shorePinnedValue B ⟨input, fun v => !s v⟩ := by
  have : Nonempty (Fin input.graph.vertices) := ⟨⟨0, hV⟩⟩
  rw [pinnedValue_eq_pinnedSum, hP, shorePinnedValue_eq_shoreSum, shorePinnedValue_eq_shoreSum]
  exact pinnedSum_eq_shoreSum_add input.isConnected (isShoreColouring_symmetricBlock B) hs _

/-- **A bipartite double requires a bipartite input.** If the matrix of `P` is
the bipartite double of `B` and the input has no proper shore, its pinned
value is zero. -/
theorem pinnedValue_double_eq_zero (P : Presentation (l + r)) (B : Fin l → Fin r → P.field.K)
    (hP : P.interaction.table = SymPlGH.TwoSorted.symmetricBlock B)
        (input : PinnedFaceInput (l + r))
    (hG : ¬ ∃ s, IsProperShore input.codeMultigraph s) : pinnedValue P input = 0 := by
  rw [pinnedValue_eq_pinnedSum, hP]
  exact pinnedSum_eq_zero_of_not_properShore _ (isShoreColouring_symmetricBlock B) hG _

/-- A shore putting both ends of an edge occurrence on one side gives value
zero. -/
theorem shorePinnedValue_eq_zero_of_edge {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) {e : Fin input.input.graph.edges.length}
    (he : input.shore (input.input.codeMultigraph.src e) = input.shore
        (input.input.codeMultigraph.dst e)) :
    shorePinnedValue B input = 0 := by
  rw [shorePinnedValue_eq_shoreSum]
  exact shoreSum_eq_zero_of_edge _ (isShoreColouring_symmetricBlock B) _ he

/-- On a connected input with a vertex, two proper shores agree or are
opposite: the shores with a possibly nonzero value are `s` and `not s`. -/
theorem properShore_eq_or_eq_not {q : ℕ} (input : PinnedFaceInput q)
    (hV : 0 < input.graph.vertices) {s s' : Fin input.graph.vertices → Bool}
    (hs : IsProperShore input.codeMultigraph s) (hs' : IsProperShore input.codeMultigraph s') :
    s' = s ∨ s' = fun v => !s v := by
  have hu := properShore_unique input.isConnected hs hs' ⟨0, hV⟩
  cases hb : (s' ⟨0, hV⟩ ^^ s ⟨0, hV⟩)
  · exact Or.inl (funext fun v => by rw [hu v, hb, Bool.xor_false])
  · exact Or.inr (funext fun v => by rw [hu v, hb, Bool.xor_true])

/-- **The pinned value of a sorted sheet by orientations**: for the public
presentation of a two-sorted block, the pinned value of a pinned plane input
with a vertex and a proper shore `s` is the sum of the values of the block
with shores `s` and `not s`. -/
theorem pinnedValue_symmetricBlockPresentation_eq_add
    (P : SymPlGH.TwoSorted.Presentation l r) (input : PinnedFaceInput (l + r))
    (hV : 0 < input.graph.vertices) {s : Fin input.graph.vertices → Bool}
    (hs : IsProperShore input.codeMultigraph s) :
    pinnedValue P.symmetricBlockPresentation input =
      shorePinnedValue P.block ⟨input, s⟩ + shorePinnedValue P.block ⟨input, fun v => !s v⟩ :=
  pinnedValue_double_eq_add P.symmetricBlockPresentation P.block rfl input hV hs

end SymPlGH.Paper.Witnesses
