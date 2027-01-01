module

public import SymPlGH.Decision.Loops.Steps

/-!
# Transport to the base position (Theorem 44.3)

Theorem 44.3: every `D_c` is identified with `D_(00)` by `w_(c,00)`. On a loop graph
whose corner maps are bijections between parts (`LoopGraph.Structural`), every vertex `x` under `c` has a
unique preimage `hat x` under `00` with `edge c (hat x) = x` (`edge_hat`), and the reverse letter
`tr x = (hat x, c, false)` goes from `x` to `hat x`. The *transported letter* of a letter `a` from `x` to `y`
is `[tr x]⁻¹ a [tr y]`, a word between vertices under `00` (`tl`). A path `w` from `x` to `y` and the
concatenation of its transported letters differ by `|w| - 1` deletions of inverse pairs (`StepIn.transport`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph}

/-- The base position `00`, when the rectangle is not empty. -/
def base (hL : 0 < g.hL) (hR : 0 < g.hR) : g.Pos := (⟨0, hL⟩, ⟨0, hR⟩)

/-- A predecessor found by `pre c d y` lies in part `d` and is sent to `y` by the edge at `c`. -/
theorem pre_spec {c d : g.Pos} {y x : Fin g.nv} (h : g.pre c d y = some x) :
    g.part x = d ∧ g.edge c x = y := by
  unfold pre at h
  have := List.find?_some h
  simpa using this

/-- In a structural loop graph, every vertex of part `c` has a predecessor in every part `d`. -/
theorem pre_isSome (hs : g.Structural) {c d : g.Pos} {y : Fin g.nv} (hy : g.part y = c) :
    (g.pre c d y).isSome := by
  obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hs.2.2 c d y hy
  unfold pre
  rw [List.find?_isSome]
  exact ⟨x, List.mem_finRange x, by simp [hx1, hx2]⟩

/-- **The preimage under a corner map** of a vertex under `c`, among the vertices under `d`. -/
def preV (hs : g.Structural) (c d : g.Pos) (y : Fin g.nv) (hy : g.part y = c) : Fin g.nv :=
  (g.pre c d y).get (pre_isSome hs hy)

/-- The chosen predecessor of `y` lies in part `d` and is sent to `y` by the edge at `c`. -/
theorem preV_spec (hs : g.Structural) {c d : g.Pos} {y : Fin g.nv} (hy : g.part y = c) :
    g.part (g.preV hs c d y hy) = d ∧ g.edge c (g.preV hs c d y hy) = y :=
  pre_spec (Option.some_get _).symm

/-- The predecessor of `y` in part `d` is unique. -/
theorem preV_unique (hs : g.Structural) {c d : g.Pos} {y x : Fin g.nv} (hy : g.part y = c)
    (hx : g.part x = d) (hxy : g.edge c x = y) : g.preV hs c d y hy = x := by
  obtain ⟨z, -, hz⟩ := hs.2.2 c d y hy
  exact (hz _ (preV_spec hs hy)).trans (hz x ⟨hx, hxy⟩).symm

end LoopGraph

end SymPlGH.Decision.Loops
