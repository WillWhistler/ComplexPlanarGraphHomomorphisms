module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramSpec
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramAssembly

/-!
# Elimination with cofacial pins in polynomial time

The pinned partition function of the twinned double of the twist of order
sixteen, on plane multigraphs whose pins lie on one face, is computed in
polynomial time on the standard bit machine (Section 49). The input
is a checked graph word with an ordered row of vertex/state pins; the promise is
that every vertex is pinned at most once and that the pinned vertices lie on one
face. The algorithm writes the shore system and the label system, eliminates them
over `𝔽₂`, prints the coset of the label system and the table of the phase on it,
and evaluates the quadratic sum by pair completion.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Problem.GraphMatrix SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **Elimination with cofacial pins is polynomial-time.** There is a function on
pinned graph codes, computed by a standard polynomial-time bit machine, that
returns the pinned value of the twinned double of the twist of order sixteen on
every input whose vertices are pinned at most once and whose pins lie on one face
of the graph. -/
theorem cofacialPinnedTwist_polytime :
    ∃ evaluate : PinnedGraphCode 64 → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding 64) intBitEncoding evaluate ∧
        ∀ source, CofacialPinsPromise source →
          evaluate source = pinnedGraphValue twistDoubleTable source :=
  ⟨cofacialEvaluate, cofacialEvaluate_polytime, cofacialEvaluate_eq⟩

end SymPlGH.Paper.RealHadamard
