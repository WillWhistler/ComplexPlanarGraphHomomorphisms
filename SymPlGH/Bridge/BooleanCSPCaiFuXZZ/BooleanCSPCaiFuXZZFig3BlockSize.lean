module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalCapBipartite

/-!
# Literal XZZ block roster and linear size

The queried `s`-block consists of the initial anchor, `s` copies of
the fixed Fig. 3 device, and the two-track Fig. 2 cap. We index it by
`n = s - 1` so the recursive graph is defined for every natural `n`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

/-- The internal vertices of the main part after `n` iterations. -/
abbrev XZZFig3MainInternal (n : ℕ) :=
  XZZIteratedInternal (Fin 10) (Fin 10) n

/-- The edges of the main part after `n` iterations. -/
abbrev XZZFig3MainEdges (n : ℕ) :=
  XZZIteratedEdges (PUnit ⊕ Fin 18) (Fin 18) n

/-- The main part: the anchored device iterated `n` times. -/
def xzzFig3MainPart (n : ℕ) :
    XZZFourBlock (XZZFig3MainInternal n) (XZZFig3MainEdges n) :=
  xzzFourIteratedGraph
    (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
    (xzzFourSwapDevice xzzFig3Device) n

/-- The `s`-block: the cap of the main part. -/
def xzzFig3SBlock (n : ℕ) :
    MultiGraph
      (Bool ⊕ XZZCapInternal (XZZFig3MainInternal n))
      (XZZCapEdges (XZZFig3MainEdges n)) :=
  xzzFourCap (xzzFig3MainPart n)

/-- The `n`-th `S`-block has `10 + 12 * n` main internal vertices. -/
theorem xzzFig3SBlock_mainInternal_card (n : ℕ) :
    Fintype.card (XZZFig3MainInternal n) = 10 + 12 * n := by
  rw [xzzFourIteratedInternal_card]
  simp
  omega

/-- The `S` block of size `n` has `16 + 12 * n` internal vertices. -/
theorem xzzFig3SBlock_internal_card (n : ℕ) :
    Fintype.card (XZZCapInternal (XZZFig3MainInternal n)) =
      16 + 12 * n := by
  simp [XZZCapInternal, xzzFig3SBlock_mainInternal_card]
  omega

/-- The `S` block of size `n` has `25 + 18 * n` edges. -/
theorem xzzFig3SBlock_edge_card (n : ℕ) :
    Fintype.card (XZZCapEdges (XZZFig3MainEdges n)) =
      25 + 18 * n := by
  simp [XZZCapEdges, XZZFig3MainEdges,
    xzzFourIteratedEdges_card]
  omega

/-- The `S` block has the two-terminal cubic degree profile. -/
theorem xzzFig3SBlock_degree (n : ℕ) :
    XZZTwoTerminalCubicProfile (xzzFig3SBlock n) :=
  xzzFig3CappedPart_degree n

/-- The bipartition of the `s`-block. -/
def xzzFig3SBlockBipartition (n : ℕ) :
    XZZTwoTerminalBipartition (xzzFig3SBlock n) :=
  xzzFig3CappedPartBipartition n

/-- Paper Equation (5) applied to the literal graph type used by the
generic edge-replacement and histogram theorems. -/
theorem xzzFig3SBlock_coverCount_eq_paperRow (n : ℕ)
    (row : Fin 3) :
    xzzTwoTerminalCoverCount (xzzFig3SBlock n)
        (xzzFig3CapPaperEndpoint row).1
        (xzzFig3CapPaperEndpoint row).2 =
      ∑ state : XZZFourBoundaryState,
        xzzFig3CapPaperCoefficient row state *
          xzzFourBoundaryVector (xzzFig3MainPart n) state := by
  exact xzzFig3CapCoverCount_eq_paperRow n row

end SymPlGH.Bridge
