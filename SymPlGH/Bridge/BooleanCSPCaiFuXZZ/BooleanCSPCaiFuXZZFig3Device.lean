module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalPartDegree
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalBipartite

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal XZZ Fig. 3 four-terminal device

The edge roster follows the rendered XZZ 2007 Fig. 3. The four ordered
ports are `(u1,u2,u3,u4)`; the ten internal vertices are
`(T,B,A,C,LT,RT,LB,RB,MT,MB)`. Each listed edge is a separate
occurrence, including the edge joining `u1` and `u2`.
-/

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

/-- The fourteen vertices of the Fig. 3 device: four terminals and ten internal vertices. -/
def xzzFig3Vertex : Fin 14 → (Bool × Fin 2) ⊕ Fin 10 :=
  ![.inl (false, 0), .inl (false, 1),
    .inl (true, 0), .inl (true, 1),
    .inr 0, .inr 1, .inr 2, .inr 3, .inr 4,
    .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]

/-- The source vertex of each of the eighteen edges. -/
def xzzFig3SrcIndex : Fin 18 → Fin 14 :=
  ![2, 4, 3, 5, 0, 4, 5, 6, 6, 8, 12, 8, 9, 12, 10, 13, 10, 11]

/-- The target vertex of each of the eighteen edges. -/
def xzzFig3DstIndex : Fin 18 → Fin 14 :=
  ![4, 0, 5, 1, 1, 6, 7, 8, 9, 12, 9, 10, 11, 13, 13, 11, 7, 7]

/-- The paper's physical 14-vertex, 18-edge device, with the terminal
orientation used in its printed `x_G` table. -/
def xzzFig3Device : XZZFourBlock (Fin 10) (Fin 18) where
  src := xzzFig3Vertex ∘ xzzFig3SrcIndex
  dst := xzzFig3Vertex ∘ xzzFig3DstIndex

private theorem xzzFig3_degree_eq_sum {W E : Type*}
    [Fintype E] [DecidableEq W]
    (graph : MultiGraph W E) (vertex : W) :
    graph.degree vertex =
      ∑ edge : E,
        ((if graph.src edge = vertex then (1 : ℕ) else 0) +
          (if graph.dst edge = vertex then (1 : ℕ) else 0)) := by
  rw [MultiGraph.degree, Finset.card_filter, Finset.card_filter]
  simp only [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro edge _
    by_cases h : graph.src edge = vertex <;> simp [h]
  · apply Finset.sum_congr rfl
    intro edge _
    by_cases h : graph.dst edge = vertex <;> simp [h]

/-- The first two ports have degree two, the last two have degree one,
and all ten internal vertices are cubic. -/
theorem xzzFig3Device_twoOneDegree :
    XZZFourTwoOneDegreeProfile xzzFig3Device := by
  constructor
  · intro port
    fin_cases port <;> rw [xzzFig3_degree_eq_sum] <;> decide +kernel
  constructor
  · intro port
    fin_cases port <;> rw [xzzFig3_degree_eq_sum] <;> decide +kernel
  · intro index
    fin_cases index <;> rw [xzzFig3_degree_eq_sum] <;> decide +kernel

/-- The bipartition side of each vertex of the device. -/
def xzzFig3Side : (Bool × Fin 2) ⊕ Fin 10 → Bool
  | .inl (_, port) => port = 0
  | .inr 0 => false -- T
  | .inr 1 => true  -- B
  | .inr 2 => true  -- A
  | .inr 3 => false -- C
  | .inr 4 => false -- LT
  | .inr 5 => false -- RT
  | .inr 6 => true  -- LB
  | .inr 7 => true  -- RB
  | .inr 8 => true  -- MT
  | .inr 9 => false -- MB

/-- Exact two-colouring of the concrete device. Both terminal pairs
use the same top/bottom colours, allowing literal repeated gluing. -/
def xzzFig3DeviceBipartition :
    XZZFourUniformBipartition xzzFig3Device (fun port => port = 0) where
  toXZZFourBipartition :=
    { side := xzzFig3Side
      proper := by
        intro edge
        fin_cases edge <;> decide +kernel }
  boundary := by
    intro side port
    cases side <;> fin_cases port <;> decide

/-- The predicate `XzzFourCover xzzFig3Device left right` is decidable. -/
instance xzzFig3CoverDecidable (left right : XZZPairState) :
    DecidablePred (XzzFourCover xzzFig3Device left right) :=
  fun internal => by
    change Decidable (∀ edge : Fin 18,
      xzzFourColor left right internal
          (xzzFig3Device.src edge) = true ∨
      xzzFourColor left right internal
          (xzzFig3Device.dst edge) = true)
    infer_instance

/-- The number of a pair state. -/
def xzzFig3PairIndex (pair : XZZPairState) : Fin 4 :=
  if pair 0 then
    if pair 1 then 3 else 2
  else if pair 1 then 1 else 0

/-- The published device table in lexicographic terminal-bit order
`(u1,u2,u3,u4)`. The explicit index prevents any implicit transpose. -/
def xzzFig3PrintedTable (left right : XZZPairState) : ℕ :=
  (![![0, 0, 0, 0],
     ![38, 64, 38, 64],
     ![38, 38, 64, 64],
     ![38, 64, 64, 107]] : Fin 4 → Fin 4 → ℕ)
    (xzzFig3PairIndex left) (xzzFig3PairIndex right)

set_option maxHeartbeats 300000 in
/-- Kernel-checked exhaustive count over the ten internal vertices.
All sixteen entries match the published XZZ Fig. 3 vector exactly. -/
theorem xzzFig3Device_table_bits (a b c d : Bool) :
    xzzFourCoverCount xzzFig3Device ![a, b] ![c, d] =
      xzzFig3PrintedTable ![a, b] ![c, d] := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    (unfold xzzFourCoverCount
     rw [Nat.card_eq_fintype_card]
     decide +kernel)

/-- The literal graph's complete four-by-four transfer table. -/
theorem xzzFig3Device_table (left right : XZZPairState) :
    xzzFourTransfer xzzFig3Device left right =
      xzzFig3PrintedTable left right := by
  have hleft : left = ![left 0, left 1] := by
    funext port
    fin_cases port <;> rfl
  have hright : right = ![right 0, right 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hleft, hright]
  exact xzzFig3Device_table_bits _ _ _ _

/-- Every literal anchored chain of Fig. 3 devices has degree-two
four-corner boundary and cubic internal vertices. -/
theorem xzzFig3Part_degree (n : ℕ) :
    XZZFourPartDegreeProfile
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n) :=
  xzzFig3Device_twoOneDegree.iteratedAnchored xzzFig3Device n

end SymPlGH.Bridge
