module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedCombined
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Routing connected two-sorted inputs through the nonempty promise

The public unary shore counts decide whether the host has a vertex. An
empty host is replaced internally by a fixed one-vertex plane graph so
that the connected nonempty query writer remains a total typed program.
The replacement is not emitted as an oracle query by the joined reduction.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

noncomputable section

/-- The host graph is connected, allowing the empty graph. -/
def ConnectedHost (input : PlaneInput) : Prop :=
  (input.toOrdinaryInput.val.toGraph
    (Classical.choose input.toOrdinaryInput.property)).Preconnected

/-- The plane inputs with a connected host. -/
abbrev ConnectedHostPlaneInput :=
  {input : PlaneInput // ConnectedHost input}

/-- The bit encoding of `ConnectedHostPlaneInput`. -/
def connectedHostGeneralBits :
    SymPlGH.BitEncoding ConnectedHostPlaneInput :=
  publicInputBits.restrict ConnectedHost

abbrev U_twoSortedConnectedTotalRouting := SymPlGH.unaryNatBitEncoding
abbrev TwoSortedConnectedTotalRouting.N := SymPlGH.natBitEncoding
open TwoSortedConnectedTotalRouting
abbrev TwoSortedConnectedTotalRouting.NN := SymPlGH.prodBitEncoding N N
abbrev TwoSortedConnectedTotalRouting.LNN := SymPlGH.listBitEncoding NN

/-- The right unary shore count is projected from the parsed public word. -/
def GraphCode.rightCountProgram :
    Program GraphCode ℕ graphNumericEncoding U_twoSortedConnectedTotalRouting where
  run := GraphCode.rightVertices
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.rightVertices)
      (raw := (((projectFirst U_twoSortedConnectedTotalRouting LNN).comp
        (projectSecond U_twoSortedConnectedTotalRouting (SymPlGH.prodBitEncoding U_twoSortedConnectedTotalRouting LNN))).outputSize))
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.rightVertices)
      (raw := (((projectFirst U_twoSortedConnectedTotalRouting LNN).comp
        (projectSecond U_twoSortedConnectedTotalRouting (SymPlGH.prodBitEncoding U_twoSortedConnectedTotalRouting LNN))).polytime))
    · intro _; rfl
    · intro _; rfl

/-- The right count program reads the number of right vertices. -/
@[simp] theorem GraphCode.rightCountProgram_run (graph : GraphCode) :
    GraphCode.rightCountProgram.run graph = graph.rightVertices := rfl

/-- Decide whether either shore contains a vertex using the paid unary
counts, with a binary comparison after adding them. -/
def GraphCode.hasVertexProgram :
    Program GraphCode Bool graphNumericEncoding
      SymPlGH.boolBitEncoding := by
  let total := addUnary.comp
    (GraphCode.leftCountProgram.fanout GraphCode.rightCountProgram)
  let zero := constant graphNumericEncoding N 0
  exact (lessThan.comp (zero.fanout (unaryToBinary.comp total))).transport
    (fun graph => decide (0 < graph.leftVertices + graph.rightVertices))
    (by intro graph; simp [zero, total])

/-- Running `GraphCode.hasVertexProgram` on `graph` returns `decide (0 < graph.leftVertices +
    graph.rightVertices)`. -/
@[simp] theorem GraphCode.hasVertexProgram_run (graph : GraphCode) :
    GraphCode.hasVertexProgram.run graph =
      decide (0 < graph.leftVertices + graph.rightVertices) := rfl

/-- The connected-host vertex test is a standard polynomial-time program
on the actual bitized public graph word. -/
def ConnectedHostPlaneInput.hasVertexProgram :
    Program ConnectedHostPlaneInput Bool
      connectedHostGeneralBits SymPlGH.boolBitEncoding :=
  ((GraphCode.hasVertexProgram.comp
    PlaneInput.publicToNumericProgram).restrictInput
      (predicate := ConnectedHost)).transport
    (fun input => decide
      (0 < input.val.val.leftVertices + input.val.val.rightVertices))
    (by intro _; rfl)

/-- Running `ConnectedHostPlaneInput.hasVertexProgram` on `input` returns `decide (0 <
    input.val.val.leftVertices + input.val.val.rightVertices)`. -/
@[simp] theorem ConnectedHostPlaneInput.hasVertexProgram_run
    (input : ConnectedHostPlaneInput) :
    ConnectedHostPlaneInput.hasVertexProgram.run input =
      decide (0 < input.val.val.leftVertices +
        input.val.val.rightVertices) := rfl

/-- A fixed planar host with one left vertex and no edges. -/
def singletonLeftPlaneInput : PlaneInput := by
  let graph : GraphCode := ⟨1, 0, []⟩
  have hvalid : graph.Valid := by
    intro edge
    exact Fin.elim0 edge
  refine ⟨graph, hvalid, ⟨{
    point := fun _ => (0, 0)
    point_injective := ?_
    curve := fun edge => Fin.elim0 edge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩⟩
  · intro u v _
    rcases u with ⟨u⟩ | ⟨u⟩
    · rcases v with ⟨v⟩ | ⟨v⟩
      · exact congrArg Sum.inl (Subsingleton.elim u v)
      · exact Fin.elim0 v
    · exact Fin.elim0 u
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

/-- A fixed inhabitant of the connected nonempty promise. -/
def singletonConnectedHost : ConnectedHostNonemptyPlaneInput := by
  refine ⟨singletonLeftPlaneInput, ?_⟩
  constructor
  · decide
  · intro u v
    have hsub : Subsingleton
        (Fin singletonLeftPlaneInput.toOrdinaryInput.val.vertices) := by
      change Subsingleton (Fin 1)
      infer_instance
    have h : u = v := hsub.elim u v
    subst v
    exact Relation.ReflTransGen.refl

/-- A connected input is sent to itself when nonempty. The fixed singleton
is used only to totalize the program at the empty graph. -/
def ConnectedHostPlaneInput.routedNonempty
    (input : ConnectedHostPlaneInput) :
    ConnectedHostNonemptyPlaneInput :=
  if h : 0 < input.val.val.leftVertices + input.val.val.rightVertices then
    ⟨input.val, h, input.property⟩
  else singletonConnectedHost

/-- A connected input with at least one vertex is routed to the nonempty branch. -/
@[simp] theorem ConnectedHostPlaneInput.routedNonempty_of_pos
    (input : ConnectedHostPlaneInput)
    (h : 0 < input.val.val.leftVertices + input.val.val.rightVertices) :
    input.routedNonempty.val = input.val := by
  simp [ConnectedHostPlaneInput.routedNonempty, h]

/-- An empty connected host is routed to the singleton host. -/
@[simp] theorem ConnectedHostPlaneInput.routedNonempty_of_zero
    (input : ConnectedHostPlaneInput)
    (h : input.val.val.leftVertices + input.val.val.rightVertices = 0) :
    input.routedNonempty = singletonConnectedHost := by
  simp [ConnectedHostPlaneInput.routedNonempty, h]

/-- The routed nonempty host is printed by a costed Boolean selector.
Only its underlying public graph is printed; its promise proof is erased. -/
def ConnectedHostPlaneInput.routedNonemptyProgram :
    Program ConnectedHostPlaneInput ConnectedHostNonemptyPlaneInput
      connectedHostGeneralBits connectedHostPublicBits := by
  let original := Program.eraseSubtype publicInputBits ConnectedHost
  let fixed := constant connectedHostGeneralBits publicInputBits
    singletonLeftPlaneInput
  let raw := (selectByBool publicInputBits).comp
    (ConnectedHostPlaneInput.hasVertexProgram.fanout
      (original.fanout fixed))
  let hcert : ∀ input : ConnectedHostPlaneInput,
      ConnectedHostNonempty (raw.run input) := by
    intro input
    change ConnectedHostNonempty
      (if decide (0 < input.val.val.leftVertices +
        input.val.val.rightVertices) then input.val
        else singletonLeftPlaneInput)
    by_cases h : 0 < input.val.val.leftVertices +
        input.val.val.rightVertices
    · simpa [h] using
        (show ConnectedHostNonempty input.val from ⟨h, input.property⟩)
    · have hdummy : ConnectedHostNonempty singletonLeftPlaneInput :=
        singletonConnectedHost.property
      simpa [h] using hdummy
  exact (raw.certifyOutput hcert).transport
    ConnectedHostPlaneInput.routedNonempty (by
      intro input
      apply Subtype.ext
      change (if decide (0 < input.val.val.leftVertices +
          input.val.val.rightVertices) then input.val
          else singletonLeftPlaneInput) =
        input.routedNonempty.val
      by_cases h : 0 < input.val.val.leftVertices +
          input.val.val.rightVertices
      · simp [h, ConnectedHostPlaneInput.routedNonempty]
      · simp [h, ConnectedHostPlaneInput.routedNonempty,
          singletonConnectedHost])

/-- The routing program computes the routed nonempty form of the input. -/
@[simp] theorem ConnectedHostPlaneInput.routedNonemptyProgram_run
    (input : ConnectedHostPlaneInput) :
    ConnectedHostPlaneInput.routedNonemptyProgram.run input =
      input.routedNonempty := rfl

end
end SymPlGH.TwoSorted
