module

public import SymPlGH.Problem.Binary.BinaryRegularHolantSource
public import SymPlGH.Problem.Binary.BinaryMixedHolantSymmetricPorts

/-!
# A self-loop contraction of a regular symmetric binary signature

Adding one private loop at each vertex realizes the two-port trace.
The loop receives one edge colour and contributes two port incidences.
The exact graph identity lets a hard traced signature supply the
inductive branch for the original signature of arity two larger.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.TwoTerminal (sum_colorings_sum)
open scoped Classical BigOperators

/-- Trace the two extra ports of a symmetric signature. The two loop
colours give the original weight and the original weight plus two. -/
def binaryRegularLoopTrace {K : Type} [Field K]
    (n : ℕ) (f : Statement.Signature K 2) : Statement.Signature K 2 :=
  ⟨n, fun bits =>
    binarySignatureCoordinate f (binaryOneCount bits) +
    binarySignatureCoordinate f (binaryOneCount bits + 2)⟩

/-- The regular loop trace of any binary signature is symmetric. -/
theorem binaryRegularLoopTrace_symmetric {K : Type} [Field K]
    (n : ℕ) (f : Statement.Signature K 2) : IsBinarySymmetric (binaryRegularLoopTrace n f) := by
  intro x y count
  change binarySignatureCoordinate f (binaryOneCount x) +
      binarySignatureCoordinate f (binaryOneCount x + 2) =
    binarySignatureCoordinate f (binaryOneCount y) +
      binarySignatureCoordinate f (binaryOneCount y + 2)
  rw [count]

/-- Add one indexed private loop at each original vertex, keeping
the original edge occurrences in their own summand. -/
def addRegularLoops {V Edge : Type} (graph : MultiGraph V Edge) :
    MultiGraph V (Edge ⊕ V) where
  src := Sum.elim graph.src id
  dst := Sum.elim graph.dst id

private def appendedLoopPortEquiv {V Edge : Type}
    (graph : MultiGraph V Edge) (v : V) :
    GraphVertexPort (addRegularLoops graph) v ≃
      GraphVertexPort graph v ⊕ Bool where
  toFun p := match p with
    | ⟨.inl (.inl edge), hv⟩ => .inl ⟨.inl edge, hv⟩
    | ⟨.inr (.inl edge), hv⟩ => .inl ⟨.inr edge, hv⟩
    | ⟨.inl (.inr _), _⟩ => .inr false
    | ⟨.inr (.inr _), _⟩ => .inr true
  invFun p := match p with
    | .inl ⟨.inl edge, hv⟩ => ⟨.inl (.inl edge), hv⟩
    | .inl ⟨.inr edge, hv⟩ => ⟨.inr (.inl edge), hv⟩
    | .inr false => ⟨.inl (.inr v), rfl⟩
    | .inr true => ⟨.inr (.inr v), rfl⟩
  left_inv := by
    rintro ⟨(edge | edge), hv⟩ <;> rcases edge with (edge | u)
    · rfl
    · have eq : u = v := hv
      subst u
      rfl
    · rfl
    · have eq : u = v := hv
      subst u
      rfl
  right_inv := by
    rintro (⟨(edge | edge), hv⟩ | side)
    · rfl
    · rfl
    · cases side <;> rfl

/-- Adding regular loops raises the degree of every vertex by two. -/
theorem addRegularLoops_degree {V Edge : Type} [Fintype V] [Fintype Edge]
    (graph : MultiGraph V Edge) (v : V) :
    (addRegularLoops graph).degree v = graph.degree v + 2 := by
  rw [← graphVertexPort_card_eq_degree, Fintype.card_congr (appendedLoopPortEquiv graph v),
    Fintype.card_sum, graphVertexPort_card_eq_degree, Fintype.card_bool]

/-- For a regular graph whose degree is the arity of a symmetric binary signature `f`, the
    signature value is the sum over edge assignments of the product over vertices of the coordinate
    of `f` at the number of incident ones. -/
theorem regularSignatureValue_eq_coordinates
    {K V Edge : Type} [Field K] [Fintype V] [Fintype Edge]
    (graph : MultiGraph V Edge) (f : Statement.Signature K 2)
    (regular : ∀ v, graph.degree v = f.arity) (symmetric : IsBinarySymmetric f) :
    graphRegularBinarySignatureValue graph f regular =
      ∑ assignment : Edge → Fin 2, ∏ v : V,
        binarySignatureCoordinate f (binaryMixedHolantIncidentOneCount graph assignment v) := by
  unfold graphRegularBinarySignatureValue
  apply Finset.sum_congr rfl
  intro assignment _
  apply Finset.prod_congr rfl
  intro v _
  let bits : Fin f.arity → Fin 2 :=
    fun port => assignment (graphFactorEdgeAt graph v (Fin.cast (regular v).symm port))
  have count : binaryOneCount bits = binaryMixedHolantIncidentOneCount graph assignment v := by
    rw [binaryMixedHolantIncidentOneCount_eq_binaryOneCount]
    exact binaryOneCount_finCast (regular v) (fun port => assignment (graphFactorEdgeAt graph v port))
  change f.table bits = binarySignatureCoordinate f (binaryMixedHolantIncidentOneCount graph assignment v)
  rw [← count]
  exact symmetric _ _ (binaryOneCount_canonical f.arity _ (binaryOneCount_le_arity bits)).symm

end SymPlGH.GHStatement
