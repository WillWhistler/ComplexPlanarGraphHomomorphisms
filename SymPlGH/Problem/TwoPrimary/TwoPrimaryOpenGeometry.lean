module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryClosedAssembly
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary
public import SymPlGH.Problem.Rooted.RootedFamilyDegree
public import Mathlib.Data.Fintype.Sigma
public import PlanarHom.RootedPlanarity

/-!
# Ordered occurrence graph for the open two-primary lift

Each edge is replaced by its positive CRT bundle. Each literal mark
has its own attached clone. The original terminal order is retained
by the thickening and by the rooted attachments.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- The host graph, before attaching any of the literal marks. -/
def base : PlaneInput := G.input.graph.replicateEdgeOccurrences (fun _ => D.period.power)

/-- The vertices of the host graph. -/
abbrev Host := ShoreVertices G.input.graph.val

/-- A projected word is read in its original source label positions. -/
def sourceWord : (v : Host D G) → List (ShoreMark P (shoreSide v))
  | .inl v => D.leftSourceWord G.input v
  | .inr v => D.rightSourceWord G.input v

/-- The attachment sites: a host vertex and a position in its source word. -/
abbrev Site := Σ v : Host D G, Fin (sourceWord D G v).length
/-- The private vertices of an attachment. -/
abbrev Private := Fin 1 ⊕ Fin 2
/-- The vertices of the lifted graph: host vertices and the private vertices of the attachments. -/
abbrev Vertex := Host D G ⊕ (Σ _ : Site D G, Private)
/-- The replicated host edges. -/
abbrev OldEdge := Σ _ : Fin G.input.graph.val.edges.length, Fin D.period.power

/-- The edges of the lifted graph: the replicated host edges and the attachment edges. -/
abbrev Edge := OldEdge D G ⊕
  (Σ _ : Site D G, Fin (2 * D.period.twoPeriod * D.period.power))

/-- The source mark at an attachment site. -/
def label (i : Site D G) : ShoreMark P (shoreSide i.1) :=
  (sourceWord D G i.1).get i.2

/-- The host graph as a multigraph. -/
abbrev original := toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))

/-- The host graph with each edge replicated to the period power. -/
abbrev baseGraph := (original D G).replicateOccurrences (fun _ => D.period.power)

/-- One copy of the source pendant for this occurrence of a mark. -/
def piece (i : Site D G) : RootedGraph Private (Fin (2 * D.period.twoPeriod * D.period.power)) :=
  (D.markedPendant (shoreSide i.1) (label D G i)).code.oriented (shoreSide i.1)

/-- The lifted graph: the replicated host with an attachment at every site. -/
def graph : MultiGraph (Vertex D G) (Edge D G) :=
  (baseGraph D G).attachFamily Sigma.fst (piece D G)

/-- The shore of a vertex of the lifted graph. -/
def side : Vertex D G → Bool
  | .inl v => shoreSide v
  | .inr ⟨i,.inl _⟩ => shoreSide i.1
  | .inr ⟨i,.inr _⟩ => !(shoreSide i.1)

theorem piece_source_side (i : Site D G) (e : Fin (2 * D.period.twoPeriod * D.period.power)) :
    side D G (attachFamilyVertex Sigma.fst i ((piece D G i).src e)) = false := by
  rcases i with ⟨v,k⟩
  cases v <;> simp only [piece,shoreSide,Sum.elim_inl,Sum.elim_inr,VariableRootedBipartiteMacro.oriented,
    Bool.false_eq_true,ite_false,ite_true,RootedBipartiteMacro.toLeftRootedGraph,
    RootedBipartiteMacro.toRightRootedGraph]
  · split <;> rfl
  · rfl

theorem piece_target_side (i : Site D G) (e : Fin (2 * D.period.twoPeriod * D.period.power)) :
    side D G (attachFamilyVertex Sigma.fst i ((piece D G i).dst e)) = true := by
  rcases i with ⟨v,k⟩
  cases v <;> simp only [piece,shoreSide,Sum.elim_inl,Sum.elim_inr,VariableRootedBipartiteMacro.oriented,
    Bool.false_eq_true,ite_false,ite_true,RootedBipartiteMacro.toLeftRootedGraph,
    RootedBipartiteMacro.toRightRootedGraph]
  · rfl
  · split <;> rfl

/-- The lifted graph as a shore occurrence graph. -/
def occurrenceGraph : ShoreOccurrenceGraph (Vertex D G) (Edge D G) where
  graph := graph D G
  side := side D G
  sourceLeft := by
    rintro (e | ⟨i,e⟩)
    · rfl
    · exact piece_source_side D G i e
  targetRight := by
    rintro (e | ⟨i,e⟩)
    · rfl
    · exact piece_target_side D G i e

/-- The ports of the lifted graph, the host ports. -/
def ports : Fin arity ↪ Vertex D G :=
  OrderedPortDrawing.renamedPorts G.ports Sum.inl Sum.inl_injective

/-- Each port of the open geometry is on its colour's side. -/
theorem ports_typed (i : Fin arity) : side D G (ports D G i) = word i := G.typed i

private theorem piece_ordered (i : Site D G) :
    Nonempty (OrderedBoundaryDrawing (rootedPortGraph (piece D G i))) := by
  have plane := (rootedPortEquiv (piece D G i)).planar_iff.mp
    (D.markedPendant (shoreSide i.1) (label D G i)).plane
  obtain ⟨drawing⟩ := plane.exists_rootHalfPlaneDrawing (.inl (0 : Fin 1))
  let swap : C(Plane,Plane) := ⟨Prod.swap,continuous_snd.prodMk continuous_fst⟩
  let out := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing drawing.drawing swap Prod.swap_injective
  refine ⟨OrderedBoundaryDrawing.ofNonnegative out drawing.point_nonneg drawing.curve_pos ?_ ?_⟩
  · intro j
    have zero : j = 0 := Subsingleton.elim _ _
    subst j
    change (drawing.drawing.point (.inl 0)).1 = 0
    rw [drawing.root_zero]
  · intro i j less
    exact (less.ne (Subsingleton.elim _ _)).elim

/-- The open geometry has an ordered port drawing. -/
theorem ordered : Nonempty (OrderedPortDrawing (graph D G) (ports D G)) := by
  obtain ⟨drawing,height,inside,onAxis,order⟩ := G.ordered
  obtain ⟨out,same,strict⟩ := drawing.exists_replicateDrawing_upperHalfPlane height inside
    (fun _ => D.period.power)
  let host : OrderedPortDrawing (baseGraph D G) G.ports :=
    ⟨out,fun v => by rw [same]; exact height v,strict,
      fun i => by rw [same]; exact onAxis i,by rw [same]; exact order⟩
  exact host.nonempty_attachFamily (Sites := Site D G) (fun i => i.1)
    (piece D G) (piece_ordered D G)

/-- Base degrees are the power times the original degrees. -/
theorem base_degree (v : Host D G) :
    (baseGraph D G).degree v = D.period.power * boundaryVertexDegree G.input.graph.val v := by
  let g := G.input.graph.val
  let b := (base D G).val
  let oldValid := Classical.choose G.input.graph.property
  let repeatValid := g.replicateEdgeOccurrences_valid oldValid (fun _ => D.period.power)
  let rename := g.replicatedIncidenceEquiv oldValid (fun _ => D.period.power)
  have transport := (rename.degree_eq v).symm
  change (baseGraph D G).degree v = (toPlanarHomGraph (b.toGraph repeatValid)).degree v at transport
  rw [transport]
  cases v with
  | inl v =>
    refine (b.leftDegree_eq_multigraphDegree repeatValid v).symm.trans ?_
    change (g.replicateEdgeOccurrences (fun _ => D.period.power)).leftDegree v =
      D.period.power * g.leftDegree v
    rw [GraphCode.leftDegree_replicateEdgeOccurrences,Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_comm _ _
  | inr v =>
    refine (b.rightDegree_eq_multigraphDegree repeatValid v).symm.trans ?_
    change (g.replicateEdgeOccurrences (fun _ => D.period.power)).rightDegree v =
      D.period.power * g.rightDegree v
    rw [GraphCode.rightDegree_replicateEdgeOccurrences,Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_comm _ _

/-- Piece degrees are the power times the site degrees. -/
theorem piece_degree (i : Site D G) (v : PUnit ⊕ Private) :
    (piece D G i).degree v =
      D.period.power * ProductPendant.siteDegree D.period.twoPeriod
        (TwoPrimaryPendant.front D.period.twoPeriod (R.shoreGrade (shoreSide i.1) (label D G i))) v := by
  change (VariableRootedBipartiteMacro.oriented ⟨_,
    (TwoPrimaryPendant.markCode D.period (R.shoreGrade (shoreSide i.1) (label D G i))).repeatEdges
      D.period.power⟩ (shoreSide i.1)).degree v = _
  rw [RootedBipartiteMacro.repeatEdges_degree,TwoPrimaryPendant.markCode_degree]

set_option backward.isDefEq.respectTransparency false in
/-- Each interior correction applies to its actual original host. -/
theorem old_degree (v : Host D G) :
    (graph D G).degree (.inl v) =
      D.period.power * (boundaryVertexDegree G.input.graph.val v +
        D.wordCorrection (shoreSide v) (sourceWord D G v)) := by
  classical
  rw [graph,attachFamily_degree_old,base_degree,Nat.mul_add]
  congr 1
  rw [Fintype.sum_sigma,Finset.sum_eq_single v]
  · simp only [ite_true,eq_self,piece_degree,ProductPendant.siteDegree,← Finset.mul_sum]
    congr 1
    unfold wordCorrection label
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (sourceWord D G v)
      (fun mark => 1 + TwoPrimaryPendant.front D.period.twoPeriod (R.shoreGrade (shoreSide v) mark))
  · intro u _ different
    simp [different]
  · simp

/-- Ports carry no source word. -/
theorem port_word (bare : G.UnmarkedTerminals) (i : Fin arity) : sourceWord D G (G.ports i) = [] := by
  cases read : G.ports i with
  | inl v =>
    change D.leftSourceWord G.input v = []
    unfold leftSourceWord
    exact congrArg (List.map (D.sourceLabel false)) (bare.1 v ⟨i,read⟩)
  | inr v =>
    change D.rightSourceWord G.input v = []
    unfold rightSourceWord
    exact congrArg (List.map (D.sourceLabel true)) (bare.2 v ⟨i,read⟩)

/-- For unmarked terminals, each port of the assembled graph has degree the period power times its
    original boundary degree. -/
theorem port_degree (bare : G.UnmarkedTerminals) (i : Fin arity) :
    (graph D G).degree (ports D G i) =
      D.period.power * boundaryVertexDegree G.input.graph.val (G.ports i) := by
  change (graph D G).degree (.inl (G.ports i)) = _
  rw [old_degree,port_word D G bare]
  rfl

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
