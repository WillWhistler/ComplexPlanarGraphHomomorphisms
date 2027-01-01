module

public import SymPlGH.Problem.Ordered.OrderedVertexPathRefinement
public import SymPlGH.Problem.VertexPathBlocks

/-!
# Incidences of prescribed blocks on an ordered refinement

Each original dart belongs to the block containing its inward
site. The projected core retains the original edge occurrences,
and the degree of a private block is its exact number of sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedVertexPathRefinement

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher
open scoped Classical BigOperators

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E} {D : PlaneDrawing G}
    {radius : ℝ} (T : D.Trimming radius) (order : G.IncidenceOrdering)

/-- `Site order v` is finite. -/
instance siteFintype (v : Fin n ⊕ V) : Fintype (Site order v) := by
  cases v <;> unfold Site <;> infer_instance

/-- `PatchEdge T order v` is finite. -/
instance patchEdgeFintype [Fintype E] (v : Fin n ⊕ V) :
    Fintype (PatchEdge T order v) := by
  cases v
  · unfold PatchEdge PlaneDrawing.Trimming.PortAt
    infer_instance
  · unfold PatchEdge
    infer_instance

/-- The nonempty consecutive incidence blocks at each private vertex. -/
structure Blocks where
  count : V → ℕ
  size : ∀ v, Fin (count v) → ℕ
  total : ∀ v, (∑ i, size v i) = order.degree (.inr v)
  positive : ∀ v i, 0 < size v i

namespace Blocks

variable {order} (B : Blocks order)

/-- The vertices of the block graph: the ports and the blocks of each private vertex. -/
abbrev Vertices := Fin n ⊕ (Σ v, Fin (B.count v))

/-- The block vertex at a dart. -/
def atDart : (Σ v, Fin (order.degree v)) → B.Vertices
  | ⟨.inl i,_⟩ => .inl i
  | ⟨.inr v,j⟩ => .inr ⟨v,vertexPathBlock (B.size v) (B.total v) j⟩

/-- The block vertex at an edge end. -/
def atPort (p : E × Bool) : B.Vertices := B.atDart (order.darts.symm p)

/-- The block of the port of a dart is the block of that dart. -/
@[simp] theorem atPort_atDart (v : Fin n ⊕ V) (j : Fin (order.degree v)) :
    B.atPort (order.darts ⟨v,j⟩) = B.atDart ⟨v,j⟩ := by
  simp only [atPort,Equiv.symm_apply_apply]

/-- A port at a terminal lies in that terminal's block. -/
theorem atPort_terminal (i : Fin n) (p : T.PortAt (.inl i)) :
    B.atPort p.val = .inl i := by
  have host : (order.darts.symm p.val).1 = .inl i :=
    (order.darts_symm_vertex p.val).trans p.property
  unfold atPort
  rcases h : order.darts.symm p.val with ⟨v,j⟩
  rw [h] at host
  change v = .inl i at host
  subst v
  rfl

/-- The block vertex of a vertex of the refined graph. -/
def atVertex : Vertex order → B.Vertices
  | .inl p => B.atPort p
  | .inr ⟨.inl i,_⟩ => .inl i
  | .inr ⟨.inr v,j⟩ => B.atDart ⟨.inr v,j⟩

/-- The boundary vertex of terminal `i` lies in block `i`. -/
@[simp] theorem atVertex_boundary (i : Fin n) :
    B.atVertex (boundary order i) = .inl i := rfl

/-- Each block has a representative at its first inward site. -/
def representative : B.Vertices → Vertex order
  | .inl i => boundary order i
  | .inr ⟨v,i⟩ =>
      .inr ⟨.inr v,vertexPathBlockIndex (B.size v) (B.total v) ⟨i,⟨0,B.positive v i⟩⟩⟩

/-- The representative of a block lies in that block. -/
theorem atVertex_representative (u : B.Vertices) : B.atVertex (B.representative u) = u := by
  rcases u with i | ⟨v,i⟩
  · rfl
  · simp only [representative,atVertex,atDart,vertexPathBlock_at]

/-- The core graph on the block vertices. -/
def coreGraph : MultiGraph B.Vertices E where
  src e := B.atPort (e,false)
  dst e := B.atPort (e,true)

/-- Each core dart starts at its port block. -/
theorem coreGraph_dartVertex (a : E × Bool) : B.coreGraph.dartVertex a = B.atPort a := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- Each private core vertex has degree its block size. -/
theorem coreGraph_private_degree [Fintype E] (v : V) (i : Fin (B.count v)) :
    B.coreGraph.selectedDegree Finset.univ (.inr ⟨v,i⟩) = B.size v i := by
  rw [MultiGraph.degree_eq_dartCard]
  let _ : DecidablePred (fun d : E × Bool => B.coreGraph.dartVertex d = .inr ⟨v,i⟩) :=
    fun _ => Classical.propDecidable _
  let port (j : Fin (B.size v i)) :=
    order.darts ⟨.inr v,vertexPathBlockIndex (B.size v) (B.total v) ⟨i,j⟩⟩
  have incident (j : Fin (B.size v i)) : B.coreGraph.dartVertex (port j) = .inr ⟨v,i⟩ := by
    simp only [port,coreGraph_dartVertex,atPort_atDart,atDart,vertexPathBlock_at]
  let e : Fin (B.size v i) ≃ B.coreGraph.VertexDarts (.inr ⟨v,i⟩) :=
    Equiv.ofBijective (fun j => ⟨port j,incident j⟩) ⟨?_,?_⟩
  · exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  · intro a b same
    have portEq : port a = port b :=
      congrArg (fun p : B.coreGraph.VertexDarts (.inr ⟨v,i⟩) => p.val) same
    have ab := (Sigma.ext_iff.mp (order.darts.injective portEq)).2
    have eq := (vertexPathBlockIndex (B.size v) (B.total v)).injective (eq_of_heq ab)
    exact eq_of_heq (Sigma.ext_iff.mp eq).2
  · rintro ⟨a,ha⟩
    obtain ⟨⟨old,j⟩,rfl⟩ := order.darts.surjective a
    rw [coreGraph_dartVertex,atPort_atDart] at ha
    rcases old with t | w
    · cases ha
    · have eq : w = v := congrArg Sigma.fst (Sum.inr.inj ha)
      subst w
      have same : vertexPathBlock (B.size v) (B.total v) j = i :=
        eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj ha)).2
      obtain ⟨⟨u,a⟩,atDart⟩ := (vertexPathBlockIndex (B.size v) (B.total v)).surjective j
      rw [← atDart,vertexPathBlock_at] at same
      subst u
      exact ⟨a,Subtype.ext (congrArg (fun x => order.darts ⟨.inr v,x⟩) atDart)⟩

/-- A private spoke starts at its path vertex. -/
theorem privateSpoke_src (v : V) (j : Fin (order.degree (.inr v))) :
    (graph T order).src (.inr ⟨.inr v,.inl j⟩) = .inr ⟨.inr v,j⟩ := rfl

/-- A private spoke ends at its dart. -/
theorem privateSpoke_dst (v : V) (j : Fin (order.degree (.inr v))) :
    (graph T order).dst (.inr ⟨.inr v,.inl j⟩) = .inl (order.darts ⟨.inr v,j⟩) := rfl

/-- A public spoke starts at its boundary vertex. -/
theorem publicSpoke_src (i : Fin n) (p : T.PortAt (.inl i)) :
    (graph T order).src (.inr ⟨.inl i,p⟩) = boundary order i := rfl

/-- A public spoke ends at its port. -/
theorem publicSpoke_dst (i : Fin n) (p : T.PortAt (.inl i)) :
    (graph T order).dst (.inr ⟨.inl i,p⟩) = .inl p.val := rfl

/-- A private link starts at the path source of its index. -/
theorem privateLink_src (v : V) (j : Fin (order.degree (.inr v)-1)) :
    (graph T order).src (.inr ⟨.inr v,.inr j⟩) = .inr ⟨.inr v,pathSource j⟩ := rfl

/-- A private link ends at the path target of its index. -/
theorem privateLink_dst (v : V) (j : Fin (order.degree (.inr v)-1)) :
    (graph T order).dst (.inr ⟨.inr v,.inr j⟩) = .inr ⟨.inr v,pathTarget j⟩ := rfl

end Blocks
end SymPlGH.OrderedVertexPathRefinement
