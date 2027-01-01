module

public import SymPlGH.Problem.VertexPathBlockIncidence
public import SymPlGH.Problem.PinnedGraphReindex
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum

/-!
# Contracting the structural equalities of a split vertex graph

Agreement along the radial spokes and within each block determines
one independent physical colour for each block. The remaining
path links join the classes of adjacent blocks and contribute
their supplied binary tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedVertexPathRefinement.Blocks

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher
open scoped Classical BigOperators Matrix

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E} {D : PlaneDrawing G}
    {radius : ℝ} (T : D.Trimming radius) {order : G.IncidenceOrdering} (B : Blocks order)

/-- Two consecutive positions on the path of a private vertex lie in the same block. -/
def sameBlock (v : V) (e : Fin (order.degree (.inr v)-1)) : Prop :=
  vertexPathBlock (B.size v) (B.total v) (pathSource e) =
    vertexPathBlock (B.size v) (B.total v) (pathTarget e)

/-- The structural edges of the refined graph: the radial stars and the path edges inside a block. -/
def structural : Edge T order → Prop
  | .inl _ => False
  | .inr ⟨.inl _,_⟩ => True
  | .inr ⟨.inr _,.inl _⟩ => True
  | .inr ⟨.inr v,.inr e⟩ => B.sameBlock v e

variable {C K : Type} [CommSemiring K]

/-- Only the links between consecutive distinct blocks use the
supplied tests. A spoke or a link inside one block is ordinary equality. -/
def labels (W : E → Matrix C C K) (test : V → Matrix C C K) :
    Edge T order → Matrix C C K
  | .inl e => W e
  | .inr ⟨.inl _,_⟩ => 1
  | .inr ⟨.inr _,.inl _⟩ => 1
  | .inr ⟨.inr v,.inr e⟩ => if B.sameBlock v e then 1 else test v

/-- Structural edges carry label one. -/
theorem labels_of_structural (W : E → Matrix C C K) (test : V → Matrix C C K)
    (e : Edge T order) (h : B.structural T e) : B.labels T W test e = 1 := by
  rcases e with (e | ⟨i | v,edge⟩)
  · exact h.elim
  · rfl
  · rcases edge with (j | j)
    · rfl
    · exact ite_eq_left h

/-- An assignment agrees along all structural edges. -/
def Agrees (f : Vertex order → C) : Prop :=
  ∀ e : Edge T order, B.structural T e → f ((graph T order).src e) = f ((graph T order).dst e)

/-- Structural edges join vertices of the same block. -/
theorem sameBlock_atEnds (e : Edge T order) (h : B.structural T e) :
    B.atVertex ((graph T order).src e) = B.atVertex ((graph T order).dst e) := by
  rcases e with (e | ⟨i | v,edge⟩)
  · exact h.elim
  · change T.PortAt (.inl i) at edge
    rw [publicSpoke_src (order := order) T,publicSpoke_dst (order := order) T]
    change Sum.inl i = B.atPort edge.val
    exact (B.atPort_terminal T i edge).symm
  · rcases edge with (j | j)
    · rw [privateSpoke_src (order := order) T,privateSpoke_dst (order := order) T]
      exact (B.atPort_atDart (.inr v) j).symm
    · rw [privateLink_src (order := order) T,privateLink_dst (order := order) T]
      exact congrArg (fun s => Sum.inr (⟨v,s⟩ : Σ v, Fin (B.count v))) h

/-- A colouring of blocks agrees along structural edges. -/
theorem agrees_composition (a : B.Vertices → C) : B.Agrees T (a ∘ B.atVertex) :=
  fun e h => congrArg a (B.sameBlock_atEnds T e h)

/-- A colouring agreeing along structural edges factors through the blocks. -/
theorem exists_blockColour (f : Vertex order → C) (agrees : B.Agrees T f) :
    ∃ a : B.Vertices → C, f = a ∘ B.atVertex := by
  have localColour (v : V) :
      ∃ a : Fin (B.count v) → C,
        (fun j => f (.inr ⟨.inr v,j⟩)) = a ∘ vertexPathBlock (B.size v) (B.total v) := by
    apply (vertexPathBlocks_constant (B.size v) (B.total v) (B.positive v) _).mp
    intro e h
    have same := agrees (.inr ⟨.inr v,.inr e⟩) h
    rw [privateLink_src (order := order) T,privateLink_dst (order := order) T] at same
    exact same
  choose a colourAt using localColour
  let read : B.Vertices → C :=
    Sum.elim (fun i => f (boundary order i)) (fun u => a u.1 u.2)
  refine ⟨read,funext fun v => ?_⟩
  rcases v with (p | ⟨i | v,j⟩)
  · obtain ⟨⟨host,idx⟩,rfl⟩ := order.darts.surjective p
    change f (.inl (order.darts ⟨host,idx⟩)) = read (B.atPort (order.darts ⟨host,idx⟩))
    rw [B.atPort_atDart]
    rcases host with i | v
    · let q : T.PortAt (.inl i) := ⟨order.darts ⟨.inl i,idx⟩,order.darts_vertex _⟩
      have arm := agrees (.inr ⟨.inl i,q⟩) trivial
      rw [publicSpoke_src (order := order) T,publicSpoke_dst (order := order) T] at arm
      exact arm.symm
    · have arm := agrees (.inr ⟨.inr v,.inl idx⟩) trivial
      rw [privateSpoke_src (order := order) T,privateSpoke_dst (order := order) T] at arm
      exact arm.symm.trans (congrFun (colourAt v) idx)
  · cases j
    rfl
  · exact congrFun (colourAt v) j

/-- Assignments to the block vertices correspond to agreeing assignments of the refined graph. -/
def agreeingAssignments : (B.Vertices → C) ≃ {f : Vertex order → C // B.Agrees T f} :=
  Equiv.ofBijective (fun a => ⟨a ∘ B.atVertex,B.agrees_composition T a⟩)
    ⟨(fun a b same => funext fun u => by
        have eq := congrFun (congrArg Subtype.val same) (B.representative u)
        simpa only [Function.comp_apply,B.atVertex_representative] using eq),
      (by
        intro f
        obtain ⟨a,ha⟩ := B.exists_blockColour T f.val f.property
        exact ⟨a,Subtype.ext ha.symm⟩)⟩

variable [Fintype V] [Fintype E] [Fintype C]

/-- The product of the class tests along the block boundaries of the private paths. -/
def classLinkProduct (test : V → Matrix C C K) (a : B.Vertices → C) : K :=
  ∏ v : V, ∏ e : Fin (order.degree (.inr v)-1), if B.sameBlock v e then 1 else
    test v (a (B.atDart ⟨.inr v,pathSource e⟩)) (a (B.atDart ⟨.inr v,pathTarget e⟩))

omit [Fintype C] in
private theorem weight_composition (W : E → Matrix C C K) (test : V → Matrix C C K)
    (a : B.Vertices → C) :
    (∏ e : Edge T order, B.labels T W test e (a (B.atVertex ((graph T order).src e)))
      (a (B.atVertex ((graph T order).dst e)))) =
      (∏ e : E, W e (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) * B.classLinkProduct test a := by
  let term (e : Edge T order) :=
    B.labels T W test e (a (B.atVertex ((graph T order).src e)))
      (a (B.atVertex ((graph T order).dst e)))
  have structuralOne (e : Edge T order) (h : B.structural T e) : term e = 1 := by
    dsimp only [term]
    rw [B.labels_of_structural T W test e h,B.sameBlock_atEnds T e h]
    exact Matrix.one_apply_eq _
  change (∏ e : Edge T order, term e) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sum_type]
  congr 1
  have publicLeaves : (∏ i : Fin n, ∏ p : PatchEdge T order (.inl i),
        term (.inr ⟨.inl i,p⟩)) = 1 :=
    Finset.prod_eq_one (fun i _ => Finset.prod_eq_one (fun p _ => structuralOne _ trivial))
  rw [publicLeaves,one_mul]
  unfold classLinkProduct
  apply Finset.prod_congr rfl
  intro v _
  change (∏ e : Fin (order.degree (.inr v)) ⊕ Fin (order.degree (.inr v)-1),
    term (.inr ⟨.inr v,e⟩)) = _
  rw [Fintype.prod_sum_type,show (∏ j : Fin (order.degree (.inr v)),
      term (.inr ⟨.inr v,.inl j⟩)) = 1 from
    Finset.prod_eq_one (fun j _ => structuralOne _ trivial),one_mul]
  apply Finset.prod_congr rfl
  intro e _
  by_cases same : B.sameBlock v e
  · exact (structuralOne (.inr ⟨.inr v,.inr e⟩) same).trans (ite_eq_left same).symm
  · simp only [term,labels,ite_eq_right same,privateLink_src,privateLink_dst,atVertex]

/-- The actual split graph sums once over a physical colour at
each block. It retains exactly the original ordered pins. -/
theorem pinnedPlaneGraphValue_splitBlocks
    (W : E → Matrix C C K) (test : V → Matrix C C K) (pins : Fin n → C) :
    pinnedPlaneGraphValue (graph T order) (B.labels T W test) (boundary order) pins =
      ∑ a : B.Vertices → C, if ∀ i, a (.inl i) = pins i then
        (∏ e, W e (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) * B.classLinkProduct test a
      else 0 := by
  let weight (f : Vertex order → C) :=
    if ∀ i, f (boundary order i) = pins i then
      ∏ e : Edge T order, B.labels T W test e (f ((graph T order).src e)) (f ((graph T order).dst e))
    else 0
  calc
    _ = ∑ f : Vertex order → C, if B.Agrees T f then weight f else 0 := by
      unfold pinnedPlaneGraphValue
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : B.Agrees T f
      · by_cases pinned : ∀ i, f (boundary order i) = pins i <;>
          simp only [ite_eq_left h,weight,pinned,ite_false]
      · obtain ⟨e,fail⟩ := not_forall.mp h
        have testLink := (not_imp.mp fail).1
        have different := (not_imp.mp fail).2
        have zero : B.labels T W test e (f ((graph T order).src e)) (f ((graph T order).dst e)) = 0 := by
          rw [B.labels_of_structural T W test e testLink]
          exact Matrix.one_apply_ne different
        have kills : (∏ e : Edge T order, B.labels T W test e
            (f ((graph T order).src e)) (f ((graph T order).dst e))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) zero
        simp only [weight,ite_eq_right h,kills,ite_self]
    _ = ∑ f : {f : Vertex order → C // B.Agrees T f}, weight f.val :=
      SymPlGH.Core.finite_predicate_sum _ _
    _ = _ := by
      apply Fintype.sum_equiv (B.agreeingAssignments T).symm
      intro f
      obtain ⟨a,rfl⟩ := (B.agreeingAssignments T).surjective f
      simp only [Equiv.symm_apply_apply]
      change weight (a ∘ B.atVertex) = _
      simp only [weight,Function.comp_apply,atVertex_boundary,B.weight_composition T W test a]

end SymPlGH.OrderedVertexPathRefinement.Blocks
