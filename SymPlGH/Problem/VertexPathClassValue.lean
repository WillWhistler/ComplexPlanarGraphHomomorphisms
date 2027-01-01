module

public import SymPlGH.Problem.VertexPathBlockValue

/-!
# Identifying the classes along a split private path

The class indicators constrain the blocks of each private vertex
to one class. Products of the independent block weights become
the corresponding products at the original private vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedVertexPathRefinement.Blocks

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher
open scoped Classical BigOperators Matrix

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}
    {order : G.IncidenceOrdering} (B : Blocks order)

/-- The original vertex of a block vertex. -/
def collapse : B.Vertices → Fin n ⊕ V := Sum.map id Sigma.fst

/-- Collapsing a dart gives its vertex. -/
theorem collapse_atDart (x : Σ v, Fin (order.degree v)) :
    B.collapse (B.atDart x) = x.1 := by
  rcases x with ⟨i | v,j⟩ <;> rfl

/-- Collapsing a port gives its dart vertex. -/
theorem collapse_atPort (p : E × Bool) : B.collapse (B.atPort p) = G.dartVertex p :=
  (B.collapse_atDart _).trans (order.darts_symm_vertex p)

/-- Collapsing the source of a core edge gives the original source. -/
theorem collapse_coreGraph_src (e : E) : B.collapse (B.coreGraph.src e) = G.src e :=
  B.collapse_atPort (e,false)

/-- Collapsing the target of a core edge gives the original target. -/
theorem collapse_coreGraph_dst (e : E) : B.collapse (B.coreGraph.dst e) = G.dst e :=
  B.collapse_atPort (e,true)

variable {Q K : Type} [CommSemiring K] [Fintype V] [Fintype E] [Fintype Q]

/-- The equality test matrix. -/
def linkTest : Matrix Q Q K := Matrix.of fun a b => if a = b then 1 else 0

/-- A class assignment is constant on the blocks of each vertex. -/
def ConstantClasses (u : (Σ v, Fin (B.count v)) → Q) : Prop :=
  ∀ v i j, u ⟨v,i⟩ = u ⟨v,j⟩

omit [Fintype E] [Fintype Q] in
/-- The class link product is the indicator that the classes are constant along each path. -/
theorem classLinkProduct_eq (pins : Fin n → Q) (u : (Σ v, Fin (B.count v)) → Q) :
    B.classLinkProduct (fun _ => (linkTest : Matrix Q Q K)) (Sum.elim pins u) =
      if B.ConstantClasses u then 1 else 0 := by
  by_cases constant : B.ConstantClasses u
  · rw [ite_eq_left constant]
    apply Finset.prod_eq_one
    intro v _
    apply Finset.prod_eq_one
    intro edge _
    by_cases same : B.sameBlock v edge
    · exact ite_eq_left same
    · simp only [ite_eq_right same,atDart,Sum.elim_inr,linkTest,Matrix.of_apply]
      exact ite_eq_left (constant v _ _)
  · rw [ite_eq_right constant]
    have failure : ∃ (v : V) (e : Fin (order.degree (.inr v)-1)),
        u ⟨v,vertexPathBlock (B.size v) (B.total v) (pathSource e)⟩ ≠
          u ⟨v,vertexPathBlock (B.size v) (B.total v) (pathTarget e)⟩ := by
      by_contra agreement
      apply constant
      intro v
      refine vertexPathBlocks_allEq (B.size v) (B.total v) (B.positive v) (u ⟨v,·⟩) ?_
      intro e
      exact not_not.mp (fun different => agreement ⟨v,e,different⟩)
    obtain ⟨v,e,different⟩ := failure
    have distinct : ¬ B.sameBlock v e :=
      fun same => different (congrArg (u ⟨v,·⟩) same)
    have zero : (if B.sameBlock v e then (1 : K) else linkTest
        (Sum.elim pins u (B.atDart ⟨.inr v,pathSource e⟩))
        (Sum.elim pins u (B.atDart ⟨.inr v,pathTarget e⟩))) = 0 := by
      simp only [atDart,Sum.elim_inr,linkTest,Matrix.of_apply,
        ite_eq_right distinct,ite_eq_right different]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Finset.prod_eq_zero (Finset.mem_univ e) zero)

/-- Class assignments to the vertices correspond to block assignments constant on each vertex. -/
def constantClassesEquiv (positive : ∀ v, 0 < B.count v) :
    (V → Q) ≃ {u : (Σ v, Fin (B.count v)) → Q // B.ConstantClasses u} where
  toFun f := ⟨fun x => f x.1,fun _ _ _ => rfl⟩
  invFun u v := u.val ⟨v,⟨0,positive v⟩⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (funext fun x => u.property x.1 _ x.2)

omit [Fintype E] in
/-- Summing over constant class assignments is summing over vertex colourings. -/
theorem sum_constantClasses (positive : ∀ v, 0 < B.count v) (pins : Fin n → Q)
    (weight : ((Σ v, Fin (B.count v)) → Q) → K) :
    (∑ u : (Σ v, Fin (B.count v)) → Q,
      B.classLinkProduct (fun _ => linkTest) (Sum.elim pins u) * weight u) =
      ∑ f : V → Q, weight (fun x => f x.1) := by
  calc
    _ = ∑ u : (Σ v, Fin (B.count v)) → Q, if B.ConstantClasses u then weight u else 0 := by
      simp only [B.classLinkProduct_eq,ite_mul,one_mul,zero_mul]
    _ = ∑ u : {u : (Σ v, Fin (B.count v)) → Q // B.ConstantClasses u}, weight u.val :=
      SymPlGH.Core.finite_predicate_sum _ _
    _ = _ := by
      exact (Fintype.sum_equiv (B.constantClassesEquiv positive) _ _ (fun _ => rfl)).symm

/-- After the class reads collapse, all original edge occurrences
and the same exposed classes remain, with a product of local weights
at each private vertex. -/
theorem sum_splitClassWeights (positive : ∀ v, 0 < B.count v) (pins : Fin n → Q)
    (W : E → Q → Q → K) (weight : (Σ v, Fin (B.count v)) → Q → K) :
    (∑ u : (Σ v, Fin (B.count v)) → Q,
      let a := Sum.elim pins u
      ((∏ e, W e (a (B.coreGraph.src e)) (a (B.coreGraph.dst e))) *
        B.classLinkProduct (fun _ => linkTest) a) * ∏ x, weight x (u x)) =
      ∑ f : V → Q,
        let a := Sum.elim pins f
        (∏ e, W e (a (G.src e)) (a (G.dst e))) * ∏ v, ∏ i : Fin (B.count v), weight ⟨v,i⟩ (f v) := by
  let term (u : (Σ v, Fin (B.count v)) → Q) :=
    (∏ e, W e (Sum.elim pins u (B.coreGraph.src e)) (Sum.elim pins u (B.coreGraph.dst e))) *
      ∏ x, weight x (u x)
  calc
    _ = ∑ u : (Σ v, Fin (B.count v)) → Q,
        B.classLinkProduct (fun _ => linkTest) (Sum.elim pins u) * term u := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [term]
      ac_rfl
    _ = _ := by
      rw [B.sum_constantClasses positive pins term]
      apply Finset.sum_congr rfl
      intro f _
      have factors : Sum.elim pins (fun (x : Σ v, Fin (B.count v)) => f x.1) =
          (Sum.elim pins f) ∘ B.collapse := by
        funext v
        cases v <;> rfl
      simp only [term,factors,Function.comp_apply,collapse_coreGraph_src,collapse_coreGraph_dst,
        Fintype.prod_sigma]

end SymPlGH.OrderedVertexPathRefinement.Blocks
