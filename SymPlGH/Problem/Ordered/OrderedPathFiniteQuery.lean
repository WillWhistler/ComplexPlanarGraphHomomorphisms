module

public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch

/-!
# Two ordered edges with a prescribed middle domain

The first edge runs from the first root to the private vertex.
The second runs from that vertex to the other root. Both labels
keep their order and prescribed domains in the typed query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteContext
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {C K : Type} [Fintype C] [Field K]
variable {b u dt dimension : ℕ}

/-- Sum the two ordered edge factors over one prescribed middle domain. -/
def restrictedOrderedPath (A B : Matrix C C K) (middle : Set C) : Matrix C C K :=
  fun i j => ∑ c, indicator middle c * (A i c * B c j)

theorem orderedPath_value
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (first next : Fin b) (middle : Fin dt) (i j : C) :
    coloredDomainInteraction crossGramPath ![first, next] (fun _ : Fin 1 => middle)
      M D i j = restrictedOrderedPath (M first) (M next) (D middle) i j := by
  unfold coloredDomainInteraction restrictedOrderedPath
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  simp [crossGramPath, TwoTerminal.reindexInternal,
    MultiGraph.reindex, TwoTerminal.twoEdgePath, TwoTerminal.extend, Fin.prod_univ_succ,
    Equiv.funUnique, Equiv.piUnique, finTwoEquiv, Equiv.ofUnique]

/-- An actual outer-cofacial path supplies this additional edge
table, with both original labels still available. -/
def orderedPathAppendStructuredFiniteQuery [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (first next : Fin b) (left middle right : Fin dt)
    (placedFirst : B first left middle) (placedNext : B next middle right) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = left ∧ y = right)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph
        (appendOne B (fun x y => x = left ∧ y = right)) T g} =>
        totalEvaluation (appendOne M (restrictedOrderedPath (M first) (M next) (D middle)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    crossGramPath ![first, next] (fun _ : Fin 1 => middle) crossGramPath_planar M U D B T
    (fun x y => x = left ∧ y = right) left ?_ _ ?_
  · intro x y h e
    obtain ⟨rfl, rfl⟩ := h
    fin_cases e
    · exact placedFirst
    · exact placedNext
  · intro _ _ _ i _ j _
    exact orderedPath_value M D first next middle i j

/-- The restricted ordered path is the sum over the middle states. -/
theorem restrictedOrderedPath_eq_subtypeSum
    (A B : Matrix C C K) (middle : Set C) [DecidablePred (· ∈ middle)] (i j : C) :
    restrictedOrderedPath A B middle i j = ∑ c : middle, A i c.val * B c.val j := by
  unfold restrictedOrderedPath
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ middle)]
  have inside : (∑ c : middle, indicator middle c.val * (A i c.val * B c.val j)) =
      ∑ c : middle, A i c.val * B c.val j := by
    apply Finset.sum_congr rfl
    intro c _
    simp [indicator, c.property]
  have outside : (∑ c : {x // x ∉ middle}, indicator middle c.val * (A i c.val * B c.val j)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp [indicator, c.property]
  rw [inside, outside, add_zero]

end SymPlGH.TwoSorted
