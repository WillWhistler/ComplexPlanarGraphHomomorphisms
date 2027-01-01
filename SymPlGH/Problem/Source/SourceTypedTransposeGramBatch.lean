module

public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.TypedMixedPhysicalAvailabilityGram
public import PlanarHom.PlaneDrawingReverse

/-!
# Typed transpose and Gram adjunctions

A reversed one-edge gadget supplies the transpose at exchanged
endpoint tags. A two-edge path through the selected private domain
then supplies the Gram on the root domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend PlanarHom.FixedGadgetNetwork
open PlanarHom.TypedBipartiteContext
open SymPlGH.Reduction.Exact

open scoped Matrix

variable {C K : Type} [Fintype C] [Field K]
variable {dimension b u dt : ℕ}

theorem reverse_planarEdgeGadget
    {I E : Type} {G : TwoTerminal I E} (planar : TwoTerminal.PlanarEdgeGadget G) :
    TwoTerminal.PlanarEdgeGadget G.reverse := by
  obtain ⟨drawing, outer⟩ := planar
  refine ⟨drawing.reverse, ?_⟩
  have ranges (e : E) : Set.range (drawing.reverse.curve e) = Set.range (drawing.curve e) := by
    exact unitInterval.symm_bijective.surjective.range_comp (drawing.curve e)
  have support : drawing.reverse.support = drawing.support := by
    unfold MultiGraph.PlaneDrawing.support
    rw [show drawing.reverse.point = drawing.point from rfl]
    simp_rw [ranges]
  simpa only [MultiGraph.PlaneDrawing.OuterCofacial, support, show drawing.reverse.point = drawing.point from rfl] using outer

/-- Transposition is one typed planar substitution. An occurrence of
the transpose is replaced by its source edge with exchanged ends. -/
def transposeAppendStructuredFiniteQuery [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (fallback : Fin dt) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => B old y x)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (fun x y => B old y x)) T g} =>
        totalEvaluation (appendOne M (M old)ᵀ) (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    singleFinEdge.reverse (fun _ => old) Fin.elim0
    (reverse_planarEdgeGadget singleFinEdge_planar) M U D B T
      (fun x y => B old y x) fallback ?_ (M old)ᵀ ?_
  · intro x y allowed e
    exact allowed
  · intro x y _ i _ j _
    simp [coloredDomainInteraction, singleFinEdge, MultiGraph.reverse, TwoTerminal.extend]

/-- Gram formed by summing over the colours of the private domain. -/
def restrictedGramTable
    (M : Matrix C C K) (domain : Set C) : Matrix C C K :=
  fun i j => ∑ c : C, indicator domain c * (M i c * M j c)

/-- On the two root colours, the typed path's value is the product
of the rectangular interaction with its transpose. -/
theorem coloredDomainInteraction_eq_restrictedGramTable
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (old rev : Fin b) (leafTag : Fin dt) (transpose : M rev = (M old)ᵀ)
    (i j : C) :
    coloredDomainInteraction crossGramPath ![old, rev] (fun _ : Fin 1 => leafTag)
      M D i j = restrictedGramTable (M old) (D leafTag) i j := by
  unfold coloredDomainInteraction restrictedGramTable
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  simp [crossGramPath, TwoTerminal.reindexInternal,
    MultiGraph.reindex, TwoTerminal.twoEdgePath, TwoTerminal.extend, Fin.prod_univ_succ,
    Equiv.funUnique, Equiv.piUnique, finTwoEquiv, Equiv.ofUnique, transpose]

/-- One path substitution pays the Gram of a placed rectangular
table and its already paid transpose. The two new ends carry the
root tag. The summed private vertex carries the other tag. -/
def restrictedGramAppendStructuredFiniteQuery [Algebra ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old rev : Fin b) (rootTag leafTag : Fin dt)
    (hB : B old rootTag leafTag) (hR : B rev leafTag rootTag)
    (transpose : M rev = (M old)ᵀ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = rootTag ∧ y = rootTag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
        EncodedGraph (appendOne B (fun x y => x = rootTag ∧ y = rootTag)) T g} =>
        totalEvaluation (appendOne M (restrictedGramTable (M old) (D leafTag)))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis
    crossGramPath ![old, rev] (fun _ => leafTag) crossGramPath_planar M U D B T
      (fun x y => x = rootTag ∧ y = rootTag) rootTag ?_
      (restrictedGramTable (M old) (D leafTag)) ?_
  · intro x y h e
    obtain ⟨rfl, rfl⟩ := h
    fin_cases e
    · exact hB
    · exact hR
  · intro x y _ i _ j _
    exact coloredDomainInteraction_eq_restrictedGramTable M D old rev leafTag transpose i j

end SymPlGH.TypedPendant
