module

public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.TypedPendantInterpolation

/-!
# Series powers of a paid return

A typed two-edge path sums one intermediate colour on the
selected shore. Iteration pays all positive series powers while
retaining both the original block and the fixed return label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom PlanarHom.PrescribedDomains PlanarHom.TypedBipartiteContext PlanarHom.TypedGadgetAppend
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- The exact two-table series sum over a prescribed intermediate domain. -/
def restrictedSeriesTable (A B : Matrix C C K) (domain : Set C) : Matrix C C K :=
  fun i j => ∑ x, indicator domain x * (A i x * B x j)

/-- Summing only over the prescribed domain gives the same entry. -/
theorem restrictedSeriesTable_apply (A B : Matrix C C K) (domain : Set C)
    (i j : C) : restrictedSeriesTable A B domain i j = ∑ x : domain, A i x.val * B x.val j := by
  unfold restrictedSeriesTable
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ domain)]
  have inDom (x : domain) : indicator (R := K) domain x.val = 1 := ite_eq_left x.property
  have outside (x : {x : C // x ∉ domain}) : indicator (R := K) domain x.val = 0 := ite_eq_right x.property
  simp only [inDom, outside, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

theorem coloredDomainInteraction_eq_seriesTable {bt dt : ℕ}
    (M : Fin bt → Matrix C C K) (D : Fin dt → Set C) (i j : Fin bt) (tag : Fin dt) (a b : C) :
    coloredDomainInteraction crossGramPath ![i, j] (fun _ : Fin 1 => tag) M D a b =
      restrictedSeriesTable (M i) (M j) (D tag) a b := by
  unfold coloredDomainInteraction restrictedSeriesTable
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  simp [crossGramPath, TwoTerminal.reindexInternal, MultiGraph.reindex, TwoTerminal.twoEdgePath,
    TwoTerminal.extend, Fin.prod_univ_succ, Equiv.funUnique, Equiv.piUnique, finTwoEquiv, Equiv.ofUnique]

/-- Append the typed series product of two paid labels through a
prescribed intermediate domain. All previous labels are retained. -/
def restrictedSeriesAppendStructuredFiniteQuery [Algebra ℚ K]
    {dim bt ut dt : ℕ}
    (basis : Module.Basis (Fin dim) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (left right : Fin bt) (s m t : Fin dt) (leftPlaced : B left s m) (rightPlaced : B right m t) :
    let allowed (x y : Fin dt) := x = s ∧ y = t
    let A := restrictedSeriesTable (M left) (M right) (D m)
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B allowed) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B allowed) T g} =>
        totalEvaluation (appendOne M A) (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  dsimp only
  refine coloredAppendStructuredFiniteQuery_on_domains basis crossGramPath ![left,right]
    (fun _ => m) crossGramPath_planar M U D B T (fun x y => x = s ∧ y = t) s ?_ _ ?_
  · intro x y allowed e
    obtain ⟨rfl,rfl⟩ := allowed
    fin_cases e
    · exact leftPlaced
    · exact rightPlaced
  · intro _ _ _ i _ j _
    exact coloredDomainInteraction_eq_seriesTable M D left right m i j

end SymPlGH.TypedPendant

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open PlanarHom.PrescribedDomains PlanarHom.TypedGadgetAppend PlanarHom.TypedBipartiteContext
open SymPlGH.TypedPendant
open scoped Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable {D : TwinPhaseCompletionData F l r c d} {tag : Fin 2}
variable {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary
