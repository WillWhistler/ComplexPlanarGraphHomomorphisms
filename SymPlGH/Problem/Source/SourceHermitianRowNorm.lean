module

public import SymPlGH.Problem.Ordered.OrderedPathFiniteQuery
public import SymPlGH.Problem.TypedPendantFiniteQuery
public import SymPlGH.Problem.Source.SourceCostedYParallel

/-!
# The pendant squared row norm

Two parallel directed edges carry an original row label and its
conjugate. Their private endpoint is then summed over its declared
domain. The resulting unary retains the original binary palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend PlanarHom.TypedBipartiteContext
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {C K : Type} [Fintype C] [Field K]
variable {b u dt dimension : ℕ}

/-- The actual finite squared-row-norm table when the companion
binary realizes complex conjugation. -/
def restrictedRowNormSquared (A V : Matrix C C K) (columns : Set C) (i : C) : K :=
  ∑ c, (A i c * V i c) * indicator columns c

theorem normSquared_parallel_value
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (first other : Fin b) (A : Matrix C C K) (hA : A = fun i j => M first i j * M other i j)
    (tag : Fin 0 → Fin dt) (i j : C) :
    coloredDomainInteraction rightParallelTwoFin ![first, other] tag M D i j = A i j := by
  rw [hA]
  simp [coloredDomainInteraction, rightParallelTwoFin, TwoTerminal.parallelEdges,
    TwoTerminal.reindexInternal, MultiGraph.reindex, TwoTerminal.extend, Fin.prod_univ_succ,
    Equiv.sumCongr]

variable [Algebra ℚ K]

/-- Two paid placed labels supply the row-norm unary by a parallel
pair followed by a pendant. Each private vertex remains in its
specified middle domain. -/
def restrictedRowNormSquaredAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (first other : Fin b) (rowTag colTag : Fin dt)
    (firstPlaced : B first rowTag colTag) (otherPlaced : B other rowTag colTag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B (appendOne T (· = rowTag))))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B (appendOne T (· = rowTag)) g} =>
        totalEvaluation M
          (extendedUnaries (appendOne U (restrictedRowNormSquared (M first) (M other) (D colTag))) D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let prod : Matrix C C K := fun i j => M first i j * M other i j
  let cross : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = colTag
  let rowPolicy : Fin dt → Prop := (· = rowTag)
  let M' := appendOne M prod
  let B' := appendOne B cross
  let T' := appendOne T rowPolicy
  let norm := restrictedRowNormSquared (M first) (M other) (D colTag)
  let label := Fin.last b
  have pay := coloredAppendStructuredFiniteQuery_on_domains basis
    rightParallelTwoFin ![first, other] Fin.elim0 rightParallelTwoFin_planar M U D B T
    cross rowTag (by
      intro x y h e
      obtain ⟨rfl, rfl⟩ := h
      fin_cases e
      · exact firstPlaced
      · exact otherPlaced) prod
    (fun _ _ _ i _ j _ => normSquared_parallel_value M D first other prod rfl _ i j)
  have sumValue : SymPlGH.TypedPendant.unaryTable M' D label colTag = norm := by
    funext i
    change (∑ y, M' label i y * indicator (D colTag) y) =
      ∑ y, (M first i y * M other i y) * indicator (D colTag) y
    have read : M' label = prod := appendOne_aux M prod
    rw [read]
  have pendant := SymPlGH.TypedPendant.structuredFiniteQuery basis
    M' U D B' T label rowTag colTag
    (by simp [B', label, appendOne_aux, cross])
  rw [sumValue] at pendant
  let cast : Fin b → Fin (b + 1) := fun i => Fin.castAdd 1 i
  have keep (i : Fin b) (x y : Fin dt) : B i x y → B' (cast i) x y := by
    simpa only [cast, B', appendOne_old] using (id : B i x y → B i x y)
  have induce := domainBinaryRelabelStructuredFiniteQuery basis cast M'
    (appendOne U norm) (fun _ => 1) D B B' T' keep
  have oldLabels : M' ∘ cast = M := funext (fun _ => appendOne_old _ _ _)
  rw [oldLabels] at induce
  exact pay.comp (pendant.comp induce)

omit [Algebra ℚ K] in
/-- If `V` embeds to the conjugate of `A`, the restricted squared row norm embeds as the sum of
    squared moduli of the row entries on the columns. -/
theorem embed_restrictedRowNormSquared
    (A V : Matrix C C K) (columns : Set C) [DecidablePred (· ∈ columns)]
    (embed : K →+* ℂ) (same : ∀ i j, embed (V i j) = star (embed (A i j))) (i : C) :
    embed (restrictedRowNormSquared A V columns i) =
      (((∑ c : columns, ‖embed (A i c.val)‖ ^ 2) : ℝ) : ℂ) := by
  have asPath : restrictedRowNormSquared A V columns i = restrictedOrderedPath A Vᵀ columns i i := by
    unfold restrictedRowNormSquared restrictedOrderedPath
    apply Finset.sum_congr rfl
    intro c _
    change (A i c * V i c) * indicator columns c = indicator columns c * (A i c * V i c)
    exact mul_comm _ _
  rw [asPath, restrictedOrderedPath_eq_subtypeSum, map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c _
  change embed (A i c.val * V i c.val) = _
  rw [map_mul, same]
  simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (embed (A i c.val))

end SymPlGH.TwoSorted
