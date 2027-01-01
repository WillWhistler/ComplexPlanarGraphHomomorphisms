module

public import SymPlGH.Paper.Blocks
public import SymPlGH.Paper.FiniteType.Tractability
public import SymPlGH.Paper.Statement.Gadget

/-!
# A block of one colour is in FP

A matrix on at most one colour has finite type: every gadget value is a
function on a set of at most one boundary colouring, so the gadget values span
at most two lines (zero and the whole space). By Theorem E, the problem of a
block of the support with a single colour, in particular of an isolated
colour, is in FP.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.RootedRestriction

/-- **A matrix on at most one colour has finite type.** -/
theorem finiteType_of_subsingleton {K C : Type} [Field K] [Fintype C] [Subsingleton C]
    (M : Matrix C C K) : SymPlGH.Paper.FiniteType M := by
  intro n m occ _
  refine ((Set.finite_singleton (⊤ : Submodule K ((Fin n → C) → K))).insert ⊥).subset ?_
  rintro _ ⟨T, -, rfl⟩
  by_cases hT : T = 0
  · left
    rw [hT]
    exact Submodule.span_singleton_eq_bot.2 rfl
  · right
    obtain ⟨d, hd⟩ := Function.ne_iff.1 hT
    refine Set.mem_singleton_iff.2 (eq_top_iff.2 fun f _ => Submodule.mem_span_singleton.2
      ⟨f d / T d, funext fun d' => ?_⟩)
    rw [Subsingleton.elim d' d, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd]

variable {q : ℕ}

/-- **An isolated colour is in FP.** If the block of the support containing
`x` is a single colour, the problem of the block is in FP. -/
theorem hasPolynomialTimeAlgorithm_block_of_isolated (P : Presentation q) (x : Fin q)
    (h : IsIsolatedColour P.denotation.table (supportBlock P.denotation.table x)) :
    HasPolynomialTimeAlgorithm (blockPresentation P x) := by
  obtain ⟨y, hy, -⟩ := h
  have hx : x ∈ supportBlock P.denotation.table x := SimpleGraph.Reachable.refl x
  have hxy : x = y := by
    rw [hy] at hx
    exact hx
  have hset : blockColours P x = {x} := by
    ext z
    rw [mem_blockColours, hy, Finset.mem_singleton, Set.mem_singleton_iff, hxy]
  have hcard : Fintype.card (SubsetColour q (blockColours P x)) = 1 := by
    rw [Fintype.card_coe, hset, Finset.card_singleton]
  have : Subsingleton (Fin (Fintype.card (SubsetColour q (blockColours P x)))) := by
    rw [hcard]
    infer_instance
  exact SymPlGH.Paper.FiniteType.hasPolynomialTimeAlgorithm_of_frt _
    ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 (finiteType_of_subsingleton _))

end SymPlGH.Paper
