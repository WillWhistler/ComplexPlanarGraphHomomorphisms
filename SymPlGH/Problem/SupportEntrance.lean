module

public import SymPlGH.Problem.SupportMaskPublicAlternative
public import SymPlGH.Problem.SupportSplitInductionBranch
public import SymPlGH.Problem.AtMostOneColour
public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Numerical support at the entrance to planar GH

The support-mask problem forces the component shapes of a nonhard fixed
exact symmetric matrix. A split support gives strictly smaller public
problems over the original coefficient field.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open Classical
open PlanarCounting.Statement
open PlanarHom.RootedRestriction
open PlanarHom.ZeroOneBasicStructure
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open scoped BigOperators

/-- The loopless support graph retains the nonzero entries between
distinct colours. Diagonal entries are tested within its components. -/
abbrev SupportComponent {q : ℕ} (P : Presentation q) :=
  (colorSupport P.interaction.table P.interaction.symmetric).ConnectedComponent

/-- A fully looped clique, a loopless complete bipartite component, or a
single loopless vertex, expressed in the original coefficient field. -/
def BasicSupportShape {C K : Type} [Zero K] (M : C → C → K) : Prop :=
  (Nonempty C ∧ ∀ i j, M i j ≠ 0) ∨
  (∃ side : C → Bool, Function.Surjective side ∧
    ∀ i j, M i j = 0 ↔ side i = side j) ∨
  (Nonempty C ∧ Subsingleton C ∧ ∀ i j, M i j = 0)

private theorem basicMask_iff_supportShape {C K : Type} [Zero K] (M : C → C → K) :
    BasicZeroOneComponent (fun i j => if M i j = 0 then (0 : ℝ) else 1) ↔
      BasicSupportShape M := by
  classical
  have equals_zero (i j : C) :
      (if M i j = 0 then (0 : ℝ) else 1) = 0 ↔ M i j = 0 := by
    by_cases hz : M i j = 0 <;> simp [hz]
  have equals_one (i j : C) :
      (if M i j = 0 then (0 : ℝ) else 1) = 1 ↔ M i j ≠ 0 := by
    by_cases hz : M i j = 0 <;> simp [hz]
  unfold BasicZeroOneComponent BasicSupportShape
  refine or_congr (and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    equals_one i j) (or_congr ?_ ?_)
  · refine exists_congr fun side => and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun j => ?_
    by_cases same : side i = side j
    · simp only [same, ite_true, iff_true]
      exact equals_zero i j
    · simp only [same, ite_false, iff_false]
      exact equals_one i j
  · refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h i j
      exact (equals_zero i j).mp (congrFun (congrFun h i) j)
    · intro h
      funext i j
      exact (equals_zero i j).mpr (h i j)

private theorem rationalSupportReal_entry {q : ℕ} (P : Presentation q)
    (i j : Fin q) :
    (rationalRealLanguage (rationalSupportInteraction P)).matrices 0 i j =
      if P.interaction.table i j = 0 then 0 else 1 := by
  classical
  change ((rationalSupportInteraction P).table i j : ℝ) = _
  by_cases hz : P.interaction.table i j = 0 <;> simp [rationalSupportInteraction, hz]

/-- Failure of a basic support shape gives adaptive hardness of the
literal public problem, for complex as well as real entries. -/
theorem supportRigidity_isTuringHard_of_nonbasic {q : ℕ} (P : Presentation q)
    (hbad : ∃ c : SupportComponent P,
      ¬ BasicSupportShape (fun i j : c.supp => P.interaction.table i.val j.val)) :
    IsTuringHard P := by
  classical
  apply supportMask_isTuringHard_of_mask P
  apply isTuringHard_of_promisedSharpPHard
  apply supportMask_publicPromisedHard_of_nonbasic P
  simp only [rationalSupportReal_entry]
  have support : colorSupport (P.interaction.table : Matrix (Fin q) (Fin q) P.field.K)
        P.interaction.symmetric =
      colorSupport ((rationalRealLanguage (rationalSupportInteraction P)).matrices 0)
        (rationalSupport_real_symmetric P) := by
    ext i j
    change (i ≠ j ∧ P.interaction.table i j ≠ 0) ↔
      (i ≠ j ∧ (rationalRealLanguage (rationalSupportInteraction P)).matrices 0 i j ≠ 0)
    rw [rationalSupportReal_entry]
    by_cases hz : P.interaction.table i j = 0 <;> simp [hz]
  rw [← support]
  exact hbad.imp fun _ h => fun basic => h ((basicMask_iff_supportShape _).mp basic)

/-- Polynomial-time evaluation is equivalent to polynomial-time
evaluation of each exact support block. A parent evaluator answers the
exact orbit-pin queries for each block. -/
theorem supportBlocks_publicFP_iff {q : ℕ} (P : Presentation q) :
    HasPolynomialTimeAlgorithm P ↔
      ∀ c : SupportComponent P,
        HasPolynomialTimeAlgorithm (P.restrictToFinset (supportBlockFinset P c)) := by
  constructor
  · intro algorithm c
    let Q := P.restrictToFinset (supportBlockFinset P c)
    apply hasPolynomialTimeAlgorithm_of_fp_publicValue Q
    exact (supportBlockAllFieldFiniteQuery P c).fp_of_targetFP
      (fp_publicValue_of_algorithm P algorithm)
  · exact supportBlocks_hasPolynomialTimeAlgorithm_of_public P

/-- Zero colours and singletons finish in polynomial time. A nonbasic
support gives hardness, while a split support gives strict descent.
The remaining interaction is zero-free or has two nonempty shores with
precisely its cross-shore entries nonzero. -/
theorem supportEntrance_branchCertificate_or_shape {q : ℕ} (P : Presentation q) :
    GHBranchCertificate ⟨q, P⟩ ∨
      Nonempty (Fin q) ∧
        ((∀ i j, P.interaction.table i j ≠ 0) ∨
          ∃ side : Fin q → Bool, Function.Surjective side ∧
            ∀ i j, P.interaction.table i j = 0 ↔ side i = side j) := by
  classical
  by_cases small : q ≤ 1
  · exact Or.inl (.fp (hasPolynomialTimeAlgorithm_of_domain_le_one P small))
  by_cases bad : ∃ c : SupportComponent P,
      ¬ BasicSupportShape (fun i j : c.supp => P.interaction.table i.val j.val)
  · exact Or.inl (.hard (supportRigidity_isTuringHard_of_nonbasic P bad))
  by_cases split : ∃ c d : SupportComponent P, c ≠ d
  · obtain ⟨c, d, different⟩ := split
    apply Or.inl (supportSplit_branchCertificate P ?_)
    intro x
    by_cases hx : x = c
    · exact ⟨d, hx ▸ different⟩
    · exact ⟨c, hx⟩
  let root : Fin q := ⟨0, by omega⟩
  let graph := colorSupport P.interaction.table P.interaction.symmetric
  let c := graph.connectedComponentMk root
  let lift (i : Fin q) : c.supp := ⟨i, by
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff c i).mpr
    by_contra different
    exact split ⟨_, _, different⟩⟩
  have basic : BasicSupportShape (fun i j : c.supp => P.interaction.table i.val j.val) := by
    by_contra nonbasic
    exact bad ⟨c, nonbasic⟩
  rcases basic with ⟨_, nonzero⟩ |
      ⟨side, onto, entries⟩ | ⟨_, unique, _⟩
  · exact Or.inr ⟨⟨root⟩, Or.inl (fun i j => nonzero (lift i) (lift j))⟩
  · refine Or.inr ⟨⟨root⟩, Or.inr ⟨side ∘ lift, ?_, fun i j => entries (lift i) (lift j)⟩⟩
    intro b
    obtain ⟨i, hi⟩ := onto b
    exact ⟨i.val, hi⟩
  · let second : Fin q := ⟨1, by omega⟩
    have same := congrArg (fun i : c.supp => i.val.val) (unique.allEq (lift root) (lift second))
    exact False.elim (Nat.zero_ne_one same)

end

end SymPlGH.GHStatement
