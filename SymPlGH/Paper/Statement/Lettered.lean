module

public import SymPlGH.Paper.Statement.LiftTransport
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.FiniteType.Evaluators

/-!
# Twinned Hadamard matrices: the dichotomy by finite type

The sheet returned by the structure theorem (Theorem B) in both modes
(`ordinaryStructure`, `sortedStructure`) is a twinned Hadamard matrix
(`isTwinnedHadamard_iff_isSheet`). The dichotomy of a twinned Hadamard matrix by finite type
(`twinned_hadamard_dichotomy`, used for Theorem C) is the pair of terminal theorems in both modes: necessity
(`ordinaryNecessity`, `sortedNecessity`; Section 7 and Section 26 to Section 38) and evaluation (`fp_of_sheet_frt`;
Section 9 to Section 17), with finite type read as finite raw type (`finiteType_iff_ordinaryFRT`,
`finiteTypeBlock_iff_sortedFRT`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

/-- The public problem of a sorted edge is the problem of the bipartite double
of its block. -/
theorem member_sorted {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    (EdgeProblem.sorted F B).member = ⟨l + r, bipartiteDouble F B⟩ := by
  have htab : SymPlGH.TwoSorted.symmetricBlock B =
      fun i j => blockTable (Matrix.of B) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
    funext i j
    unfold SymPlGH.TwoSorted.symmetricBlock
    generalize finSumFinEquiv.symm i = x
    generalize finSumFinEquiv.symm j = y
    cases x <;> cases y <;> rfl
  show (⟨l + r, ⟨F, ⟨SymPlGH.TwoSorted.symmetricBlock B, _⟩⟩⟩ : GHMember) = ⟨l + r, ⟨F, ⟨_, _⟩⟩⟩
  congr 3

theorem isTuringHard_member_sorted {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) :
    IsTuringHard (EdgeProblem.sorted F B).member.2 ↔ IsTuringHard (bipartiteDouble F B) := by
  rw [member_sorted]

theorem hasPolynomialTimeAlgorithm_member_sorted {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) :
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 ↔
      HasPolynomialTimeAlgorithm (bipartiteDouble F B) := by
  rw [member_sorted]

/-- **Twinned Hadamard matrices: finite type gives FP, infinite type gives `#P`-hardness.** The
first clause is for symmetric twinned Hadamard matrices, the second for twinned Hadamard blocks,
whose problem is that of the bipartite double. -/
theorem twinned_hadamard_dichotomy :
    (∀ (q : ℕ) (P : Presentation q), IsTwinnedHadamard P →
      (HasFiniteType P → HasPolynomialTimeAlgorithm P) ∧
      (¬ HasFiniteType P → IsTuringHard P)) ∧
    (∀ (l r : ℕ) (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      IsTwinnedHadamardBlock F B →
      (HasFiniteTypeBlock F B → HasPolynomialTimeAlgorithm (bipartiteDouble F B)) ∧
      (¬ HasFiniteTypeBlock F B → IsTuringHard (bipartiteDouble F B))) := by
  refine ⟨fun q P h => ?_, fun l r F B h => ?_⟩
  · have sheet := (isTwinnedHadamard_iff_isSheet P).1 h
    refine ⟨fun ft => SymPlGH.Paper.FiniteType.fp_of_sheet_frt (S := .ordinary P) sheet
      ((finiteType_iff_ordinaryFRT _).1 ft), fun nft => ?_⟩
    by_contra nh
    exact nft ((finiteType_iff_ordinaryFRT _).2
      (SymPlGH.Hardness.Ordinary.ordinaryNecessity P sheet nh))
  · have sheet := (isTwinnedHadamardBlock_iff_isSheet F B).1 h
    refine ⟨fun ft => (hasPolynomialTimeAlgorithm_member_sorted F B).1
      (SymPlGH.Paper.FiniteType.fp_of_sheet_frt (S := .sorted F B) sheet
        ((finiteTypeBlock_iff_sortedFRT _).1 ft)), fun nft => ?_⟩
    by_contra nh
    exact nft ((finiteTypeBlock_iff_sortedFRT _).2
      (SymPlGH.Hardness.Sorted.sortedNecessity F B sheet
      fun hard => nh ((isTuringHard_member_sorted F B).1 hard)))

end SymPlGH.Paper
