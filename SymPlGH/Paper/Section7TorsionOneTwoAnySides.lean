module

public import SymPlGH.Paper.Section2TwoTerminalsAnySides

/-!
# Corollary 7.4(iii): torsion at one and two terminals on any sides, bipartite kind

In the bipartite kind, finite type of the matrix is finite type of the bipartite block with
that matrix. By Lemma 2.1 in its forms for one and for two terminals, every gadget with one
terminal or with two terminals, on any sides, has a torsion value: the entrywise powers of the
value are values of gadgets with the same sides at the terminals, and they lie on finitely many
lines.

* `sortedEdgeProblem_oneTwoTerminal_torsion`: for the edge problem in sorted mode;
* `FiniteTypeBlock.oneTwoTerminal_torsion`: in the vocabulary of the public statement.

The moments of one side are `normalizedMomentResources_of_sortedFRT`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningTorsion

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly

/-- **Corollary 7.4(iii)**, gadgets: if the edge problem of `B` in sorted mode has finite type,
then every gadget with one terminal or with two terminals, on any sides, has a torsion value. -/
theorem sortedEdgeProblem_oneTwoTerminal_torsion
    (F : PlanarCounting.Statement.ExactFieldPresentation) {l r : ℕ}
    (B : Fin l → Fin r → F.K) (frt : (EdgeProblem.sorted F B).FRT) :
    (∀ (w : Fin 1 → Fin 2), ∀ f ∈ sortedMarkedTensors (Matrix.of B) w, HasTorsionRatios f) ∧
      ∀ (w : Fin 2 → Fin 2), ∀ f ∈ sortedMarkedTensors (Matrix.of B) w, HasTorsionRatios f :=
  ⟨fun w => sorted_oneTerminal_torsion_anySides _ frt w,
    fun w => sorted_twoTerminal_torsion_anySides _ frt w⟩

end SymPlGH.Paper.OpeningTorsion

namespace SymPlGH.Paper

open PlanarCounting.Statement

variable {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R]

/-- **Corollary 7.4(iii)**, gadgets, in the vocabulary of the public statement: if a bipartite
block has finite type, then every gadget with sides with one terminal or with two terminals, on
any sides, has a torsion value. -/
theorem FiniteTypeBlock.oneTwoTerminal_torsion {B : Matrix L R K} (hB : FiniteTypeBlock B) :
    (∀ (sides : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f) ∧
      ∀ (sides : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f :=
  hB.parallelCopies_torsion

end SymPlGH.Paper

end
