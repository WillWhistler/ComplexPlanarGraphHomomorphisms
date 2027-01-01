module

public import SymPlGH.Evaluation.Ordinary.Normal
public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Paper.OddMomentBraidCommutingSlices

/-!
# Printed statements of Section 17, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `theorem_17_1_printed`: Theorem 17.1 (a nonzero odd moment).
* `lemma_17_4_printed`: Lemma 17.4 (the braid relation).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-! ### Theorem 17.1 -/

section OddMoment

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Ordinary SymPlGH.Hardness.Ordinary

/-- **Theorem 17.1 (a nonzero moment at an odd degree: in FP)**, as printed: a twinned Hadamard matrix of the
nonbipartite kind (an ordinary lift of the edge) of finite type with a moment at an odd degree that
is not zero has its problem in FP. -/
theorem theorem_17_1_printed {q : ℕ} (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (finite : EdgeProblem.FRT (.ordinary P))
    (odd : ¬ OddMomentsVanish (normalizeLift L)) : HasPolynomialTimeAlgorithm P :=
  hasPolynomialTimeAlgorithm_of_oddMoment SymPlGH.Paper.FiniteType.typedParityEvaluation P L finite odd

end OddMoment

/-! ### Lemma 17.4 -/

section Braid

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Paper.OddMoment

/-- **Lemma 17.4 (the Yang–Baxter relation of the four-cycle)**, as printed. For a symmetric Hadamard matrix with unit
diagonal (`TriangleData`) whose slices commute, the four-cycle passes the colour wire on either
side: the braid relation holds in both naturality forms. -/
theorem lemma_17_4_printed {n : ℕ} (D : TriangleData n)
    (comm : ∀ a b : Fin n, Commute (D.U a) (D.U b)) :
    PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
        ((structuralAlphabet D).read StructuralGen.four) ∧
      NaturalLeft (structuralAlphabet D) (structuralCross D)
        ((structuralAlphabet D).read StructuralGen.four) (.letter ()) :=
  ⟨braid_passageNatural_of_commute D comm, braid_naturalLeft_of_commute D comm⟩

end Braid

end SymPlGH.Paper.PrintedFirstB
