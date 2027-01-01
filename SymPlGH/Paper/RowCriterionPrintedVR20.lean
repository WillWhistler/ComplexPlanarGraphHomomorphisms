module

public import SymPlGH.Paper.ProcedureRowCriterion
public import SymPlGH.Paper.ProcedureOrdinary

/-!
# Step 3 of the procedure in a normal form of either kind

The row criterion (`rowCriterion`) holds in a normal form of either kind. For a block `A` with
a normal form `F` of the nonbipartite kind, read as a bipartite normal form with equal sides
(`NormalForm.toBipartite`), and a choice of one colour in each class (bit vector, index), all
the chosen colours of one magnitude on each side, let `K` be the matrix on the chosen colours
and `U = (K K^* K)/K`. Then two classes lie on one bit vector if and only if their rows of `|K|`
are proportional and their rows of `U` are proportional (`rowCriterion_normalForm`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData

/-- **The row criterion, for a normal form of the nonbipartite kind.** Two classes lie on one
bit vector if and only if their rows of `|K|` are proportional and their rows of
`U = (K K^* K)/K` are proportional. -/
theorem rowCriterion_normalForm {q : ℕ} {A : Fin q → Fin q → ℂ} {F : NormalForm A}
    (C : ClassChoice F.toBipartite) (p p' : (Fin F.bits → Bool) × Fin F.order) :
    ((∃ c : ℂ, ∀ r, (‖classTable C p r‖ : ℂ) = c * ‖classTable C p' r‖) ∧
      ∃ c : ℂ, ∀ r, classPath C p r = c * classPath C p' r) ↔ p.1 = p'.1 :=
  rowCriterion C p p'

end SymPlGH.Paper.Procedure
