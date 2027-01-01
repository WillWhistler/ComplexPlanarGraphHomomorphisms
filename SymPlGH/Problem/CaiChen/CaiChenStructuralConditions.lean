module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBORayLabel

/-!
# Structural collapse of the Cai–Chen conditions

Liu–Meng, Theorem 9.2, states that global Block Orthogonality implies
Type Partition and one common Mal'tsev polymorphism. This module
packages the three semantic conditions at the hypotheses actually
proved here. It does not supply a costed evaluator or a recognition
algorithm.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ}

/-- The semantic conditions used by the complex weighted #CSP
tractability theorem. Type Partition uses faithful names for active
projective row classes. The common operation preserves the entire
generated PP-support closure. -/
structure CaiChenStructuralConditions
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop where
  blockOrthogonal : HasPaperPurifiedBO P L
  typePartition :
    ∀ (n : ℕ)
      (f : (Fin (n + 1) → Fin d) → P.K),
      NonplanarRealizable L (n + 1) f →
      ∃ label : (Fin n → Fin d) → Fin d,
        (∀ first second,
          nonplanarRowVector f first ≠ 0 →
          nonplanarRowVector f second ≠ 0 →
            (label first = label second ↔
              nonplanarRowRayClass P f first =
                nonplanarRowRayClass P f second)) ∧
        CaiChen.IsPrefixTypePartition
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0) label
  commonMalTsev :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (arity : ℕ)
        (relation : (Fin arity → Fin d) → Prop),
        NonplanarPPRelation P L arity relation →
          PreservesRelation operation relation

end SymPlGH.Problem
