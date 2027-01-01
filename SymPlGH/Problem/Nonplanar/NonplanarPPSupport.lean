module

public import SymPlGH.Problem.Nonplanar.NonplanarBlockSupport
public import SymPlGH.Core.MalTsevCompactness

/-!
# Primitive-positive supports of nonplanar functions

At finite type, a fixed power of a realizable function is a common
nonzero scalar on its support. This permits existential projection of
supports without cancellation. Every relation built by conjunction,
variable reindexing and existential projection from supports of actual
functions is again the support of an actual function.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators
open scoped Classical

variable {d arity : ℕ}

/-- Relations generated from supports of actual nonplanar functions
by the three primitive-positive operations. -/
inductive NonplanarPPRelation
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) :
    (arity : ℕ) → ((Fin arity → Fin d) → Prop) → Prop
  | support {arity : ℕ}
      {f : (Fin arity → Fin d) → P.K} :
      NonplanarRealizable L arity f →
      NonplanarPPRelation P L arity
        (fun assignment => f assignment ≠ 0)
  | intersect {arity : ℕ}
      {first second : (Fin arity → Fin d) → Prop} :
      NonplanarPPRelation P L arity first →
      NonplanarPPRelation P L arity second →
      NonplanarPPRelation P L arity
        (fun assignment =>
          first assignment ∧ second assignment)
  | reindex {arity newArity : ℕ}
      {relation : (Fin arity → Fin d) → Prop} :
      NonplanarPPRelation P L arity relation →
      (index : Fin arity → Fin newArity) →
      NonplanarPPRelation P L newArity
        (fun assignment => relation (assignment ∘ index))
  | existsLast {arity : ℕ}
      {relation : (Fin (arity + 1) → Fin d) → Prop} :
      NonplanarPPRelation P L (arity + 1) relation →
      NonplanarPPRelation P L arity
        (fun assignment =>
          ∃ colour : Fin d,
            relation (Fin.snoc assignment colour))

/-- A polymorphism of all actual support relations preserves their
whole primitive-positive closure. This transport uses no finite-frame
assumption and works for any ternary operation. -/
theorem NonplanarPPRelation.preserves_of_preserves_actual
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hbase : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
      PreservesRelation operation
        (fun assignment => f assignment ≠ 0))
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation) :
    PreservesRelation operation relation := by
  induction hrelation with
  | support hf =>
      exact hbase _ _ hf
  | intersect _ _ ihfirst ihsecond =>
      exact ihfirst.inter ihsecond
  | reindex _ index ih =>
      exact ih.reindex index
  | existsLast _ ih =>
      exact ih.existsLast

/-- An index for every actual function, retaining its arity and its
realizability certificate. The index family need not be finite. -/
structure ActualSupportIndex
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) where
  arity : ℕ
  function : (Fin arity → Fin d) → P.K
  actual : NonplanarRealizable L arity function

/-- The relation indexed by an actual nonplanar function. -/
def ActualSupportIndex.relation
    {P : Statement.Presentation d}
    {L : WeightedLanguage P.K d}
    (entry : ActualSupportIndex P L) :
    (Fin entry.arity → Fin d) → Prop :=
  fun assignment => entry.function assignment ≠ 0

/-- The finite-family Mal'tsev theorem, once supplied for actual
supports, yields one operation preserving all actual supports and
their entire primitive-positive closure. The finite-family premise
remains explicit. -/
theorem commonMalTsev_for_nonplanarPP
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfiniteFamily :
      ∀ selected : Finset (ActualSupportIndex P L),
        ∃ operation : Fin d → Fin d → Fin d → Fin d,
          IsMalTsev operation ∧
          ∀ entry ∈ selected,
            PreservesRelation operation entry.relation) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation := by
  obtain ⟨operation, hmal, hall⟩ :=
    commonMalTsev_of_finite_sublanguages
      (fun entry : ActualSupportIndex P L => entry.arity)
      (fun entry => entry.relation) hfiniteFamily
  refine ⟨operation, hmal, ?_⟩
  intro n relation hrelation
  apply hrelation.preserves_of_preserves_actual P L operation
  intro m f hf
  exact hall ⟨m, f, hf⟩

end SymPlGH.Problem
