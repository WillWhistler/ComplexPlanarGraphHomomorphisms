module

public import SymPlGH.Problem.Nonplanar.NonplanarPrimePurifiedRows
public import SymPlGH.Problem.Nonplanar.NonplanarTypePartitionClasses
public import SymPlGH.Problem.Nonplanar.NonplanarMalTsevTable

/-!
# Structural consequences of square-arity finite type

This bundles the three consequences used by the
finite-type CSP argument: common prime purification and block
orthogonality for every finite family, Type Partition for every
realizable function and prefix, and one Mal'tsev operation on the
whole primitive-positive support closure. The structure contains no
algorithm or external tractability theorem.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d : ℕ}

/-- The exact structural input to a fixed-language finite-type CSP
evaluator theorem. The purification is common to each supplied finite
family; the Mal'tsev operation is common to the entire language. -/
structure FiniteTypeStructuralCertificate
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop where
  primeRows :
    ∀ (I : Type) [Finite I]
      (rowArity : I → ℕ)
      (family : (i : I) →
        (Fin (rowArity i + 1) → Fin d) → P.K),
      (∀ i,
        NonplanarRealizable L (rowArity i + 1) (family i)) →
      ∃ pure : P.K → ℂ,
        IsPrimeGroupPurification P
          (presentationComplexEmbedding P)
          rowArity family pure ∧
        ∀ i (x y : Fin (rowArity i) → Fin d),
          ((∃ scalar : ℂ, scalar ≠ 0 ∧
              ∀ colour : Fin d,
                pure (family i (Fin.snoc x colour)) =
                  scalar * pure (family i (Fin.snoc y colour))) ∨
            ComplexBlockOrthogonal
              (fun colour => pure (family i (Fin.snoc x colour)))
              (fun colour => pure (family i (Fin.snoc y colour)))) ∧
          ((∀ colour : Fin d,
              ‖pure (family i (Fin.snoc x colour))‖ =
                ‖pure (family i (Fin.snoc y colour))‖) ∨
            Disjoint (nonplanarRowSupport (family i) x)
              (nonplanarRowSupport (family i) y))
  typePartition :
    ∀ (front suffix : ℕ)
      (f : (Fin ((front + suffix) + 1) → Fin d) → P.K),
      NonplanarRealizable L ((front + suffix) + 1) f →
      ∀ (a b : Fin front → Fin d),
        let count := finiteClassCount
          (NonplanarExtensionActive f)
          (nonplanarExtensionClass P f)
        {j | 0 < count a j} = {j | 0 < count b j} ∨
          Disjoint {j | 0 < count a j} {j | 0 < count b j}
  commonMalTsev :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation

/-- A single finite projective frame at external arity `d²` proves
all three structural obligations. This has no effectivity claim. -/
theorem WeightedLanguage.finite_type_structural_certificate
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d)) :
    FiniteTypeStructuralCertificate P L where
  primeRows := by
    intro I _ rowArity family hactual
    exact exists_primePurifiedRows P L hfinite
      (presentationComplexEmbedding P) rowArity family hactual
  typePartition := by
    intro front suffix f hf a b
    exact hf.phaseExtensionTypes_partition P L hfinite a b
  commonMalTsev :=
    NonplanarRealizable.commonMalTsev_for_pp P L hfinite

end SymPlGH.Problem
