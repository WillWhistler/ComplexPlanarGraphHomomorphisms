module

public import SymPlGH.Problem.CaiChen.CaiChenGeneratorDecomposition

/-!
# Admissible purification generators

For a finite family of algebraic tables, an admissible generator tuple
is independent modulo roots of unity and factors every occurring
nonzero value into a root of unity times a generator monomial. These
are the finite-value conditions in the purification construction.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {d : ℕ} {I J : Type*} [Fintype J]

/-- Evaluate an integer exponent vector at a finite tuple of units. -/
def generatorMonomial {K : Type*} [CommGroup K]
    (generator : J → K) :
    (J → Multiplicative ℤ) →* K where
  toFun vector := ∏ j : J,
    generator j ^ (Multiplicative.toAdd (vector j))
  map_one' := by simp
  map_mul' first second := by
    change (∏ j : J, generator j ^
        (Multiplicative.toAdd (first j) +
          Multiplicative.toAdd (second j))) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- The field generated over `ℚ` by the table values in a finite
family. Adding zero to the generating set does not change this field. -/
def familyGeneratedField
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K) :
    IntermediateField ℚ P.K :=
  IntermediateField.adjoin ℚ
    {x : P.K | ∃ i assignment,
      x = family i assignment}

/-- The family values lie in the generated field. -/
theorem familyValueGroup_mem_generatedField
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (g : familyValueGroup P rowArity family) :
    ((g : P.Kˣ) : P.K) ∈
      familyGeneratedField P rowArity family := by
  apply Subgroup.closure_induction
    (p := fun u _ => ((u : P.Kˣ) : P.K) ∈
      familyGeneratedField P rowArity family)
    (k := familyValueUnits P rowArity family)
    ?_ ?_ ?_ ?_ g.property
  · intro unit hunit
    obtain ⟨index, assignment, hvalue⟩ := hunit
    apply IntermediateField.subset_adjoin
    exact ⟨index, assignment, hvalue⟩
  · exact one_mem _
  · intro first second _ _ hfirst hsecond
    simpa only [Units.val_mul] using mul_mem hfirst hsecond
  · intro unit _ hunit
    simpa only [Units.val_inv_eq_inv_val] using inv_mem hunit

/-- A finite tuple of generators legal for the values occurring in a
family. Independence is modulo roots of unity; each nonzero table
entry has a torsion-phase factorization. -/
structure AdmissibleGeneratorTuple
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K) where
  generator : J → P.Kˣ
  generator_in_field : ∀ j,
    ((generator j : P.Kˣ) : P.K) ∈
      familyGeneratedField P rowArity family
  independent : ∀ vector : J → Multiplicative ℤ,
    IsOfFinOrder (generatorMonomial generator vector) →
      vector = 1
  spansValues : ∀ i assignment
      (hnonzero : family i assignment ≠ 0),
    ∃ (vector : J → Multiplicative ℤ)
      (phase : P.Kˣ),
      IsOfFinOrder phase ∧
        Units.mk0 (family i assignment) hnonzero =
          phase * generatorMonomial generator vector

/-- Pair a free exponent vector with a torsion phase and evaluate
their product in the coefficient field's unit group. -/
def AdmissibleGeneratorTuple.evaluate
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : AdmissibleGeneratorTuple (J := J)
      P rowArity family) :
    ((J → Multiplicative ℤ) ×
      CommGroup.torsion P.Kˣ) →* P.Kˣ where
  toFun pair := (pair.2 : P.Kˣ) *
    generatorMonomial data.generator pair.1
  map_one' := by simp
  map_mul' first second := by
    simp only [Prod.fst_mul, Prod.snd_mul,
      Subgroup.coe_mul, map_mul]
    ac_rfl

/-- Evaluation at an admissible generator tuple is injective. -/
theorem AdmissibleGeneratorTuple.evaluate_injective
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : AdmissibleGeneratorTuple (J := J)
      P rowArity family) :
    Function.Injective (data.evaluate P rowArity family) := by
  intro first second heq
  let mono := generatorMonomial data.generator
  have hratio : mono (first.1 / second.1) =
      ((second.2 : CommGroup.torsion P.Kˣ) : P.Kˣ) /
        ((first.2 : CommGroup.torsion P.Kˣ) : P.Kˣ) := by
    rw [map_div]
    change mono first.1 / mono second.1 = _
    have h : (first.2 : P.Kˣ) * mono first.1 =
        (second.2 : P.Kˣ) * mono second.1 := heq
    calc
      mono first.1 / mono second.1 =
          (first.2 : P.Kˣ)⁻¹ *
            ((first.2 : P.Kˣ) * mono first.1) /
              mono second.1 := by group
      _ = (first.2 : P.Kˣ)⁻¹ *
            ((second.2 : P.Kˣ) * mono second.1) /
              mono second.1 := by rw [h]
      _ = (second.2 : P.Kˣ) / (first.2 : P.Kˣ) := by
            simp [div_eq_mul_inv, mul_assoc, mul_left_comm]
  have hfinite : IsOfFinOrder (mono (first.1 / second.1)) := by
    rw [hratio]
    exact (second.2 / first.2 : CommGroup.torsion P.Kˣ).property
  have hvector : first.1 = second.1 :=
    div_eq_one.mp (data.independent _ hfinite)
  apply Prod.ext
  · exact hvector
  · apply Subtype.ext
    have h : (first.2 : P.Kˣ) * mono first.1 =
        (second.2 : P.Kˣ) * mono second.1 := heq
    rw [hvector] at h
    exact mul_right_cancel h

/-- Every nonzero value lies in the range of the evaluation. -/
theorem AdmissibleGeneratorTuple.value_mem_evaluate_range
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : AdmissibleGeneratorTuple (J := J)
      P rowArity family)
    (i : I) (assignment : Fin (rowArity i + 1) → Fin d)
    (hnonzero : family i assignment ≠ 0) :
    Units.mk0 (family i assignment) hnonzero ∈
      (data.evaluate P rowArity family).range := by
  obtain ⟨vector, phase, hphase, hfactor⟩ :=
    data.spansValues i assignment hnonzero
  refine ⟨(vector, ⟨phase,
    (CommGroup.mem_torsion phase).mpr hphase⟩), ?_⟩
  simpa only [AdmissibleGeneratorTuple.evaluate,
    MonoidHom.coe_mk, OneHom.coe_mk] using hfactor.symm

/-- All products and inverses of occurring values inherit a unique
free-exponent and torsion-phase decomposition. -/
theorem AdmissibleGeneratorTuple.valueGroup_le_evaluate_range
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : AdmissibleGeneratorTuple (J := J)
      P rowArity family) :
    familyValueGroup P rowArity family ≤
      (data.evaluate P rowArity family).range := by
  change Subgroup.closure (familyValueUnits P rowArity family) ≤ _
  apply (Subgroup.closure_le _).2
  intro unit hunit
  obtain ⟨index, assignment, hvalue⟩ := hunit
  have hnonzero : family index assignment ≠ 0 := by
    rw [← hvalue]
    exact Units.ne_zero unit
  have heq : unit = Units.mk0
      (family index assignment) hnonzero := by
    apply Units.val_injective
    simpa using hvalue
  rw [heq]
  exact data.value_mem_evaluate_range
    P rowArity family index assignment hnonzero

end SymPlGH.Problem
