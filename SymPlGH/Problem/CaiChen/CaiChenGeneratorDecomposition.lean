module

public import SymPlGH.Problem.CaiChen.CaiChenCoordinatePurification

/-!
# From generator factorization to purification coordinates

The paper's legal generator tuple decomposes each nonzero occurring
value into a root-of-unity phase and integer powers of generators.
After extending those exponents and phases to homomorphisms on the
generated value group, the factorization below implies all the
properties required by the coordinate-purification comparison.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {d n : ℕ} {I J : Type*} [Fintype J]

/-- A generator factorization on the entire generated value group.
The construction of the two homomorphisms from their values on the
original finite tables is a separate existence theorem. -/
structure GeneratorDecomposition
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K) where
  generator : J → P.Kˣ
  exponent : familyValueGroup P rowArity family →*
    (J → Multiplicative ℤ)
  phase : familyValueGroup P rowArity family →* P.Kˣ
  phase_finiteOrder : ∀ g, IsOfFinOrder (phase g)
  factorization : ∀ g : familyValueGroup P rowArity family,
    (g : P.Kˣ) = phase g *
      ∏ j : J,
        (generator j) ^
          (Multiplicative.toAdd (exponent g j))

theorem GeneratorDecomposition.exponent_eq_one_of_finiteOrder
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : GeneratorDecomposition (J := J)
      P rowArity family)
    (g : familyValueGroup P rowArity family)
    (hfinite : IsOfFinOrder g) :
    data.exponent g = 1 := by
  funext j
  exact ((data.exponent.isOfFinOrder hfinite).apply j).eq_one'

theorem GeneratorDecomposition.phase_eq_source_of_exponent_one
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : GeneratorDecomposition (J := J)
      P rowArity family)
    (g : familyValueGroup P rowArity family)
    (hexponent : data.exponent g = 1) :
    data.phase g = (g : P.Kˣ) := by
  have hfactor := data.factorization g
  rw [hexponent] at hfactor
  simpa using hfactor.symm

/-- The kernel of the exponent map is torsion. -/
theorem GeneratorDecomposition.exponent_kernel_torsion
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : GeneratorDecomposition (J := J)
      P rowArity family)
    (g : familyValueGroup P rowArity family)
    (hexponent : data.exponent g = 1) :
    IsOfFinOrder g := by
  have hphase := data.phase_finiteOrder g
  obtain ⟨order, horder, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp hphase
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨order, horder, ?_⟩
  apply Subtype.ext
  simpa only [Subgroup.coe_pow, Subgroup.coe_one,
    ← data.phase_eq_source_of_exponent_one
      P rowArity family g hexponent] using hpow

/-- A generator factorization supplies the exponent, phase and
torsion properties of the printed purification character. -/
noncomputable def GeneratorDecomposition.toCoordinateData
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : GeneratorDecomposition (J := J)
      P rowArity family) :
    PurificationCoordinateData (J := J) P rowArity family where
  exponent := data.exponent
  phase := (Units.map
      (presentationComplexEmbedding P).toMonoidHom).comp data.phase
  exponent_kernel_torsion :=
    data.exponent_kernel_torsion P rowArity family
  phase_finiteOrder := fun g =>
    (Units.map
      (presentationComplexEmbedding P).toMonoidHom).isOfFinOrder
        (data.phase_finiteOrder g)
  phase_preservesRoots := by
    intro g ⟨order, horder, hfieldPow⟩
    have hgroupPow : g ^ order = 1 := by
      apply Subtype.ext
      apply Units.val_injective
      simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
        Subgroup.coe_one, Units.val_one] using hfieldPow
    have hfinite : IsOfFinOrder g :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨order, horder, hgroupPow⟩
    have hexponent := data.exponent_eq_one_of_finiteOrder
      P rowArity family g hfinite
    have hphase := data.phase_eq_source_of_exponent_one
      P rowArity family g hexponent
    simp [hphase]

end SymPlGH.Problem
