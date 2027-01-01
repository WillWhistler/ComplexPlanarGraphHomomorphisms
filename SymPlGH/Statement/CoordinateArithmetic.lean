module

public import SymPlGH.Statement.CoordinateHeight

/-!
# Finite rational arithmetic for a fixed coefficient presentation

An arbitrary element of the presented field is represented by its tuple of
rational coordinates. The multiplication table of a rational basis is a
fixed finite array of rational structure constants. This module identifies
field multiplication with a bilinear rational expression using that array;
the expression can later be compiled from integer/rational bit operations.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical

/-- Multiplication table entry for two basis vectors, in one output
coordinate. The entire table is finite once the presentation is fixed. -/
noncomputable def Presentation.structureCoeff {d : ℕ}
    (P : Presentation d) (i j k : Fin P.dimension) : ℚ :=
  P.coordinates (P.basisVector j * P.basisVector k) i

/-- All structure constants form a fixed finite rational family for one
presentation. -/
noncomputable def Presentation.structureValues {d : ℕ}
    (P : Presentation d) : Finset ℚ := by
  classical
  exact Finset.univ.image
    (fun triple : Fin P.dimension × Fin P.dimension ×
        Fin P.dimension =>
      P.structureCoeff triple.1 triple.2.1 triple.2.2)

/-- Every structure coefficient is among the structure values. -/
theorem Presentation.structureCoeff_mem_structureValues {d : ℕ}
    (P : Presentation d) (i j k : Fin P.dimension) :
    P.structureCoeff i j k ∈ P.structureValues := by
  classical
  unfold Presentation.structureValues
  apply Finset.mem_image.mpr
  exact ⟨⟨i, j, k⟩, Finset.mem_univ _, rfl⟩

/-- Left multiplication by an arbitrary field element is the rational
linear combination of left multiplication by the basis vectors. -/
theorem Presentation.mulCoeff_eq_structure_sum {d : ℕ}
    (P : Presentation d) (a : P.K)
    (i k : Fin P.dimension) :
    P.mulCoeff a i k =
      ∑ j : Fin P.dimension,
        P.coordinates a j * P.structureCoeff i j k := by
  calc
    P.mulCoeff a i k =
        P.coordinates (P.basisVector k * a) i := by
      simp [Presentation.mulCoeff, mul_comm]
    _ = ∑ j : Fin P.dimension,
          P.coordinates a j *
            P.mulCoeff (P.basisVector k) i j :=
      P.coordinates_mul (P.basisVector k) a i
    _ = ∑ j : Fin P.dimension,
          P.coordinates a j * P.structureCoeff i j k := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Presentation.mulCoeff,
        Presentation.structureCoeff, mul_comm]

/-- The bilinear expression on rational coordinate vectors. Its loop
bounds depend only on the fixed presentation dimension. -/
noncomputable def Presentation.coordinateMul {d : ℕ}
    (P : Presentation d)
    (left right : Fin P.dimension → ℚ) :
    Fin P.dimension → ℚ :=
  fun i =>
    ∑ j : Fin P.dimension,
      ∑ k : Fin P.dimension,
        left j * right k * P.structureCoeff i j k

/-- Exact agreement between rational-vector multiplication and field
multiplication under the chosen presentation. -/
theorem Presentation.coordinates_mul_eq_coordinateMul {d : ℕ}
    (P : Presentation d) (a b : P.K) :
    P.coordinates (a * b) =
      P.coordinateMul (P.coordinates a) (P.coordinates b) := by
  funext i
  rw [P.coordinates_mul a b i]
  simp_rw [P.mulCoeff_eq_structure_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Pointwise addition of rational coordinates is field addition. -/
theorem Presentation.coordinates_add_eq {d : ℕ}
    (P : Presentation d) (a b : P.K) :
    P.coordinates (a + b) =
      fun i => P.coordinates a i + P.coordinates b i := by
  funext i
  exact congrFun (map_add P.coordinates a b) i

/-- Pointwise negation of rational coordinates is field negation. -/
theorem Presentation.coordinates_neg_eq {d : ℕ}
    (P : Presentation d) (a : P.K) :
    P.coordinates (-a) =
      fun i => -(P.coordinates a i) := by
  funext i
  exact congrFun (map_neg P.coordinates a) i

/-- A common height bound for the entries of one rational coordinate
vector. The extra unit makes the bound positive even in dimension zero. -/
noncomputable def Presentation.coordinateHeight {d : ℕ}
    (P : Presentation d) (vector : Fin P.dimension → ℚ) : ℕ :=
  1 + Finset.univ.sup (fun i => ratHeight (vector i))

/-- The height of each coordinate is at most the coordinate height of the vector. -/
theorem Presentation.ratHeight_le_coordinateHeight {d : ℕ}
    (P : Presentation d) (vector : Fin P.dimension → ℚ)
    (i : Fin P.dimension) :
    ratHeight (vector i) ≤ P.coordinateHeight vector := by
  unfold Presentation.coordinateHeight
  have h := Finset.le_sup
    (f := fun j : Fin P.dimension => ratHeight (vector j))
    (Finset.mem_univ i)
  omega

/-- One fixed positive bound for all rational structure constants. -/
noncomputable def Presentation.structureHeight {d : ℕ}
    (P : Presentation d) : ℕ :=
  1 + P.structureValues.sup ratHeight

/-- Structure coefficients have height at most the structure height. -/
theorem Presentation.ratHeight_structureCoeff_le {d : ℕ}
    (P : Presentation d) (i j k : Fin P.dimension) :
    ratHeight (P.structureCoeff i j k) ≤
      P.structureHeight := by
  unfold Presentation.structureHeight
  have h := Finset.le_sup
    (f := ratHeight)
    (P.structureCoeff_mem_structureValues i j k)
  omega

/-- The output height of the fixed-dimensional bilinear formula is
polynomial in the input coordinate heights. The presentation dimension
and structure-height factor are fixed for a chosen coefficient field. -/
theorem Presentation.ratHeight_coordinateMul_le {d : ℕ}
    (P : Presentation d)
    (left right : Fin P.dimension → ℚ)
    (i : Fin P.dimension) :
    ratHeight (P.coordinateMul left right i) ≤
      (2 *
        (2 * (P.coordinateHeight left *
          P.coordinateHeight right * P.structureHeight)) ^
          P.dimension) ^ P.dimension := by
  let bound := P.coordinateHeight left *
    P.coordinateHeight right * P.structureHeight
  have hterm (j k : Fin P.dimension) :
      ratHeight (left j * right k * P.structureCoeff i j k) ≤
        bound := by
    have hfirst := ratHeight_mul_le (left j) (right k)
    have hsecond := ratHeight_mul_le
      (left j * right k) (P.structureCoeff i j k)
    calc
      ratHeight (left j * right k * P.structureCoeff i j k) ≤
          ratHeight (left j * right k) *
            ratHeight (P.structureCoeff i j k) := hsecond
      _ ≤ (ratHeight (left j) * ratHeight (right k)) *
            ratHeight (P.structureCoeff i j k) :=
        Nat.mul_le_mul_right _ hfirst
      _ ≤ bound := by
        dsimp [bound]
        exact Nat.mul_le_mul
          (Nat.mul_le_mul
            (P.ratHeight_le_coordinateHeight left j)
            (P.ratHeight_le_coordinateHeight right k))
          (P.ratHeight_structureCoeff_le i j k)
  have hinner (j : Fin P.dimension) :
      ratHeight (∑ k : Fin P.dimension,
        left j * right k * P.structureCoeff i j k) ≤
          (2 * bound) ^ P.dimension := by
    simpa using ratHeight_finset_sum_le_pow
      (Finset.univ : Finset (Fin P.dimension))
      (fun k => left j * right k * P.structureCoeff i j k)
      bound (by intro k _; exact hterm j k)
  have houter := ratHeight_finset_sum_le_pow
    (Finset.univ : Finset (Fin P.dimension))
    (fun j => ∑ k : Fin P.dimension,
      left j * right k * P.structureCoeff i j k)
    ((2 * bound) ^ P.dimension)
    (by intro j _; exact hinner j)
  simpa [Presentation.coordinateMul, bound] using houter

end SymPlGH.Statement
