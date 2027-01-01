module

public import SymPlGH.Problem.TriangleZigzagFiniteRays
public import SymPlGH.Problem.Odd.OddSweepCubeBasis

/-!
# Reading the cube kernel on physical prism colours

Each of the prism's three columns localizes the next row to its
specified side of the cube. The resulting restricted transfer has
the kernel of the three normalized side tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators Matrix ComplexConjugate Classical

variable {l r : ℕ} {P : Presentation l r}
variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The ordered side colours determine the physical prism positions. -/
def cubePosition (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) : side₁ × side₂ ↪ Fin l × Fin l :=
  row₁.prodMap row₂

/-- Support constraints for the successive normalized columns of the
prism, starting at a position in the chosen cube. -/
structure CubeColumnSupport (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l) : Prop where
  first : ∀ a b c, c ∉ Set.range row₃ → tables 1 (row₁ a) (row₂ b) c = 0
  second : ∀ b c a, a ∉ Set.range row₁ → tables 2 (row₂ b) (row₃ c) a = 0
  third : ∀ c a b, b ∉ Set.range row₂ → tables 0 (row₃ c) (row₁ a) b = 0

/-- Exact normalized column values in coordinates on the cube. -/
structure CubeColumnValues (embed : P.field.K →+* ℂ)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ) : Prop where
  first : ∀ a b c, embed (tables 1 (row₁ a) (row₂ b) (row₃ c)) =
    spectrumAverage spectrum (fun i => phase i ^ 2) (2 • (2 • b.val - a.val - c.val))
  second : ∀ b c a, embed (tables 2 (row₂ b) (row₃ c) (row₁ a)) =
    conj (spectrumAverage spectrum phase (2 • b.val - c.val - a.val))
  third : ∀ c a b, embed (tables 0 (row₃ c) (row₁ a) (row₂ b)) =
    conj (spectrumAverage spectrum phase (2 • b.val - c.val - a.val))

omit [Fintype A] [Fintype I] in
/-- The normalized transfer keeps the physical cube positions. -/
theorem transfer_preserves_cube
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (support : CubeColumnSupport tables row₁ row₂ row₃)
    (x : side₁ × side₂) (y : Fin l × Fin l) (outside : y ∉ Set.range (cubePosition row₁ row₂)) :
    transfer tables (cubePosition row₁ row₂ x) y = 0 := by
  unfold transfer
  apply Finset.sum_eq_zero
  intro c _
  change tables 1 (row₁ x.1) (row₂ x.2) c * tables 2 (row₂ x.2) c y.1 * tables 0 c y.1 y.2 = 0
  by_cases hc : c ∈ Set.range row₃
  · obtain ⟨z, rfl⟩ := hc
    by_cases ha : y.1 ∈ Set.range row₁
    · obtain ⟨a, ea⟩ := ha
      have hb : y.2 ∉ Set.range row₂ := by
        rintro ⟨b, eb⟩
        exact outside ⟨(a, b), Prod.ext ea eb⟩
      rw [← ea, support.third z a _ hb, mul_zero]
    · rw [support.second x.2 z _ ha, mul_zero, zero_mul]
  · rw [support.first x.1 x.2 c hc, zero_mul, zero_mul]

/-- With the local side values, summing the internal colour gives the
normalized cube kernel at each pair of physical positions. -/
theorem transfer_restricted_eq_cubeKernel (embed : P.field.K →+* ℂ)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (support : CubeColumnSupport tables row₁ row₂ row₃) (phase : I → ℂ)
    (values : CubeColumnValues embed tables row₁ row₂ row₃ spectrum phase) :
    ((transfer tables).submatrix (cubePosition row₁ row₂) (cubePosition row₁ row₂)).map embed =
      (cubeKernel spectrum phase side₁ side₂ side₃ : Matrix (side₁ × side₂) (side₁ × side₂) ℂ) := by
  apply Matrix.ext
  intro x y
  let term (c : Fin l) : P.field.K :=
    tables 1 (row₁ x.1) (row₂ x.2) c * tables 2 (row₂ x.2) c (row₁ y.1) * tables 0 c (row₁ y.1) (row₂ y.2)
  change embed (∑ c, term c) = cubeKernel spectrum phase side₁ side₂ side₃ x y
  have trim : (∑ c, term c) = ∑ c ∈ Finset.univ.map row₃, term c := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ absent
    have outside : c ∉ Set.range row₃ := by
      rintro ⟨z, rfl⟩
      exact absent (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
    simp [term, support.first x.1 x.2 c outside]
  rw [trim, Finset.sum_map, map_sum, cubeKernel]
  apply Finset.sum_congr rfl
  intro c _
  simp only [term, map_mul, values.first, values.second, values.third]

/-- The actual two-step prism diagonal is the square diagonal of the
physical cube kernel. -/
theorem twoStepDiagonal_eq_cubeKernel_square (embed : P.field.K →+* ℂ)
    (tables : Fin 3 → Fin l → Fin l → Fin l → P.field.K)
    (row₁ : side₁ ↪ Fin l) (row₂ : side₂ ↪ Fin l) (row₃ : side₃ ↪ Fin l)
    (support : CubeColumnSupport tables row₁ row₂ row₃) (phase : I → ℂ)
    (values : CubeColumnValues embed tables row₁ row₂ row₃ spectrum phase) (x : side₁ × side₂) :
    embed (twoStepDiagonal tables ![row₁ x.1, row₂ x.2]) =
      ((cubeKernel spectrum phase side₁ side₂ side₃ : Matrix (side₁ × side₂) (side₁ × side₂) ℂ) ^ 2) x x := by
  change embed (twoStepDiagonal tables ![(cubePosition row₁ row₂ x).1, (cubePosition row₁ row₂ x).2]) = _
  rw [twoStepDiagonal_eq_restrictedSquare embed tables _ (transfer_preserves_cube tables row₁ row₂ row₃ support),
    transfer_restricted_eq_cubeKernel embed tables row₁ row₂ row₃ support phase values]

end SymPlGH.TwoSorted.TriangleZigzag
