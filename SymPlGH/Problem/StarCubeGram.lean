module

public import SymPlGH.Problem.StarCubeValue

/-!
# The Gram expression of the star-cube binary

The four corner factors at one face of the third axis form a
mixed difference of star entries. On the opposite face, all four
are conjugated. Their two independent sums give a squared modulus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Matrix

/-- The product of the four star values on one face of the third axis. -/
def slice {V : Type*} (U : V → V → V → ℂ) (a b u v z : V) : ℂ :=
  U a b z * conj (U u b z) * conj (U a v z) * U u v z

/-- The normalized binary obtained by summing the two opposite faces. -/
def gram {V : Type*} [Fintype V] (U : V → V → V → ℂ) (a b : V) : ℝ :=
  ∑ u, ∑ v, ‖∑ z, slice U a b u v z‖ ^ 2

private def fourFaceColouring {V : Type*} (a b : V) (p : (V × V) × (V × V)) : Face → V :=
  ![a, p.1.1, b, p.1.2, p.2.1, p.2.2]

private def pinnedColouringEquiv {V : Type*} (a b : V) :
    (V × V) × (V × V) ≃ {x : Face → V // x 0 = a ∧ x 2 = b} where
  toFun p := ⟨fourFaceColouring a b p, rfl, rfl⟩
  invFun x := ((x.val 1, x.val 3), (x.val 4, x.val 5))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv x := by
    apply Subtype.ext
    funext v
    fin_cases v
    · exact x.property.1.symm
    · rfl
    · exact x.property.2.symm
    · rfl
    · rfl
    · rfl

private def cornerFactor {V : Type*} (U : V → V → V → ℂ) (x : Face → V) (c : Corner) : ℂ :=
  if evenCorner c then U (x (armFace c 0)) (x (armFace c 1)) (x (armFace c 2))
    else conj (U (x (armFace c 0)) (x (armFace c 1)) (x (armFace c 2)))

private theorem prod_cornerFactor {V : Type*} (U : V → V → V → ℂ) (a b u v z w : V) :
    (∏ c, cornerFactor U (fourFaceColouring a b ((u, v), (z, w))) c) =
      slice U a b u v z * conj (slice U a b u v w) := by
  rw [Fin.prod_univ_eight]
  change U a b z * conj (U u b z) * conj (U a v z) * U u v z *
      conj (U a b w) * U u b w * U a v w * conj (U u v w) = _
  simp only [slice, map_mul, starRingEnd_self_apply]
  ring

private theorem sum_pinned_cornerFactor {V : Type*} [Fintype V] [DecidableEq V]
    (U : V → V → V → ℂ) (a b : V) :
    (∑ x : Face → V, if x 0 = a ∧ x 2 = b then ∏ c, cornerFactor U x c else 0) = (gram U a b : ℂ) := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ,
    ← (pinnedColouringEquiv a b).sum_comp]
  change (∑ p : (V × V) × (V × V), ∏ c, cornerFactor U (fourFaceColouring a b p) c) = _
  simp only [Fintype.sum_prod_type, prod_cornerFactor, gram, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Complex.mul_conj', ← Complex.ofReal_pow]

/-- The actual binary at the two exposed rows is the block order to
the eighth power times the Gram expression of its normalized star. -/
theorem embed_tensor_eq_gram {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (read : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) (torsion : ∀ i j, H i j ^ period = 1) (a b : Fin q) :
    embed ((residueGadget R period positive leftPeriod rightPeriod).tensor
      (fun i => .inl ((![a, b] : Fin 2 → Fin q) i))) =
      (q : ℂ) ^ 8 * (gram (universalStar H) a b : ℂ) := by
  rw [tensor_eq_sum_cornerTables, map_sum, ← sum_pinned_cornerFactor (universalStar H) a b,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change Face → Fin q at x
  change embed (if x 0 = a ∧ x 2 = b then ∏ c : Corner,
    columnTable P period c (fun j => x (armFace c j)) else 0) =
      (q : ℂ) ^ 8 * (if x 0 = a ∧ x 2 = b then ∏ c, cornerFactor (universalStar H) x c else 0)
  by_cases pins : x 0 = a ∧ x 2 = b
  · rw [ite_eq_left pins, ite_eq_left pins, map_prod]
    have value (c : Corner) : embed (columnTable P period c (fun j => x (armFace c j))) =
        (q : ℂ) * cornerFactor (universalStar H) x c :=
      embed_columnTable_eq_star embed H read period positive torsion c (fun j => x (armFace c j))
    simp only [value, Finset.prod_mul_distrib, Fin.prod_const]
  · simp [pins]

/-- The same-colour binary has unit normalized value when the three
star slices with two equal rows are equality tables at that colour. -/
theorem gram_same_eq_one {V : Type*} [Fintype V] [DecidableEq V] (U : V → V → V → ℂ) (a : V)
    (first : ∀ z, U a a z = if z = a then 1 else 0) (second : ∀ u, U u a a = if u = a then 1 else 0)
    (third : ∀ v, U a v a = if v = a then 1 else 0) : gram U a a = 1 := by
  have summed (u v : V) : (∑ z, slice U a a u v z) = if u = a ∧ v = a then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · unfold slice
      rw [first a, second, third]
      by_cases l : u = a <;> by_cases r : v = a <;> simp [l, r, first]
    · intro z _ different
      simp [slice, first, different]
    · simp
  simp only [gram, summed]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro v _ different
      simp [different]
    · simp
  · intro u _ different
    simp [different]
  · simp

end SymPlGH.TwoSorted.StarCube
