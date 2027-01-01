module

public import SymPlGH.Problem.Actual.ActualGraphBundles
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Core.Finite.FiniteUniformTorsionExponent
public import SymPlGH.Core.RowDetectorBlockOrthogonality

/-!
# Literal conjugate labels by planar bundle substitution

A table with torsion nonzero ratios has a conjugate proportional to
a positive pointwise power. Adjoining conjugate labels therefore
preserves the set of projective actual binary graph values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- A positive pointwise power realizes the conjugate table, with
the scalar determined by any nonzero entry. -/
theorem exists_projective_conjugate_pointwisePower (embed : K →+* ℂ)
    (conjugate : K →+* K) (hconj : ∀ x, embed (conjugate x) = star (embed x))
    (A : Matrix C C K)
    (torsion : HasTorsionRatios (fun p : C × C => A p.1 p.2)) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Kˣ, A.map conjugate =
      (c : K) • (Matrix.of fun i j => A i j ^ n) := by
  classical
  by_cases zero : A = 0
  · refine ⟨1,by decide,1,?_⟩
    ext i j
    simp [zero]
  have nonzero : ∃ i j, A i j ≠ 0 := by
    by_contra! no
    apply zero
    ext i j
    exact no i j
  obtain ⟨i₀,j₀,live⟩ := nonzero
  let a := A i₀ j₀
  let q (p : C × C) := if A p.1 p.2 = 0 then 1 else A p.1 p.2 / a
  have a_ne : a ≠ 0 := live
  have finite q' : IsOfFinOrder (q q') := by
    by_cases hz : A q'.1 q'.2 = 0
    · simp [q,hz]
    · rw [show q q' = A q'.1 q'.2 / a by simp [q,hz]]
      exact torsion q' (i₀,j₀) hz live
  obtain ⟨period,positive,hpow⟩ := exists_uniform_pow_eq_one_of_finite q finite
  let n := period + period - 1
  have npos : 0 < n := by dsimp [n]; omega
  have nsucc : n + 1 = period + period := by dsimp [n]; omega
  let c := conjugate a / a ^ n
  have c_ne : c ≠ 0 := div_ne_zero (((map_ne_zero conjugate).mpr a_ne)) (pow_ne_zero _ a_ne)
  refine ⟨n,npos,Units.mk0 c c_ne,?_⟩
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Units.val_mk0]
  by_cases entry : A i j = 0
  · simp [entry,zero_pow npos.ne']
  · let u := q (i,j)
    have u_eq : u = A i j / a := by simp [u,q,entry]
    have u_ne : u ≠ 0 := by rw [u_eq]; exact div_ne_zero entry a_ne
    have unitary : u * conjugate u = 1 := by
      apply embed.injective
      rw [map_mul,hconj,map_one]
      apply complex_mul_star_self_eq_one_of_pow_eq_one _ period positive
      rw [← map_pow,show u ^ period = 1 from hpow (i,j),map_one]
    have power : conjugate u = u ^ n := by
      apply mul_left_cancel₀ u_ne
      rw [unitary,← pow_succ',nsucc,pow_add]
      change 1 = q (i,j) ^ period * q (i,j) ^ period
      rw [hpow,one_mul]
    have form : A i j = a * u := by
      rw [u_eq]
      field_simp
    calc
      conjugate (A i j) = conjugate a * u ^ n := by rw [form,map_mul,power]
      _ = c * A i j ^ n := by
        rw [form,mul_pow]
        dsimp only [c]
        field_simp

/-- Allow the named tables and their literal conjugates. -/
def conjugateGraphTables (conjugate : K →+* K) (tables : Set (Matrix C C K)) :
    Set (Matrix C C K) :=
  tables ∪ (fun A : Matrix C C K => A.map conjugate) '' tables

omit [Fintype C] in
/-- The conjugate tables contain the conjugates. -/
theorem conjugateGraphTables_contains_conjugates (conjugate : K →+* K)
    (involutive : Function.Involutive conjugate) (tables : Set (Matrix C C K))
    (A : Matrix C C K) (hA : A ∈ conjugateGraphTables conjugate tables) :
    A.map conjugate ∈ conjugateGraphTables conjugate tables := by
  rcases hA with base | ⟨B,mem,rfl⟩
  · exact Or.inr ⟨A,base,rfl⟩
  · have eq : (B.map conjugate).map conjugate = B := by
      ext i j
      exact involutive _
    rw [eq]
    exact Or.inl mem

/-- Every binary query in the enlarged label set is an original
graph value when the original tables have torsion entry ratios. -/
theorem PlanarBinaryGraphValue.of_conjugateGraphTables
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (hconj : ∀ x, embed (conjugate x) = star (embed x))
    {tables : Set (Matrix C C K)} {A : Matrix C C K}
    (ratios : ∀ W ∈ tables, HasTorsionRatios (fun p : C × C => W p.1 p.2))
    (value : PlanarBinaryGraphValue (conjugateGraphTables conjugate tables) A) :
    PlanarBinaryGraphValue tables A := by
  apply value.of_pointwisePowerLabels
  rintro W (mem | ⟨Z,mem,rfl⟩)
  · refine ⟨W,mem,1,1,?_⟩
    ext i j
    simp
  · obtain ⟨n,_,c,eq⟩ := exists_projective_conjugate_pointwisePower embed conjugate hconj Z (ratios Z mem)
    exact ⟨Z,mem,n,c,eq⟩

/-- There are finitely many conjugate binary rays. -/
theorem finite_conjugateGraphBinaryRays
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (hconj : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K))
    (ratios : ∀ W ∈ tables, HasTorsionRatios (fun p : C × C => W p.1 p.2))
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    (projectiveRay K '' {A | PlanarBinaryGraphValue (conjugateGraphTables conjugate tables) A}).Finite := by
  apply finite.subset
  rintro _ ⟨W,actual,rfl⟩
  exact ⟨W,PlanarBinaryGraphValue.of_conjugateGraphTables embed conjugate hconj ratios actual,rfl⟩

end SymPlGH
