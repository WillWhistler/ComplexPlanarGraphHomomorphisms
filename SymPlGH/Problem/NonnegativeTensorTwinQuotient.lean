module

public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.Ising.IsingActiveCoordinates
public import PlanarHom.BooleanMatrix
public import Mathlib.Algebra.Group.Pi.Units

/-!
# The invertible quotient of a nonnegative Ising block sum

A common positive diagonal fixes the amplitudes. Retain the
support-component labels and the Ising bits whose parameters
are strictly below one. The resulting block diagonal matrix is
invertible and pulls back to the original table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix PlanarHom.Boolean
open scoped Classical Matrix

private def componentSection {B : Type} (bits : B → Type) (b : B) :
    {j : Sigma bits // j.1 = b} ≃ bits b where
  toFun j := j.property ▸ j.val.2
  invFun x := ⟨⟨b,x⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,x⟩,same⟩
    cases same
    rfl
  right_inv _ := rfl

/-- The twin quotient has the same support components as the original
matrix, with a strict Boolean cube in each component. -/
theorem BoundedUniformPositiveTensorClass.exists_strictComponentTwinPullback
    {C : Type} (A : Matrix C C ℝ) (c : ℝ) (positive : 0 < c)
    (form : BoundedUniformPositiveTensorClass A c) :
    ∃ (I : Type) (_ : Fintype I) (n : ℕ) (Q : Matrix I I ℝ) (classOf : C → I)
      (part : I → Fin n),
      Function.Surjective classOf ∧ Function.Surjective part ∧ IsUnit Q ∧
      A = Q.submatrix classOf classOf ∧
      (∀ i j, Q i j ≠ 0 ↔ part i = part j) ∧
      ∀ b, ∃ (d : ℕ) (coord : {j // part j = b} ≃ Cube d) (r : Fin d → ℝ),
        (∀ k, 0 < r k ∧ r k < 1) ∧
          ∀ i j : {j // part j = b}, Q i.val j.val = c * tensor r (coord i) (coord j) := by
  obtain ⟨n,block,onto,across,localForm⟩ := form
  choose k d hk ρ bounded e read using localForm
  let bits (b : Fin n) := Cube (Fintype.card (ActiveIsingAxes (ρ b)))
  let I := Σ b : Fin n, bits b
  let Qb (b : Fin n) : Matrix (bits b) (bits b) ℝ := c • tensor (isingActiveParameter (ρ b))
  let Q : Matrix I I ℝ := Matrix.blockDiagonal' Qb
  let partAt (x : C) (b : Fin n) (inBlock : block x = b) : bits b :=
    isingActiveSite (ρ b) (e b ⟨x,inBlock⟩).2
  let part (x : C) : I := ⟨block x,partAt x (block x) rfl⟩
  have part_read (x : C) (b : Fin n) (inBlock : block x = b) : part x = ⟨b,partAt x b inBlock⟩ := by
    subst b
    rfl
  have bounds (b : Fin n) (j : Fin (Fintype.card (ActiveIsingAxes (ρ b)))) :
      0 < isingActiveParameter (ρ b) j ∧ isingActiveParameter (ρ b) j < 1 :=
    ⟨(bounded b (activeIsingAxis (ρ b) j).val).1,
      ((bounded b (activeIsingAxis (ρ b) j).val).2).lt_of_ne (activeIsingAxis (ρ b) j).property⟩
  have units : IsUnit Qb := Pi.isUnit_iff.mpr fun b =>
    ((tensor_posDef (fun j => (bounds b j).1) (fun j => (bounds b j).2)).smul positive).isUnit
  have invertible : IsUnit Q := units.map (Matrix.blockDiagonal'RingHom bits ℝ)
  refine ⟨I,inferInstance,n,Q,part,Sigma.fst,?_,fun b => ⟨⟨b,fun _ => false⟩,rfl⟩,?_,?_,?_,?_⟩
  · rintro ⟨b,z⟩
    obtain ⟨w,hw⟩ := isingActiveSite_surjective (ρ b) z
    let x := (e b).symm (⟨0,hk b⟩, w)
    refine ⟨x.val, (part_read x.val b x.property).trans ?_⟩
    have image : e b x = (⟨0,hk b⟩,w) := (e b).apply_symm_apply _
    change (⟨b,isingActiveSite (ρ b) (e b x).2⟩ : I) = ⟨b,z⟩
    rw [image,hw]
  · convert invertible using 1
    congr 2
    apply Subsingleton.elim
  · ext i j
    rw [Matrix.submatrix_apply]
    by_cases same : block i = block j
    · let b := block i
      rw [part_read i b rfl,part_read j b same.symm]
      change A i j = Matrix.blockDiagonal' Qb ⟨b,partAt i b rfl⟩ ⟨b,partAt j b same.symm⟩
      rw [Matrix.blockDiagonal'_apply_eq]
      let x : {x // block x = b} := ⟨i,rfl⟩
      let y : {x // block x = b} := ⟨j,same.symm⟩
      change A x.val y.val = c * tensor (isingActiveParameter (ρ b))
        (isingActiveSite (ρ b) (e b x).2) (isingActiveSite (ρ b) (e b y).2)
      rw [read b x y]
      congr 1
      exact cubeCoordinateProduct_eq_active (ρ b) (e b x).2 (e b y).2
    · rw [across i j same]
      exact (Matrix.blockDiagonal'_apply_ne Qb (partAt i (block i) rfl) (partAt j (block j) rfl) same).symm

  · rintro ⟨b,x⟩ ⟨d,y⟩
    change Matrix.blockDiagonal' Qb ⟨b,x⟩ ⟨d,y⟩ ≠ 0 ↔ b = d
    by_cases same : b = d
    · subst d
      rw [Matrix.blockDiagonal'_apply_eq]
      exact iff_of_true (mul_pos positive (tensor_pos (fun j => (bounds b j).1) x y)).ne' rfl
    · rw [Matrix.blockDiagonal'_apply_ne Qb x y same]
      exact iff_of_false (not_not_intro rfl) same
  · intro b
    refine ⟨_, componentSection bits b, isingActiveParameter (ρ b), bounds b, ?_⟩
    rintro ⟨⟨i,x⟩,hi⟩ ⟨⟨j,y⟩,hj⟩
    change i = b at hi
    change j = b at hj
    subst i
    subst j
    change Matrix.blockDiagonal' Qb ⟨b,x⟩ ⟨b,y⟩ = _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl

/-- Retain the invertible quotient on the distinct twin fibres. -/
theorem BoundedUniformPositiveTensorClass.exists_invertibleTwinPullback
    {C : Type} (A : Matrix C C ℝ) (c : ℝ) (positive : 0 < c)
    (form : BoundedUniformPositiveTensorClass A c) :
    ∃ (I : Type) (_ : Fintype I) (Q : Matrix I I ℝ) (part : C → I),
      Function.Surjective part ∧ IsUnit Q ∧ A = Q.submatrix part part := by
  obtain ⟨I,finiteI,_,Q,classOf,_,onto,_,unit,pullback,_,_⟩ :=
    form.exists_strictComponentTwinPullback A c positive
  exact ⟨I,finiteI,Q,classOf,onto,unit,pullback⟩

/-- A nonnegative classified table with common positive diagonal
has an invertible twin quotient and an equivalence support
relation on the full physical carrier. -/
theorem nonnegativeClass_exists_support_and_invertibleTwinPullback
    {C : Type} (A : Matrix C C ℝ) (c : ℝ) (positive : 0 < c)
    (diagonal : ∀ i, A i i = c) (psd : A.PosSemidef) (nonnegative : ∀ i j, 0 ≤ A i j)
    (classification : PlanarHom.Structures.NonnegativeClass A) :
    ∃ F : Setoid C, (∀ i j, A i j ≠ 0 ↔ F.r i j) ∧
      ∃ (I : Type) (_ : Fintype I) (Q : Matrix I I ℝ) (part : C → I),
        Function.Surjective part ∧ IsUnit Q ∧ A = Q.submatrix part part := by
  have uniform := nonnegativeClass_uniformPositiveTensor_of_constantDiagonal A c positive diagonal classification
  obtain ⟨n,block,_,support⟩ := uniform.exists_supportBlock A c positive
  refine ⟨Setoid.ker block,fun i j => ?_,?_⟩
  · exact ⟨fun h => (support i j).mp ((nonnegative i j).lt_of_ne h.symm),
      fun h => ((support i j).mpr h).ne'⟩
  · exact (uniform.bounded_of_posSemidef A c positive diagonal psd).exists_invertibleTwinPullback A c positive

end SymPlGH.TwoSorted
