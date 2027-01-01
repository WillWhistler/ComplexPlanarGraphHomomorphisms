module

public import SymPlGH.Problem.ComplexMatrixClosure
public import SymPlGH.Problem.AllOnesPositiveRationalDensity
public import PlanarHom.Boolean

@[expose] public section

attribute [local simp] Function.swap

/-!
# Positive symmetric tests in an embedded cube component

A symmetric positive test in the complex affine closure obeys
the same weighted disagreement equations as the rational tests.
Apply the equations to the entrywise product of each test with
its transpose. Positivity then determines the unsquared entries.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH MvPolynomial
open PlanarHom.Boolean (Cube tensor tensor_diag tensor_unitBit unitBit W)
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

private theorem tensor_disagreement (ρ : Fin d → ℝ) (x y : Cube d) :
    tensor ρ x y = ∏ i ∈ Finset.univ.filter (fun i => x i ≠ y i), ρ i := by
  first | rw [tensor,Finset.prod_filter] | (rw [tensor]; dsimp only; rw [Finset.prod_filter])
  apply Finset.prod_congr rfl
  intro i _
  by_cases same : x i = y i <;> simp [W,same]

omit [CharZero K] in
/-- The complex matrix closure equals the positive rational closure. -/
theorem complexMatrixClosure_eq_positiveRationalClosure
    (f : K →+* ℂ) (Y : Set (Matrix (Cube d) (Cube d) K))
    (dense : @closure _ (matrixFrameTopology (Cube d) K)
      {A ∈ Y | IsPositiveRationalMatrix A} = Y) :
    complexMatrixClosure f Y = complexMatrixClosure f {A ∈ Y | IsPositiveRationalMatrix A} := by
  let : TopologicalSpace (Matrix (Cube d) (Cube d) K) := matrixFrameTopology (Cube d) K
  let : TopologicalSpace (Matrix (Cube d) (Cube d) ℂ) := matrixFrameTopology (Cube d) ℂ
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    calc
      _ = (fun A => A.map f) '' closure {A ∈ Y | IsPositiveRationalMatrix A} := by rw [dense]
      _ ⊆ _ := image_closure_subset_closure_image (matrixFrame_coefficientMapContinuous (X := Cube d) f)
  · exact closure_mono (Set.image_mono (fun _ h => by exact h.1))

/-- The fixed cubical chart on rational symmetric tests also
reads every positive real symmetric point of the embedded closure. -/
theorem positiveRealSymmetricTensor_of_fieldClosedTests
    (f : K →+* ℂ) (Y : Set (Matrix (Cube d) (Cube d) K))
    (dense : @closure _ (matrixFrameTopology (Cube d) K)
      {A ∈ Y | IsPositiveRationalMatrix A} = Y)
    (parallel : ∀ A ∈ Y, ∀ B ∈ Y, A ⊙ B ∈ Y)
    (transpose : ∀ A ∈ Y, Aᵀ ∈ Y)
    (chart : ∀ Q : Matrix (Cube d) (Cube d) ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom K) ∈ Y →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y)
    (A : Matrix (Cube d) (Cube d) ℝ) (positive : ∀ x y, 0 < A x y)
    (symmetric : Aᵀ = A) (member : A.map Complex.ofReal ∈ complexMatrixClosure f Y) :
    ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
      ∀ x y, A x y = c * tensor σ x y := by
  let root : Cube d := fun _ => false
  let c := A root root
  let σ (i : Fin d) := A root (unitBit i) / c
  have scale : 0 < c := positive root root
  refine ⟨σ,c,scale,fun i => div_pos (positive _ _) scale,fun x y => ?_⟩
  let diff := Finset.univ.filter (fun i => x i ≠ y i)
  let paired (a b : Cube d) : MvPolynomial (Cube d × Cube d) ℂ := X (a,b) * X (b,a)
  let p := paired x y * paired root root ^ diff.card -
    paired root root * ∏ i ∈ diff, paired root (unitBit i)
  have inClosure := Set.mem_image_of_mem matrixCoordinates member
  rw [complexMatrixClosure_eq_positiveRationalClosure f Y dense,matrixCoordinates_complexMatrixClosure] at inClosure
  have eval_pair (G : Matrix (Cube d) (Cube d) ℂ) (u v : Cube d) :
      eval (matrixCoordinates G) (paired u v) = G u v * G v u := by
    simp only [paired,map_mul,eval_X,matrixCoordinates]
  have equation : eval (matrixCoordinates (A.map Complex.ofReal)) p = 0 := by
    apply inClosure p
    rintro _ ⟨B,⟨memB,rat⟩,rfl⟩
    choose R Rpos Rvalue using rat
    let Q : Matrix (Cube d) (Cube d) ℚ := Matrix.of R ⊙ (Matrix.of R)ᵀ
    have readQ (u v : Cube d) : Q u v = R u v * R v u := rfl
    have exactMap : Q.map (Rat.castHom K) = B ⊙ Bᵀ := by
      ext u v
      change ((Q u v : ℚ) : K) = B u v * B v u
      rw [readQ,Rat.cast_mul,Rvalue,Rvalue]
    have symmQ : Qᵀ = Q := by
      ext u v
      exact mul_comm (R v u) (R u v)
    obtain ⟨τ,k,_,_,read⟩ := chart Q
      (fun u v => (readQ u v).symm ▸ mul_pos (Rpos u v) (Rpos v u)) symmQ
      (exactMap ▸ parallel B memB Bᵀ (transpose _ memB))
    have pairQ (u v : Cube d) :
        f (B u v) * f (B v u) = ((Q u v : ℝ) : ℂ) := by
      simp only [← Rvalue u v,← Rvalue v u,readQ,map_ratCast,
        Rat.cast_mul,Complex.ofReal_mul,Complex.ofReal_ratCast]
    change eval (matrixCoordinates (B.map f)) p = 0
    simp only [p,map_sub,map_mul,map_pow,map_prod,eval_pair,Matrix.map_apply,pairQ,sub_eq_zero,
      ← Complex.ofReal_prod,← Complex.ofReal_pow,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have base : (Q root root : ℝ) = k := by rw [read,tensor_diag,mul_one]
    have arms (i : Fin d) : (Q root (unitBit i) : ℝ) = k * τ i := by
      rw [read,show root = fun _ => false from rfl,tensor_unitBit]
    rw [read x y,tensor_disagreement,base]
    simp only [arms,Finset.prod_mul_distrib,Finset.prod_const,diff]
    ring
  have same (u v : Cube d) : A v u = A u v := congrFun (congrFun symmetric u) v
  have exactReal : (A x y * c ^ diff.card)^2 =
      (c * ∏ i ∈ diff, A root (unitBit i))^2 := by
    simp only [p,map_sub,map_mul,map_pow,map_prod,sub_eq_zero,eval_pair,Matrix.map_apply,
      same,← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_prod,
      Complex.ofReal_inj,← pow_two] at equation
    simpa only [c,mul_pow,pow_right_comm,Finset.prod_pow,same root] using equation
  have plain : A x y * c ^ diff.card = c * ∏ i ∈ diff, A root (unitBit i) := by
    exact (sq_eq_sq₀ (mul_pos (positive _ _) (pow_pos scale _)).le
      (mul_pos scale (Finset.prod_pos (fun _ _ => positive _ _))).le).mp exactReal
  apply mul_right_cancel₀ (pow_ne_zero diff.card scale.ne')
  rw [plain,tensor_disagreement]
  change _ = c * (∏ i ∈ diff, A root (unitBit i) / c) * c ^ diff.card
  rw [Finset.prod_div_distrib,Finset.prod_const,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ scale.ne')]

end SymPlGH.TwoSorted
