module

public import SymPlGH.Problem.CubeIsingContinuation
public import SymPlGH.Problem.Ordinary.OrdinaryLogSkewExclusion
public import SymPlGH.Core.PositiveGramUniformRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positive tied chart of a symmetric cube-test frame

Positive symmetric tests fix the coordinate chart. The two
positive Grams provide the common row sums needed for the log
matrix algebra. This excludes skew logarithms in the same chart.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor tensor_pos tensor_row_sum W)
open scoped Classical Matrix BigOperators

variable {d : ℕ}

/-- The positive logarithms of a closed cube component are exactly
its tied disagreement tables in the supplied physical coordinates. -/
theorem exists_tiedLogChart_of_positiveSymmetricChart
    (Y : Set (Matrix (Cube d) (Cube d) ℂ))
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) ℂ) Y)
    (ones : frameOnes ∈ Y)
    (parallel : ∀ A ∈ Y, ∀ B ∈ Y, A ⊙ B ∈ Y)
    (series : ∀ A ∈ Y, ∀ B ∈ Y, A * B ∈ Y)
    (transpose : ∀ A ∈ Y, Aᵀ ∈ Y)
    (scalars : ∀ A ∈ Y, ∀ c : ℂ, c • A ∈ Y)
    (strict : ∃ u : Fin d → ℝ, (∀ i, u i ≠ 0) ∧ expIsingTable u ∈ matrixCoordinates '' Y)
    (chart : ∀ A : Matrix (Cube d) (Cube d) ℝ, (∀ x y, 0 < A x y) → Aᵀ = A →
      A.map Complex.ofReal ∈ Y →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, A x y = c * tensor σ x y) :
    ∃ (g : ℕ) (group : Fin d → Fin g), ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈ Y ↔
        ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
  let : TopologicalSpace (Matrix (Cube d) (Cube d) ℂ) := matrixFrameTopology (Cube d) ℂ
  let : TopologicalSpace (Cube d × Cube d → ℂ) := affinePolynomialTopology _ _
  let E := matrixFrameCoordinatesHomeomorph (X := Cube d) (K := ℂ)
  let S := E '' Y
  have fixed : polynomialClosure S = S :=
    (isClosed_affinePolynomialTopology_iff _).mp (E.isClosedMap _ closed)
  have hOne : (1 : Cube d × Cube d → ℂ) ∈ polynomialClosure S := by
    rw [fixed]
    exact ⟨frameOnes,ones,rfl⟩
  have hParallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S, A * B ∈ polynomialClosure S := by
    rw [fixed]
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact ⟨A ⊙ B,parallel A hA B hB,rfl⟩
  have hSeries : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      gridTableSeries A B ∈ polynomialClosure S := by
    rw [fixed]
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    exact ⟨A * B,series A hA B hB,rfl⟩
  have hScale : ∀ A ∈ polynomialClosure S, ∀ c : ℂ, c ≠ 0 →
      (fun p => c * A p) ∈ polynomialClosure S := by
    rw [fixed]
    rintro _ ⟨A,hA,rfl⟩ c _
    exact ⟨c • A,scalars A hA c,rfl⟩
  obtain ⟨u,nonzero,probe⟩ := strict
  have probeMember : expIsingTable u ∈ polynomialClosure S := fixed.symm ▸ probe
  obtain ⟨g,group,ties⟩ := exists_ties_for_expIsingClosure_core S hOne hParallel hSeries hScale
    u probeMember nonzero
  let V := affineEntrywiseLogSpace S hOne hParallel
  let ex (A : Matrix (Cube d) (Cube d) ℝ) : Matrix (Cube d) (Cube d) ℂ :=
    Matrix.of fun x y => (Real.exp (A x y) : ℂ)
  have exactMem (A : Matrix (Cube d) (Cube d) ℝ) : A ∈ V ↔ ex A ∈ Y := by
    change E (ex A) ∈ polynomialClosure S ↔ _
    rw [fixed]
    exact ⟨fun ⟨B,member,equal⟩ => E.injective equal ▸ member,
      fun member => ⟨ex A,member,rfl⟩⟩
  have hTranspose (A : Matrix (Cube d) (Cube d) ℝ) (mem : A ∈ V) : Aᵀ ∈ V := by
    apply (exactMem _).mpr
    exact transpose _ ((exactMem A).mp mem)
  have logSeries (A : Matrix (Cube d) (Cube d) ℝ) (hA : A ∈ V)
      (B : Matrix (Cube d) (Cube d) ℝ) (hB : B ∈ V) : logOfExpSeries A B ∈ V := by
    have h := hSeries _ hA _ hB
    change entrywiseExpTuple (logOfExpSeries A B) ∈ polynomialClosure S
    convert h using 1
    funext p
    simp only [entrywiseExpTuple,logOfExpSeries,Matrix.of_apply,gridTableSeries,
      ← Complex.ofReal_mul,← Complex.ofReal_sum]
    rw [Real.exp_log]
    exact Finset.sum_pos (fun z _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have expDisagree (c : ℝ) (β : Fin d → ℝ) :
      entrywiseExpTuple (cubeDisagreementLog c β) = fun p => (Real.exp c : ℂ) * expIsingTable β p := by
    funext p
    simp only [entrywiseExpTuple,cubeDisagreementLog,Matrix.of_apply,expIsingTable,tensor,
      Real.exp_add,Complex.ofReal_mul,Real.exp_sum,Function.comp_apply]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    by_cases equal : p.1 i = p.2 i <;> simp [W,equal]
  have shape (A : Matrix (Cube d) (Cube d) ℝ) (symmetric : Aᵀ = A) :
      A ∈ V ↔ ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
    constructor
    · intro mem
      let B : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun x y => Real.exp (A x y)
      have bSym : Bᵀ = B := by
        ext x y
        exact congrArg Real.exp (congrFun (congrFun symmetric x) y)
      have inY : B.map Complex.ofReal ∈ Y := (exactMem A).mp mem
      obtain ⟨σ,c,scale,positive,read⟩ := chart B (fun _ _ => Real.exp_pos _) bSym inY
      let β := fun i => Real.log (σ i)
      have logRead : A = cubeDisagreementLog (Real.log c) β := by
        ext x y
        change _ = Real.log c + ∑ i, if x i = y i then 0 else β i
        have entry : Real.exp (A x y) = c * tensor σ x y := read x y
        rw [← Real.log_exp (A x y),entry,Real.log_mul scale.ne' (tensor_pos positive x y).ne',
          tensor,Real.log_prod (fun i _ => (PlanarHom.Boolean.W_pos (positive i) (x i) (y i)).ne')]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases equal : x i = y i <;> simp [W,equal,β]
      change entrywiseExpTuple A ∈ polynomialClosure S at mem
      rw [logRead,expDisagree] at mem
      have nz : (Real.exp (Real.log c) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have normalized := hScale _ mem _ (inv_ne_zero nz)
      have admitted : expIsingTable β ∈ polynomialClosure S := by
        simpa only [← mul_assoc,inv_mul_cancel₀ nz,one_mul] using normalized
      exact ⟨Real.log c,β,(ties β).mp admitted,logRead⟩
    · rintro ⟨c,β,tied,rfl⟩
      change entrywiseExpTuple (cubeDisagreementLog c β) ∈ polynomialClosure S
      rw [expDisagree]
      exact hScale _ ((ties β).mpr tied) _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have uniformExp (A : Matrix (Cube d) (Cube d) ℝ) (mem : A ∈ V) (x y : Cube d) :
      ∑ z, Real.exp (A x z) = ∑ z, Real.exp (A y z) := by
    let B : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun x y => Real.exp (A x y)
    have posB (x y : Cube d) : 0 < B x y := Real.exp_pos _
    have inB : B.map Complex.ofRealHom ∈ Y := (exactMem A).mp mem
    have inBT : Bᵀ.map Complex.ofRealHom ∈ Y := transpose _ inB
    have uniformGram (C : Matrix (Cube d) (Cube d) ℝ) (inside : C.map Complex.ofReal ∈ Y)
        (positive : ∀ x y, 0 < C x y) (symmetric : Cᵀ = C) (x y : Cube d) :
        ∑ z, C x z = ∑ z, C y z := by
      obtain ⟨σ,c,_,_,read⟩ := chart C positive symmetric inside
      simp only [read,← Finset.mul_sum,tensor_row_sum]
    have productPos (C D : Matrix (Cube d) (Cube d) ℝ) (c : ∀ x y, 0 < C x y)
        (b : ∀ x y, 0 < D x y) (x y : Cube d) : 0 < (C * D) x y := by
      rw [Matrix.mul_apply]
      exact Finset.sum_pos (fun z _ => mul_pos (c _ _) (b _ _)) Finset.univ_nonempty
    have left : ∀ i j, ∑ z, (B * Bᵀ) i z = ∑ z, (B * Bᵀ) j z := by
      refine uniformGram (B * Bᵀ) ?_ (productPos _ _ posB (fun x y => posB y x)) ?_
      · change (B * Bᵀ).map Complex.ofRealHom ∈ Y
        rw [Matrix.map_mul]
        exact series _ inB _ inBT
      · rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    have right : ∀ i j, ∑ z, (Bᵀ * B) i z = ∑ z, (Bᵀ * B) j z := by
      refine uniformGram (Bᵀ * B) ?_ (productPos _ _ (fun x y => posB y x) posB) ?_
      · change (Bᵀ * B).map Complex.ofRealHom ∈ Y
        rw [Matrix.map_mul]
        exact series _ inBT _ inB
      · rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    exact Core.rowSums_equal_of_positive_grams B posB left right x y
  have mul (A : Matrix (Cube d) (Cube d) ℝ) (hA : A ∈ V)
      (B : Matrix (Cube d) (Cube d) ℝ) (hB : B ∈ V) : A * B ∈ V :=
    matrix_mul_mem_of_logExpSeries_uniformRows V logSeries
      (fun C hC => ⟨_,fun x => uniformExp C hC x (fun _ => false)⟩) hA hB
  refine ⟨g,group,fun A => (exactMem A).symm.trans ?_⟩
  constructor
  · intro hA
    apply (shape A ?_).mp hA
    exact all_log_symmetric_of_tied_disagreementPart_core group V mul logSeries hTranspose
      (fun _ h => rowSums_equal_of_uniformExp V uniformExp h) shape A hA
  · rintro ⟨c,β,tied,rfl⟩
    apply (shape _ ?_).mpr ⟨c,β,tied,rfl⟩
    ext x y
    change c + (∑ i, if y i = x i then 0 else β i) =
      c + ∑ i, if x i = y i then 0 else β i
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases equal : x i = y i <;> simp [equal,eq_comm]

end SymPlGH.TwoSorted
