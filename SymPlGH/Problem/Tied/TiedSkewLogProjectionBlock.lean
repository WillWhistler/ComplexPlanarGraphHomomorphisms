module

public import SymPlGH.Problem.Tied.TiedFirstWalshProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# A nonzero skew logarithm has one tied Walsh block

The tied symmetric part consists of mutually orthogonal
projections. A skew logarithm with constant row sums vanishes
on the zero Walsh line. Its nonzero blocks lie entirely in
the singleton Walsh indices of a tie group.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube)
open SymPlGH.SheetSelector (bitSign)
open SymPlGH
open scoped Matrix Classical BigOperators

variable {d groups : ℕ} (group : Fin d → Fin groups)

private abbrev ProjectionLabel := Option (Fin groups)

private theorem tiedSpan_commutes
    (A B : Matrix (Cube d) (Cube d) ℝ)
    (a : A ∈ Submodule.span ℝ (Set.range (tiedWalshProjections group)))
    (b : B ∈ Submodule.span ℝ (Set.range (tiedWalshProjections group))) :
    Commute A B := by
  let Q := tiedWalshProjections group
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp a
  obtain ⟨w,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp b
  have commuteProj (i j : ProjectionLabel (groups := groups)) : Q i * Q j = Q j * Q i := by
    rcases eq_or_ne i j with rfl | different
    · rfl
    · change tiedWalshProjections group i * tiedWalshProjections group j =
        tiedWalshProjections group j * tiedWalshProjections group i
      rw [tiedWalshProjections_mul,tiedWalshProjections_mul,ite_eq_right different,ite_eq_right different.symm]
  change (∑ i, c i • Q i) * (∑ j, w j • Q j) = (∑ j, w j • Q j) * (∑ i, c i • Q i)
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (c i) (w j), commuteProj]

private theorem skew_uniform_rows_zero (A : Matrix (Cube d) (Cube d) ℝ)
    (skew : Aᵀ = -A) (uniform : ∀ i j, ∑ z, A i z = ∑ z, A j z) :
    ∀ i, ∑ z, A i z = 0 := by
  have sign (i j : Cube d) : A j i = -(A i j) := congrFun (congrFun skew i) j
  have total : (∑ i : Cube d, ∑ j, A i j) = 0 := by
    have opposite : (∑ i : Cube d, ∑ j, A i j) = -(∑ i : Cube d, ∑ j, A i j) := by
      calc
        _ = ∑ j : Cube d, ∑ i, A i j := Finset.sum_comm
        _ = ∑ j : Cube d, ∑ i, -(A j i) := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_congr rfl (fun i _ => sign j i)
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  intro i
  have read : (∑ a : Cube d, ∑ b, A a b) = (Fintype.card (Cube d) : ℝ) * (∑ b, A i b) := by
    simp_rw [uniform _ i]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [read] at total
  have positive : 0 < (Fintype.card (Cube d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_eq_zero.mp total).resolve_left positive.ne'

private theorem walshBlock_sign_read {J : Type} [Fintype J] (axis : J ↪ Fin d)
    (B : Matrix (Cube d) (Cube d) ℝ) (α : Matrix J J ℝ)
    (read : firstWalshIsometry axis * α * (firstWalshIsometry axis)ᵀ = B) :
    ∀ x y, B x y = ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ ^ 2) *
      ((fun j => bitSign (x (axis j))) ⬝ᵥ α *ᵥ (fun j => bitSign (y (axis j)))) := by
  let c := (Real.sqrt ((2 : ℝ) ^ d))⁻¹
  let E : Matrix (Cube d) J ℝ := Matrix.of fun x j => bitSign (x (axis j))
  have physical : firstWalshIsometry axis = c • E := by
    ext x j
    change c * PlanarHom.Boolean.character (PlanarHom.Boolean.unitBit (axis j)) x = c * bitSign (x (axis j))
    rw [← bitSign_eq_singletonWalsh]
  intro x y
  rw [← read,physical,Matrix.transpose_smul,Matrix.mul_smul, Matrix.smul_mul,Matrix.smul_mul,
    smul_smul,Matrix.smul_apply,smul_eq_mul,pow_two]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  change ((E * α) * Eᵀ) x y = (E x) ⬝ᵥ α *ᵥ E y
  rw [Matrix.dotProduct_mulVec]
  rfl

/-- Any nonzero skew log matrix has a nonzero group block in
the same space, with its exact signed physical coordinate form. -/
theorem exists_tiedSkewLogProjectionBlock
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (mul : ∀ A ∈ V, ∀ B ∈ V, A * B ∈ V)
    (shape : ∀ A : Matrix (Cube d) (Cube d) ℝ, Aᵀ = A →
      (A ∈ V ↔ ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β))
    (A : Matrix (Cube d) (Cube d) ℝ) (member : A ∈ V) (skew : Aᵀ = -A) (nonzero : A ≠ 0)
    (rows : ∀ i j, ∑ z, A i z = ∑ z, A j z) :
    ∃ (g : Fin groups) (B : Matrix (Cube d) (Cube d) ℝ)
      (α : Matrix {i : Fin d // group i = g} {i : Fin d // group i = g} ℝ) (μ : ℝ),
      B ∈ V ∧ α ≠ 0 ∧ αᵀ = -α ∧ 0 < μ ∧
      (∀ i, ∃ j, α j i ≠ 0) ∧ (∀ i, ∑ j, α j i ^ 2 = μ) ∧
      ∀ x y, B x y = ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ ^ 2) *
        ((fun j : {i : Fin d // group i = g} => bitSign (x j.val)) ⬝ᵥ
          α *ᵥ (fun j : {i : Fin d // group i = g} => bitSign (y j.val))) := by
  let Q := tiedWalshProjections group
  have allowed (c : ℝ) (β : Fin d → ℝ) (tied : ∀ i j, group i = group j → β i = β j) :
      cubeDisagreementLog c β ∈ V := by
    have symmetric : (cubeDisagreementLog c β)ᵀ = cubeDisagreementLog c β := by
      ext x y
      simp only [cubeDisagreementLog,Matrix.transpose_apply,Matrix.of_apply,eq_comm]
    exact (shape _ symmetric).mpr ⟨c,β,tied,rfl⟩
  have symSpan (C : Matrix (Cube d) (Cube d) ℝ) (memberC : C ∈ V) (sym : Cᵀ = C) :
      C ∈ Submodule.span ℝ (Set.range Q) := by
    obtain ⟨c,β,tied,rfl⟩ := (shape C sym).mp memberC
    exact tiedDisagreementLog_mem_projection_span group c β tied
  have qMem (g) : Q g ∈ V := tiedWalshProjections_mem_of_tiedLogs group V allowed g
  have commute (g) : Commute A (Q g) :=
    (commute_skew_of_pairwise_commuting_symmetric V mul
      (fun C c D d symC symD => tiedSpan_commutes group C D (symSpan C c symC) (symSpan D d symD))
      (qMem g) member (tiedWalshProjections_symmetric group g) skew).symm
  have symmetricSq : (A * A)ᵀ = A * A := by
    simp only [Matrix.transpose_mul,skew,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  obtain ⟨coeff,readSq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (symSpan (A * A) (mul _ member _ member) symmetricSq)
  obtain ⟨decompose,skewBlock,square⟩ := skew_eq_sum_of_orthogonalProjection_blocks A skew Q
    (by
      intro i j
      by_cases same : i = j
      · simpa only [Q, ite_eq_left same] using tiedWalshProjections_mul group i j
      · simpa only [Q, ite_eq_right same] using tiedWalshProjections_mul group i j)
    (tiedWalshProjections_symmetric group) commute coeff readSq.symm
  have zeroBlock : A * Q none = 0 := by
    ext x y
    rw [Matrix.mul_apply]
    change (∑ z, A x z * tiedWalshProjections group none z y) = 0
    simp only [tiedWalshProjections_zero_apply,← Finset.sum_mul,skew_uniform_rows_zero A skew rows,
      zero_mul]
  obtain ⟨g,live⟩ : ∃ g : Fin groups, A * Q (some g) ≠ 0 := by
    by_contra! all
    apply nonzero
    rw [decompose]
    exact Finset.sum_eq_zero (fun g _ => by cases g; exact zeroBlock; exact all _)
  let B := A * Q (some g)
  have idem : Q (some g) * Q (some g) = Q (some g) := by
    exact (tiedWalshProjections_mul group (some g) (some g)).trans (ite_eq_left rfl)
  have support : Q (some g) * B * Q (some g) = B := by
    dsimp only [B]
    rw [← Matrix.mul_assoc,← (commute (some g)).eq,Matrix.mul_assoc,idem,Matrix.mul_assoc,idem]
  let axis : {i : Fin d // group i = g} ↪ Fin d := Function.Embedding.subtype _
  let E := firstWalshIsometry axis
  have qRead : Q (some g) = E * Eᵀ := rfl
  let α := Eᵀ * B * E
  obtain ⟨skewα,squareα,readα⟩ := skew_isometry_coefficients E
    (firstWalshIsometry_transpose_mul axis) B (skewBlock (some g))
    (qRead ▸ support) (coeff (some g)) (qRead ▸ square (some g))
  have nonzeroα : α ≠ 0 := by
    intro zero
    apply live
    change B = 0
    change E * α * Eᵀ = B at readα
    rw [zero,Matrix.mul_zero,Matrix.zero_mul] at readα
    exact readα.symm
  obtain ⟨positive,liveColumns,norm⟩ :=
    liveColumns_of_nonzero_skew_square α skewα nonzeroα _ squareα
  exact ⟨g,B,α,-coeff (some g),mul _ member _ (qMem (some g)),nonzeroα,skewα,positive,liveColumns,norm,
    walshBlock_sign_read axis B α readα⟩

end SymPlGH.GHStatement
