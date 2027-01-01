module

public import SymPlGH.Problem.FirstWalshIsometry
public import SymPlGH.Problem.Ordinary.OrdinaryCubeSymmetricLog
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

attribute [local simp] Function.swap

/-!
# Walsh projections of the tied disagreement space

The constant matrix projects onto the zero Walsh label. A
single tied disagreement matrix is a linear combination of
that projection and the sum of the singleton projections in
its group. Distinct groups are orthogonal in the physical cube.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube character_zero unitBit)
open SymPlGH.SheetSelector (bitSign)
open scoped Matrix Classical BigOperators

variable {d groups : ℕ} (group : Fin d → Fin groups)

/-- The singleton labels belonging to one tie group. -/
def tiedWalshEmbedding (g : Fin groups) : {i : Fin d // group i = g} ↪ Cube d :=
  (Function.Embedding.subtype _).trans (singletonWalshEmbedding d)

def zeroWalshEmbedding (d : ℕ) : Unit ↪ Cube d :=
  ⟨fun _ _ => false,fun _ _ _ => Subsingleton.elim _ _⟩

/-- The zero-mode projection and the whole first-level projection
of each tie group, separated by the option label. -/
def tiedWalshProjections (group : Fin d → Fin groups) : Option (Fin groups) → Matrix (Cube d) (Cube d) ℝ
  | none => walshColumnProjection (zeroWalshEmbedding d)
  | some g => walshColumnProjection (tiedWalshEmbedding group g)

/-- Tied Walsh projections are symmetric. -/
theorem tiedWalshProjections_symmetric (g : Option (Fin groups)) :
    (tiedWalshProjections group g)ᵀ = tiedWalshProjections group g := by
  cases g
  · exact walshColumnProjection_transpose _
  · exact walshColumnProjection_transpose _

private theorem singletonWalsh_ne_zero (i : Fin d) : unitBit i ≠ (fun _ => false : Cube d) := by
  intro equal
  have entry := congrFun equal i
  simp [unitBit] at entry

/-- Tied Walsh projections are orthogonal idempotents. -/
theorem tiedWalshProjections_mul (g h : Option (Fin groups)) :
    tiedWalshProjections group g * tiedWalshProjections group h =
      if g = h then tiedWalshProjections group g else 0 := by
  rcases eq_or_ne g h with rfl | distinct
  · rw [ite_eq_left rfl]
    cases g
    · exact walshColumnProjection_idempotent _
    · exact walshColumnProjection_idempotent _
  · rw [ite_eq_right distinct]
    cases g with
    | none =>
      cases h with
      | none => exact (distinct rfl).elim
      | some h =>
        apply walshColumnProjection_mul_eq_zero
        intro _ j
        exact (singletonWalsh_ne_zero j.val).symm
    | some g =>
      cases h with
      | none =>
        apply walshColumnProjection_mul_eq_zero
        intro i _
        exact singletonWalsh_ne_zero i.val
      | some h =>
        apply walshColumnProjection_mul_eq_zero
        intro i j equal
        have same : i.val = j.val := (singletonWalshEmbedding d).injective equal
        exact distinct (congrArg some (i.property.symm.trans ((congrArg group same).trans j.property)))

/-- The constant tied Walsh projection has all entries `2^(-d)`. -/
theorem tiedWalshProjections_zero_apply (x y : Cube d) :
    tiedWalshProjections group none x y = ((2 : ℝ) ^ d)⁻¹ := by
  change walshColumnProjection (zeroWalshEmbedding d) x y = _
  rw [walshColumnProjection_apply]
  have one (j : Unit) (z : Cube d) : PlanarHom.Boolean.character (zeroWalshEmbedding d j) z = 1 :=
    character_zero z
  simp [one]

/-- The group Walsh projection is the normalized sum of sign products over the group. -/
theorem tiedWalshProjections_group_apply (g : Fin groups) (x y : Cube d) :
    tiedWalshProjections group (some g) x y = ((2 : ℝ) ^ d)⁻¹ *
      ∑ i : {i : Fin d // group i = g}, bitSign (x i.val) * bitSign (y i.val) := by
  change walshColumnProjection (tiedWalshEmbedding group g) x y = _
  rw [walshColumnProjection_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.sum_congr rfl
  intro i _
  change PlanarHom.Boolean.character (unitBit i.val) x * PlanarHom.Boolean.character (unitBit i.val) y =
    bitSign (x i.val) * bitSign (y i.val)
  rw [← bitSign_eq_singletonWalsh, ← bitSign_eq_singletonWalsh]

def tiedDisagreement (g : Fin groups) : Matrix (Cube d) (Cube d) ℝ :=
  cubeDisagreementLog 0 (fun i => if group i = g then 1 else 0)

private theorem tiedDisagreement_eq (g : Fin groups) :
    tiedDisagreement group g =
      (((2 : ℝ) ^ d) / 2) • ((Fintype.card {i : Fin d // group i = g} : ℝ) •
        tiedWalshProjections group none - tiedWalshProjections group (some g)) := by
  ext x y
  let diff (i : Fin d) : ℝ := if x i = y i then 0 else 1
  have read (i : Fin d) : diff i = (1 - bitSign (x i) * bitSign (y i)) / 2 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [diff,bitSign,hx,hy]
  have partition : tiedDisagreement group g x y = ∑ i : {i : Fin d // group i = g}, diff i.val := by
    change (0 : ℝ) + (∑ i : Fin d, if x i = y i then 0 else if group i = g then 1 else 0) = _
    rw [zero_add]
    rw [show (∑ i : {i : Fin d // group i = g}, diff i.val) =
      ∑ i ∈ Finset.univ.filter (fun i => group i = g), diff i from
        by simpa only [Finset.subtype_univ] using
          Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i : Fin d => group i = g) diff]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : group i = g <;> by_cases bit : x i = y i <;> simp [diff,same,bit]
  rw [partition]
  simp_rw [read]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, tiedWalshProjections_zero_apply,
    tiedWalshProjections_group_apply]
  have nonzero : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

private theorem constant_eq_zeroWalsh (c : ℝ) :
    (Matrix.of fun _ _ => c : Matrix (Cube d) (Cube d) ℝ) =
      (c * (2 : ℝ) ^ d) • tiedWalshProjections group none := by
  ext i j
  rw [Matrix.smul_apply,tiedWalshProjections_zero_apply,smul_eq_mul,mul_assoc,
    mul_inv_cancel₀ (by positivity),mul_one,Matrix.of_apply]

/-- The tied disagreement lies in the span of the Walsh projections. -/
theorem tiedDisagreement_mem_span (g : Fin groups) :
    tiedDisagreement group g ∈ Submodule.span ℝ (Set.range (tiedWalshProjections group)) := by
  rw [tiedDisagreement_eq]
  let V := Submodule.span ℝ (Set.range (tiedWalshProjections group))
  have p (h : Option (Fin groups)) : tiedWalshProjections group h ∈ V :=
    Submodule.subset_span ⟨h,rfl⟩
  exact V.smul_mem _ (V.sub_mem (V.smul_mem _ (p none)) (p (some g)))

/-- The symmetric part of the tied logarithm space is the span
of the zero and grouped singleton projections. -/
theorem tiedDisagreementLog_mem_projection_span
    (c : ℝ) (β : Fin d → ℝ) (tied : ∀ i j, group i = group j → β i = β j) :
    cubeDisagreementLog c β ∈ Submodule.span ℝ (Set.range (tiedWalshProjections group)) := by
  let param (g : Fin groups) : ℝ :=
    if existsRep : ∃ i, group i = g then β (Classical.choose existsRep) else 0
  have parameters (i : Fin d) : param (group i) = β i := by
    have yes : ∃ j, group j = group i := ⟨i,rfl⟩
    simp only [param,dite_eq_left yes]
    exact tied _ _ (Classical.choose_spec yes)
  have read : cubeDisagreementLog c β = Matrix.of (fun _ _ => c) +
      ∑ g, param g • tiedDisagreement group g := by
    ext x y
    simp only [cubeDisagreementLog, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,tiedDisagreement,zero_add]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : x i = y i
    · simp [same]
    · simp [same, ← parameters i]
  rw [read,constant_eq_zeroWalsh group c]
  let V := Submodule.span ℝ (Set.range (tiedWalshProjections group))
  exact V.add_mem (V.smul_mem _ (Submodule.subset_span ⟨none,rfl⟩))
    (V.sum_mem fun g _ => V.smul_mem _ (tiedDisagreement_mem_span group g))

/-- Each projector belongs to a real linear space containing
all the tied disagreement tables. -/
theorem tiedWalshProjections_mem_of_tiedLogs
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (allowed : ∀ c β, (∀ i j, group i = group j → β i = β j) → cubeDisagreementLog c β ∈ V)
    (g : Option (Fin groups)) :
    tiedWalshProjections group g ∈ V := by
  have zeroProj : tiedWalshProjections group none ∈ V := by
    have point := allowed (((2 : ℝ) ^ d)⁻¹) (fun _ => 0) (fun _ _ _ => rfl)
    convert point using 1
    ext x y
    simp only [tiedWalshProjections_zero_apply,cubeDisagreementLog,Matrix.of_apply,ite_self,
      Finset.sum_const_zero,add_zero]
  cases g with
  | none => exact zeroProj
  | some h =>
    have discord : tiedDisagreement group h ∈ V :=
      allowed 0 (fun i => if group i = h then 1 else 0) (fun i j same => by rw [same])
    have rearranged : tiedWalshProjections group (some h) =
        (Fintype.card {i : Fin d // group i = h} : ℝ) • tiedWalshProjections group none -
          (2 / ((2 : ℝ) ^ d)) • tiedDisagreement group h := by
      rw [tiedDisagreement_eq,smul_smul]
      have scalar : (2 / (2 : ℝ) ^ d) * (((2 : ℝ) ^ d) / 2) = 1 := by
        field_simp
      rw [scalar,one_smul,sub_sub_cancel]
    rw [rearranged]
    exact V.sub_mem (V.smul_mem _ zeroProj) (V.smul_mem _ discord)

end SymPlGH.GHStatement
