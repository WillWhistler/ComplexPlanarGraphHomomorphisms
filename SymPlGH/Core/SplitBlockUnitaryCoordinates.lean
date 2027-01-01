module

public import SymPlGH.Core.SplitBlockKrausColumns
public import SymPlGH.Core.SplitMatrixBlockRepresentation
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# Unitary coordinates of a split star representation

Choose orthonormal columns in the image of one diagonal matrix
unit in each block. Transporting those columns by the other
matrix units gives an orthonormal basis in which each simple
block acts on its defining coordinate and leaves multiplicity
unchanged.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (d : Fin k → ℕ)

local notation "unit[" a "," i "," j "]" => blockMatrixUnit d a i j

private theorem blockMatrixUnit_dagger (a : Fin k) (i j : Fin (d a)) :
    (fun b => (unit[a,i,j] b)ᴴ) = unit[a,j,i] := by
  funext b
  by_cases same : b = a
  · subst b
    simp [blockMatrixUnit,Matrix.conjTranspose_single]
  · simp [blockMatrixUnit,Pi.single_eq_of_ne same]

private theorem blockMatrixUnit_mul_at (a : Fin k) (i j s t : Fin (d a)) :
    unit[a,i,j] * unit[a,s,t] = if j = s then unit[a,i,t] else 0 := by
  by_cases same : j = s
  · subst s
    rw [ite_eq_left rfl,blockMatrixUnit_mul]
  · rw [ite_eq_right same]
    funext b
    by_cases hb : b = a
    · subst b
      simp only [blockMatrixUnit,Pi.mul_apply,Pi.single_eq_same,Pi.zero_apply,
        Matrix.single_mul_single_of_ne (1 : ℂ) i j s same 1]
    · simp [blockMatrixUnit,Pi.single_eq_of_ne hb]

private theorem blockMatrixUnit_mul_across (a b : Fin k) (different : a ≠ b)
    (i j : Fin (d a)) (s t : Fin (d b)) :
    unit[a,i,j] * unit[b,s,t] = 0 := by
  funext c
  by_cases h : c = a
  · subst c
    simp [blockMatrixUnit,Pi.single_eq_of_ne different]
  · simp [blockMatrixUnit,Pi.single_eq_of_ne h]

private theorem mul_blockMatrixUnit (A : SplitMatrixProduct d) (a : Fin k) (i j : Fin (d a)) :
    A * unit[a,i,j] = ∑ u : Fin (d a), A a u i • unit[a,u,j] := by
  funext b
  by_cases hb : b = a
  · subst b
    ext x y
    simp only [blockMatrixUnit,Pi.mul_apply,Pi.single_eq_same,Finset.sum_apply,Pi.smul_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases hy : y = j
    · subst y
      rw [Matrix.mul_single_apply_same, mul_one]
      simp [Matrix.single]
    · rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j x y hy]
      simp [Matrix.single,Ne.symm hy]
  · simp [blockMatrixUnit,Pi.single_eq_of_ne hb]

variable (rho : SplitMatrixProduct d →ₐ[ℂ] Matrix I I ℂ)
  (starLaw : ∀ X : SplitMatrixProduct d, rho (fun a => (X a)ᴴ) = (rho X)ᴴ)
  (positive : ∀ a, 0 < d a)

include starLaw positive in
/-- The representation is unitarily conjugate to its literal
block diagonal matrix in the occupied coordinates. -/
theorem exists_splitBlockUnitaryCoordinates (faithful : Function.Injective rho) :
    ∃ (m : Fin k → ℕ) (W : Matrix I (SplitBlockCarrier d m) ℂ),
      (∀ a, 0 < m a) ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        ∀ X : SplitMatrixProduct d, rho X =
          W * Matrix.blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * Wᴴ := by
  let pivot (a : Fin k) : Fin (d a) := ⟨0,positive a⟩
  let P (a : Fin k) := rho unit[a,(pivot a),(pivot a)]
  have Pa (a : Fin k) : (P a)ᴴ = P a := by
    rw [show P a = rho unit[a,(pivot a),(pivot a)] from rfl,
      ← starLaw,blockMatrixUnit_dagger]
  have Pi (a : Fin k) : P a * P a = P a := by
    change rho _ * rho _ = rho _
    rw [← map_mul,blockMatrixUnit_mul]
  choose m F iso range using fun a => hermitianProjection_coordinates (P a) (Pi a) (Pa a)
  have mp (a : Fin k) : 0 < m a := by
    apply Nat.pos_of_ne_zero
    intro hz
    have zero : P a = 0 := by
      rw [← range a]
      ext x y
      let _ : IsEmpty (Fin (m a)) := ⟨fun u => by
        have small := u.isLt
        omega⟩
      rw [Matrix.mul_apply,Finset.sum_of_isEmpty]
      rfl
    have impossible : unit[a,(pivot a),(pivot a)] = 0 :=
      faithful (zero.trans (map_zero rho).symm)
    have e := congrArg (fun X : SplitMatrixProduct d => X a (pivot a) (pivot a)) impossible
    simp [blockMatrixUnit] at e
  let C (a : Fin k) (i : Fin (d a)) := rho unit[a,i,(pivot a)] * F a
  let W : Matrix I (SplitBlockCarrier d m) ℂ := Matrix.of fun x z => C z.1 z.2.1 x z.2.2
  have Cdag (a : Fin k) (i : Fin (d a)) : (C a i)ᴴ = (F a)ᴴ * rho unit[a,(pivot a),i] := by
    simp only [C,Matrix.conjTranspose_mul,← starLaw,blockMatrixUnit_dagger]
  have Corth (a b : Fin k) (i : Fin (d a)) (j : Fin (d b)) (different : a ≠ b) :
      (C a i)ᴴ * C b j = 0 := by
    rw [Cdag,show C b j = rho unit[b,j,(pivot b)] * F b from rfl,
      Matrix.mul_assoc,← Matrix.mul_assoc (rho unit[a,(pivot a),i]),← map_mul,
      blockMatrixUnit_mul_across d a b different,map_zero,Matrix.zero_mul,Matrix.mul_zero]
  have Csame (a : Fin k) (i j : Fin (d a)) :
      (C a i)ᴴ * C a j = if i = j then 1 else 0 := by
    rw [Cdag,show C a j = rho unit[a,j,(pivot a)] * F a from rfl,
      Matrix.mul_assoc,← Matrix.mul_assoc (rho unit[a,(pivot a),i]),← map_mul,
      blockMatrixUnit_mul_at]
    by_cases same : i = j
    · rw [ite_eq_left same,ite_eq_left same]
      change (F a)ᴴ * (P a * F a) = 1
      rw [← range a,Matrix.mul_assoc,iso a,Matrix.mul_one,iso a]
    · rw [ite_eq_right same,ite_eq_right same,map_zero,Matrix.zero_mul,Matrix.mul_zero]
  have Cprojection (a : Fin k) (i : Fin (d a)) :
      C a i * (C a i)ᴴ = rho unit[a,i,i] := by
    rw [Cdag,show C a i = rho unit[a,i,(pivot a)] * F a from rfl]
    calc
      _ = rho unit[a,i,(pivot a)] * (F a * (F a)ᴴ) * rho unit[a,(pivot a),i] := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [range a,show P a = rho unit[a,(pivot a),(pivot a)] from rfl,← map_mul,← map_mul,
          blockMatrixUnit_mul,blockMatrixUnit_mul]
  have Wiso : Wᴴ * W = 1 := by
    ext ⟨a,i,x⟩ ⟨b,j,y⟩
    change ((C a i)ᴴ * C b j) x y = _
    by_cases same : a = b
    · subst b
      rw [Csame a i j]
      by_cases equal : i = j
      · subst j
        by_cases point : x = y <;> simp [point,Matrix.one_apply]
      · simp [equal]
    · rw [Corth a b i j same]
      simp [same]
  have Wcoiso : W * Wᴴ = 1 := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_sigma]
    calc
      _ = ∑ a, ∑ i : Fin (d a), (C a i * (C a i)ᴴ) x y := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Fintype.sum_prod_type]
        rfl
      _ = _ := by
        simp only [Cprojection,← Matrix.sum_apply,← map_sum,blockMatrixUnit_sum,
          splitMatrixBlockId_sum,map_one]
  refine ⟨m,W,mp,Wiso,Wcoiso,fun X => ?_⟩
  have intertwine : rho X * W =
      W * Matrix.blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) := by
    ext x ⟨a,i,u⟩
    change (rho X * C a i) x u = _
    have read : rho X * C a i = ∑ j : Fin (d a), X a j i • C a j := by
      rw [show C a i = rho unit[a,i,(pivot a)] * F a from rfl,← Matrix.mul_assoc,← map_mul,
        mul_blockMatrixUnit,map_sum,Matrix.sum_mul]
      simp only [map_smul,Matrix.smul_mul,C]
    rw [read,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type]
      simp only [Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,Matrix.one_apply,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        Matrix.smul_apply,smul_eq_mul,W,Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    · intro b _ off
      apply Finset.sum_eq_zero
      intro pair _
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ off,mul_zero]
    · simp
  calc
    _ = (rho X * W) * Wᴴ := by rw [Matrix.mul_assoc,Wcoiso,Matrix.mul_one]
    _ = _ := by rw [intertwine]

end SymPlGH.CopyPartition
