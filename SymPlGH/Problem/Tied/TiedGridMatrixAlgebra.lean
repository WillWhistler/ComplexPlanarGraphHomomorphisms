module

public import SymPlGH.Problem.GridClosureTies
public import PlanarHom.BooleanTensorSpectral

/-!
# Exact operations on two-entry factors with ties

Series and entrywise multiplication act independently on each
pair of entries. The inverse of a strict Ising tensor uses the
same tied factors, with the two-by-two inverse read explicitly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube W tensor)
open scoped Classical BigOperators Matrix

variable {d : ℕ} {G : Type}

/-- The tied two-entry matrix on the cube: the product over coordinates of `a` on agreement and `b`
    on disagreement, taken at the group of each coordinate. -/
def tiedGridMatrix {K : Type} [CommMonoid K] (group : Fin d → G)
    (a b : G → K) : Matrix (Cube d) (Cube d) K :=
  fun x y => ∏ j, if x j = y j then a (group j) else b (group j)

/-- The tied grid matrix with scale 1 is the cube tensor of the tied weights. -/
theorem tiedGridMatrix_eq_tensor (group : Fin d → G) (ρ : G → ℝ) :
    tiedGridMatrix group 1 ρ = Matrix.of (tensor (ρ ∘ group)) := rfl

/-- Products of tied grid matrices are tied grid matrices. -/
theorem tiedGridMatrix_mul {K : Type} [CommRing K] (group : Fin d → G)
    (a b c e : G → K) :
    tiedGridMatrix group a b * tiedGridMatrix group c e =
      tiedGridMatrix group (fun g => a g * c g + b g * e g) (fun g => a g * e g + b g * c g) := by
  let A (j : Fin d) : Matrix Bool Bool K := fun x y => if x = y then a (group j) else b (group j)
  let B (j : Fin d) : Matrix Bool Bool K := fun x y => if x = y then c (group j) else e (group j)
  change PlanarHom.BooleanTensorSpectral.tensor A * PlanarHom.BooleanTensorSpectral.tensor B =
    PlanarHom.BooleanTensorSpectral.tensor (fun j => fun x y =>
      if x = y then a (group j) * c (group j) + b (group j) * e (group j)
      else a (group j) * e (group j) + b (group j) * c (group j))
  rw [PlanarHom.BooleanTensorSpectral.tensor_mul]
  congr 1
  funext j
  ext x y
  rw [Matrix.mul_apply]
  cases x <;> cases y <;> simp [A,B] <;> ring

/-- Entrywise products of tied grid matrices are tied grid matrices. -/
theorem tiedGridMatrix_hadamard {K : Type} [CommMonoid K] (group : Fin d → G)
    (a b c e : G → K) :
    tiedGridMatrix group a b ⊙ tiedGridMatrix group c e =
      tiedGridMatrix group (a*c) (b*e) := by
  ext x y
  simp only [Matrix.hadamard_apply,tiedGridMatrix,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by
    by_cases same : x j = y j <;> simp [same]

/-- The identity is a tied grid matrix. -/
theorem tiedGridMatrix_one {K : Type} [CommRing K] (group : Fin d → G) :
    tiedGridMatrix group (1 : G → K) 0 = 1 := by
  have read (j : Fin d) :
      (fun x y : Bool => if x = y then (1 : G → K) (group j) else (0 : G → K) (group j)) =
        (1 : Matrix Bool Bool K) := by
    funext x y
    simp only [Pi.one_apply,Pi.zero_apply,Matrix.one_apply]
  change PlanarHom.BooleanTensorSpectral.tensor
    (fun j => fun x y => if x = y then (1 : G → K) (group j) else (0 : G → K) (group j)) = 1
  rw [show (fun j => fun x y => if x = y then (1 : G → K) (group j) else (0 : G → K) (group j)) =
    (fun _ => (1 : Matrix Bool Bool K)) from funext read,PlanarHom.BooleanTensorSpectral.tensor_one]

/-- Powers of tied grid matrices are tied grid matrices. -/
theorem exists_tiedGridMatrix_power {K : Type} [CommRing K] (group : Fin d → G)
    (a b : G → K) (n : ℕ) :
    ∃ u v : G → K, (tiedGridMatrix group a b) ^ n = tiedGridMatrix group u v := by
  induction n with
  | zero => exact ⟨1,0,by rw [pow_zero,tiedGridMatrix_one]⟩
  | succ n ih =>
    obtain ⟨u,v,exactRead⟩ := ih
    rw [pow_succ,exactRead,tiedGridMatrix_mul]
    exact ⟨_,_,rfl⟩

/-- Tied grid matrices commute. -/
theorem tiedGridMatrix_mul_comm {K : Type} [CommRing K] (group : Fin d → G)
    (a b c e : G → K) :
    tiedGridMatrix group a b * tiedGridMatrix group c e =
      tiedGridMatrix group c e * tiedGridMatrix group a b := by
  rw [tiedGridMatrix_mul,tiedGridMatrix_mul]
  congr 1
  · funext g; ring
  · funext g; ring

private theorem tiedGridMatrix_inverse
    (group : Fin d → G) (ρ : G → ℝ)
    (strict : ∀ j, 0 < ρ (group j) ∧ ρ (group j) < 1) :
    ∃ a b : G → ℝ,
      tiedGridMatrix group a b * tiedGridMatrix group 1 ρ = 1 ∧
      tiedGridMatrix group 1 ρ * tiedGridMatrix group a b = 1 := by
  let a (g : G) := (1 - ρ g ^ 2)⁻¹
  let b (g : G) := -a g * ρ g
  have left : tiedGridMatrix group a b * tiedGridMatrix group 1 ρ = 1 := by
    rw [tiedGridMatrix_mul,← tiedGridMatrix_one group]
    ext x y
    unfold tiedGridMatrix
    apply Finset.prod_congr rfl
    intro j _
    let g := group j
    have live : 1 - ρ g ^ 2 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (pow_lt_one₀ (strict j).1.le (strict j).2 (by decide)))
    by_cases same : x j = y j
    · rw [ite_eq_left same,ite_eq_left same]
      change a g * 1 + b g * ρ g = 1
      calc
        _ = a g * (1 - ρ g ^ 2) := by unfold b; ring
        _ = _ := inv_mul_cancel₀ live
    · simp only [ite_eq_right same]
      change a g * ρ g + b g * 1 = 0
      unfold b
      ring
  exact ⟨a,b,left,(tiedGridMatrix_mul_comm group 1 ρ a b).trans left⟩

private theorem mul_pow_eq_one_of_mul_eq_one
    {R : Type} [Monoid R] (A B : R) (inverse : A * B = 1) (n : ℕ) :
    A ^ n * B ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A,pow_succ' B]
    calc
      _ = (A ^ n * (A * B)) * B ^ n := by simp only [mul_assoc]
      _ = _ := by rw [inverse,mul_one,ih]

/-- Once the normalized positive series sandwich uses the tied
coordinates, undoing the copies yields the original mixture with
the same ties and an outer scalar. -/
theorem exists_scaledTiedMatrix_of_positiveSeriesSandwich
    (group : Fin d → G) (ρ τ : G → ℝ)
    (strict : ∀ j, 0 < ρ (group j) ∧ ρ (group j) < 1)
    (S : Matrix (Cube d) (Cube d) ℝ) (n : ℕ) (c : ℝ)
    (read : let R := tiedGridMatrix group 1 ρ
      R ^ n * (S ⊙ R) * R ^ n = c • tiedGridMatrix group 1 τ) :
    ∃ a b : G → ℝ, S = c • tiedGridMatrix group a b := by
  let R := tiedGridMatrix group 1 ρ
  obtain ⟨a,b,left,right⟩ := tiedGridMatrix_inverse group ρ strict
  let V := tiedGridMatrix group a b
  have undo (A : Matrix (Cube d) (Cube d) ℝ) :
      V ^ n * (R ^ n * A * R ^ n) * V ^ n = A := by
    calc
      _ = (V ^ n * R ^ n) * A * (R ^ n * V ^ n) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_pow_eq_one_of_mul_eq_one V R left,mul_pow_eq_one_of_mul_eq_one R V right,
          Matrix.one_mul,Matrix.mul_one]
  have unscaled : S ⊙ R = c • (V ^ n * tiedGridMatrix group 1 τ * V ^ n) := by
    have applied := congrArg (fun A : Matrix (Cube d) (Cube d) ℝ => V ^ n * A * V ^ n) read
    rw [undo,Matrix.mul_smul,Matrix.smul_mul] at applied
    exact applied
  let U := tiedGridMatrix group (1 : G → ℝ) (fun g => (ρ g)⁻¹)
  have reciprocal (x y : Cube d) : R x y * U x y = 1 := by
    simp only [R,U,tiedGridMatrix,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    by_cases same : x j = y j
    · simp [same]
    · simp only [ite_eq_right same,mul_inv_cancel₀ (strict j).1.ne']
  have Sread : (S ⊙ R) ⊙ U = S := by
    ext x y
    simp only [Matrix.hadamard_apply,mul_assoc,reciprocal,mul_one]
  obtain ⟨a₀,b₀,vPower⟩ := exists_tiedGridMatrix_power group a b n
  rw [← Sread,unscaled,Matrix.smul_hadamard,vPower,tiedGridMatrix_mul,
    tiedGridMatrix_mul,show U = tiedGridMatrix group (1 : G → ℝ) (fun g => (ρ g)⁻¹) from rfl,
    tiedGridMatrix_hadamard]
  exact ⟨_,_,rfl⟩

end SymPlGH.TwoSorted
