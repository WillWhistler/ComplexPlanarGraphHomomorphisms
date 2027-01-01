module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial
public import SymPlGH.Core.NonnegativeUnitaryPermutation

/-!
# Component support of a positive checkerboard return

The component averages give an orthonormal basis of the
uniform code atom. Compressing the spatial unitary to that
basis yields a nonnegative matrix of component transitions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical ComplexOrder

variable {C S : Type*} [Fintype C] [Fintype S] [DecidableEq S]

/-- The column for a component is constant on that component
and zero elsewhere. -/
def checkerboardComponentAverages (component : C → S) (scale : ℂ) : Matrix C S ℂ :=
  Matrix.of fun a s => if component a = s then scale else 0

/-- A nonnegative read on the component averages forces the
spatial implementing unitary to have permutation-block support. -/
theorem exists_componentPermutation_of_weightedReturn (component : C → S) {scale : ℂ}
    (positive : 0 < scale) [DecidableEq C] (W B : Matrix C C ℂ)
    (isometry : Wᴴ * W = 1) (nonnegative : ∀ a b, 0 ≤ B a b)
    (transfer : ∀ a b, B a b = 0 → W a b = 0)
    (averages : let J := checkerboardComponentAverages component scale; Jᴴ * J = 1)
    (preserves : let J := checkerboardComponentAverages component scale; Commute W (J * Jᴴ))
    (read : let J := checkerboardComponentAverages component scale; B * J = W * J) :
    ∃ p : S ≃ S, ∀ a b, component a ≠ p (component b) → W a b = 0 := by
  let J := checkerboardComponentAverages component scale
  let U := Jᴴ * W * J
  have jIso : Jᴴ * J = 1 := averages
  have wCommute : W * (J * Jᴴ) = (J * Jᴴ) * W := preserves
  have uIso : Uᴴ * U = 1 := by
    calc
      _ = Jᴴ * (Wᴴ * ((J * Jᴴ) * W)) * J := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
        rw [← wCommute, ← Matrix.mul_assoc Wᴴ W, isometry, Matrix.one_mul,
          ← Matrix.mul_assoc Jᴴ J Jᴴ, jIso, Matrix.one_mul, jIso]
  have uCoiso : U * Uᴴ = 1 := mul_eq_one_comm.mp uIso
  have weighted : U = Jᴴ * B * J := by
    change B * J = W * J at read
    simp only [U, Matrix.mul_assoc, read]
  have entry (s t : S) : U s t = ∑ a, ∑ b, star (J a s) * B a b * J b t := by
    rw [weighted]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have jNonneg (a : C) (s : S) : 0 ≤ J a s := by
    change 0 ≤ if component a = s then scale else 0
    split_ifs
    · exact positive.le
    · exact le_rfl
  have termNonneg (s t : S) (a b : C) : 0 ≤ star (J a s) * B a b * J b t :=
    mul_nonneg (mul_nonneg (star_nonneg_iff.mpr (jNonneg a s)) (nonnegative a b)) (jNonneg b t)
  obtain ⟨p, pTable⟩ := exists_permutation_of_nonnegative_unitary U uIso uCoiso (fun s t => by
    rw [entry]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => termNonneg s t a b)))
  refine ⟨p, fun a b outside => transfer a b ?_⟩
  have zero : (∑ x, ∑ y, star (J x (component a)) * B x y * J y (component b)) = 0 := by
    rw [← entry, pTable, ite_eq_right outside]
  have rowZero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg (fun y _ => termNonneg (component a) (component b) x y))).mp zero a (Finset.mem_univ a)
  have zeroTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    termNonneg (component a) (component b) a y)).mp rowZero b (Finset.mem_univ b)
  have diag (x : C) : J x (component x) = scale := by
    change (if component x = component x then scale else 0) = scale
    exact ite_eq_left rfl
  rw [diag, diag] at zeroTerm
  exact (mul_eq_zero.mp ((mul_eq_zero.mp zeroTerm).resolve_right positive.ne')).resolve_left
    (star_ne_zero.mpr positive.ne')

variable {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
  [DecidableEq C] [Nonempty C]

end SymPlGH.CopyPartition
