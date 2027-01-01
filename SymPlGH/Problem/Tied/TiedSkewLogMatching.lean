module

public import SymPlGH.Problem.Tied.TiedSkewLogProjectionBlock
public import SymPlGH.Core.SignedTropicalCubeMatching

@[expose] public section

attribute [local simp] Function.swap

/-!
# A tied skew log block is paired in the original bits

Only the bits of the selected group enter the skew block.
Its max-plus square is symmetric. The tied disagreement
description of that square gives the same Hamming coefficient
at every selected bit and zero at every other bit.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube unitBit)
open SymPlGH.SheetSelector (bitSign)
open SymPlGH
open scoped Classical BigOperators Matrix

variable {d groups : ℕ} (group : Fin d → Fin groups)

private theorem tiedBlock_tropical_hamming
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (shape : ∀ A : Matrix (Cube d) (Cube d) ℝ, Aᵀ = A → A ∈ V →
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β)
    (g : Fin groups) (α : Matrix {i : Fin d // group i = g} {i : Fin d // group i = g} ℝ)
    (skew : αᵀ = -α)
    (scale : ℝ) (positive : 0 < scale)
    (B : Matrix (Cube d) (Cube d) ℝ) (member : B ∈ V)
    (read : ∀ x y, B x y = scale *
      ((fun j : {i : Fin d // group i = g} => bitSign (x j.val)) ⬝ᵥ
        α *ᵥ (fun j : {i : Fin d // group i = g} => bitSign (y j.val)))) :
    ∃ mass : ℝ, ∀ x y, tropicalSeries B B x y =
      mass * ∑ j : {i : Fin d // group i = g}, if x j.val = y j.val then 0 else 1 := by
  let J := {i : Fin d // group i = g}
  let bits (x : Cube d) (j : J) := x j.val
  have covers : Function.Surjective bits := by
    intro b
    refine ⟨fun i => if h : group i = g then b ⟨i,h⟩ else false,funext fun j => ?_⟩
    change (if h : group j.val = g then b ⟨j.val,h⟩ else false) = b j
    rw [dite_eq_left j.property]
  let T := tropicalSeries B B
  let sign (x : Cube d) : J → ℝ := bitSign ∘ bits x
  have norm (x y : Cube d) : T x y = scale * ∑ j, |(α *ᵥ (sign y - sign x)) j| :=
    tropicalSeries_apply_of_signCubeSkew bits covers α skew scale positive.le B read x y
  have symmetric : Tᵀ = T := by
    ext x y
    change T y x = T x y
    rw [norm,norm,show sign x - sign y = -(sign y - sign x) by abel,Matrix.mulVec_neg]
    simp only [Pi.neg_apply,abs_neg]
  have diagonal (x : Cube d) : T x x = 0 := by
    simp only [norm,sub_self,Matrix.mulVec_zero,Pi.zero_apply,abs_zero,Finset.sum_const_zero,mul_zero]
  obtain ⟨c,β,tied,law⟩ := shape T symmetric (tropicalSeries_mem_of_logExpSeries V series member member)
  let zero : Cube d := fun _ => false
  have zeroC : c = 0 := by
    have atZero := diagonal zero
    rwa [law,show cubeDisagreementLog c β zero zero = c by simp [cubeDisagreementLog]] at atZero
  have atBit (i : Fin d) : T zero (unitBit i) = β i := by
    rw [law]
    change c + (∑ j, if zero j = unitBit i j then 0 else β j) = _
    rw [zeroC,zero_add,Finset.sum_eq_single i]
    · simp [zero,unitBit]
    · intro j _ different
      simp [zero,unitBit,different]
    · simp
  have inactive (i : Fin d) (outside : group i ≠ g) : β i = 0 := by
    have signEqual : sign (unitBit i) = sign zero := by
      funext j
      have distinct : j.val ≠ i := fun equal => outside ((congrArg group equal).symm.trans j.property)
      simp [sign,bits,unitBit,zero,distinct]
    rw [← atBit, norm, signEqual, sub_self, Matrix.mulVec_zero]
    simp
  let mass : ℝ := if h : Nonempty J then β (Classical.choice h).val else 0
  have inside (i : J) : β i.val = mass := by
    have pos : Nonempty J := ⟨i⟩
    simp only [mass,dite_eq_left pos]
    exact tied _ _ (i.property.trans (Classical.choice pos).property.symm)
  refine ⟨mass,fun x y => ?_⟩
  change T x y = _
  rw [law]
  change c + (∑ j, if x j = y j then 0 else β j) =
    mass * ∑ j : J, if x j.val = y j.val then 0 else 1
  rw [zeroC,zero_add]
  rw [show (∑ j : J, if x j.val = y j.val then (0 : ℝ) else 1) =
    ∑ j ∈ Finset.univ.filter (fun j => group j = g), if x j = y j then 0 else 1 from
      by simpa only [Finset.subtype_univ] using
        Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Fin d => group j = g)
          (fun j => if x j = y j then (0 : ℝ) else 1)]
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases test : group j = g
  · have beta : β j = mass := inside ⟨j,test⟩
    by_cases equal : x j = y j <;> simp [test,beta,equal]
  · simp [test,inactive j test]

/-- A nonzero skew log in a component with the tied symmetric
part produces a fixed-point-free pairing in one group of its
original singleton bits. -/
theorem exists_tiedSkewLogMatching
    (V : Submodule ℝ (Matrix (Cube d) (Cube d) ℝ))
    (mul : ∀ A ∈ V, ∀ B ∈ V, A * B ∈ V)
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (shape : ∀ A : Matrix (Cube d) (Cube d) ℝ, Aᵀ = A →
      (A ∈ V ↔ ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β))
    (A : Matrix (Cube d) (Cube d) ℝ) (member : A ∈ V) (skew : Aᵀ = -A) (nonzero : A ≠ 0)
    (rows : ∀ i j, ∑ z, A i z = ∑ z, A j z) :
    ∃ (g : Fin groups) (B : Matrix (Cube d) (Cube d) ℝ)
      (α : Matrix {i : Fin d // group i = g} {i : Fin d // group i = g} ℝ) (μ : ℝ),
      B ∈ V ∧ α ≠ 0 ∧ αᵀ = -α ∧ 0 < μ ∧ (∀ i, ∑ j, α j i ^ 2 = μ) ∧
      (∀ x y, B x y = ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ ^ 2) *
        ((fun j : {i : Fin d // group i = g} => bitSign (x j.val)) ⬝ᵥ
          α *ᵥ (fun j : {i : Fin d // group i = g} => bitSign (y j.val)))) ∧
      ∃ matching : {i : Fin d // group i = g} ≃ {i : Fin d // group i = g},
        Function.Involutive matching ∧ (∀ j, matching j ≠ j) ∧
        ∀ i j, α i j ≠ 0 ↔ i = matching j := by
  obtain ⟨g,B,α,μ,inV,live,skewα,positive,columns,norm,read⟩ :=
    exists_tiedSkewLogProjectionBlock group V mul shape A member skew nonzero rows
  let J := {i : Fin d // group i = g}
  let bits (x : Cube d) (j : J) := x j.val
  have covers : Function.Surjective bits := by
    intro b
    refine ⟨fun i => if h : group i = g then b ⟨i,h⟩ else false,funext fun j => ?_⟩
    change (if h : group j.val = g then b ⟨j.val,h⟩ else false) = b j
    rw [dite_eq_left j.property]
  let scale := (Real.sqrt ((2 : ℝ) ^ d))⁻¹ ^ 2
  have scalePositive : 0 < scale := by dsimp [scale]; positivity
  obtain ⟨mass,distance⟩ := tiedBlock_tropical_hamming group V series
    (fun C symmetric inside => (shape C symmetric).mp inside) g α skewα scale scalePositive B inV read
  refine ⟨g,B,α,μ,inV,live,skewα,positive,norm,read,?_⟩
  exact exists_skewMatching_of_tropicalHamming bits covers α skewα columns scale scalePositive
    B read mass distance

end SymPlGH.GHStatement
