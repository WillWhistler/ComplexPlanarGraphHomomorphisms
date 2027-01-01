module

public import SymPlGH.Problem.Native.NativeCodeKrausAtoms
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# The unique uniform atom of the native code

The original all-ones rank-one matrix is fixed by the common
anchored channel. Its commutation with the code projections leaves
the uniform vector in a unique nonzero atom, with eigenvalue one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom

/-- Exactly one of the common code atoms fixes the nonzero physical
uniform vector. All the other atoms annihilate it. -/
theorem existsUnique_uniformCodeAtom :
    ∃! a₀ : Atom, ∀ a, A a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0 := by
  let eta : I → ℂ := 1
  let J : Matrix I I ℂ := fun _ _ => 1
  let q : ℂ := Fintype.card I
  let u (a : Atom) : ℂ := (∑ i, (A a *ᵥ eta) i) / q
  let i₀ : I := Classical.choice ‹Nonempty I›
  have live : eta ≠ 0 := fun zero => one_ne_zero (congrFun zero i₀)
  have qLive : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have fixed : C.expectation *ᵥ entries J = entries J := C.member.1.uniform
  have evaluate (z : I → ℂ) : J *ᵥ z = (∑ i, z i) • eta := by
    funext i
    simp [J, eta, Matrix.mulVec, dotProduct]
  have unit : J *ᵥ eta = q • eta := by
    rw [evaluate]
    simp [q, eta]
  have eigen (a : Atom) : A a *ᵥ eta = u a • eta := by
    have commute := (C.split.codeAtom_commutes_of_expectationFixed J fixed a).eq
    have moved := congrArg (fun M : Matrix I I ℂ => M *ᵥ eta) commute
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unit, Matrix.mulVec_smul, evaluate] at moved
    apply (smul_right_injective (I → ℂ) qLive)
    change q • (A a *ᵥ eta) = q • (u a • eta)
    rw [smul_smul]
    have scalar : q * u a = ∑ i, (A a *ᵥ eta) i := mul_div_cancel₀ _ qLive
    rw [scalar]
    exact moved.symm
  have casesValue (a : Atom) : u a = 0 ∨ u a = 1 := by
    have idempot : u a • (u a • eta) = u a • eta := by
      calc
        _ = A a *ᵥ (A a *ᵥ eta) := by rw [eigen a, Matrix.mulVec_smul, eigen a]
        _ = _ := by rw [Matrix.mulVec_mulVec, C.split.codeAtom_mul, ite_eq_left rfl, eigen a]
    have value : u a * u a = u a := by
      simpa only [Pi.smul_apply, smul_eq_mul, eta, Pi.one_apply, mul_one] using congrFun idempot i₀
    have equation : u a * (u a - 1) = 0 := by rw [mul_sub, mul_one, value, sub_self]
    exact (mul_eq_zero.mp equation).imp id sub_eq_zero.mp
  obtain ⟨a₀, atA₀⟩ : ∃ a : Atom, u a = 1 := by
    by_contra! none
    have vanishes (a : Atom) : u a = 0 := (casesValue a).resolve_right (none a)
    have resolve := congrArg (fun M : Matrix I I ℂ => M *ᵥ eta) C.split.codeAtom_sum
    simp only [Matrix.sum_mulVec, eigen, vanishes, zero_smul, Finset.sum_const_zero, Matrix.one_mulVec] at resolve
    exact live resolve.symm
  have line (a : Atom) : A a *ᵥ eta = if a = a₀ then eta else 0 := by
    by_cases equal : a = a₀
    · subst a
      rw [ite_eq_left rfl, eigen, atA₀, one_smul]
    · have zero : u a = 0 := (casesValue a).resolve_right fun one => by
        have repeated : (A a * A a₀) *ᵥ eta = eta := by
          rw [← Matrix.mulVec_mulVec, eigen a₀, atA₀, one_smul, eigen a, one, one_smul]
        rw [C.split.codeAtom_mul, ite_eq_right equal, Matrix.zero_mulVec] at repeated
        exact live repeated.symm
      rw [ite_eq_right equal, eigen, zero, zero_smul]
  refine ⟨a₀, line, fun b atB => ?_⟩
  by_contra different
  have bad := atB b
  rw [ite_eq_left rfl] at bad
  have other := line b
  rw [ite_eq_right different] at other
  exact live (bad.symm.trans other)

end SymPlGH.TwoSorted.NativeUniformCodeModel
