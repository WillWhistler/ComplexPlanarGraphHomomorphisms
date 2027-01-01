module

public import SymPlGH.Problem.Native.NativeComponentReturn
public import SymPlGH.Problem.Native.NativeOwnerBankChart

/-!
# The weighted return on the original bank classes
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix ComplexOrder Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "η" => (1 : I → ℂ)
local notation "P₀" => C.split.codeAtom D.root

/-- A spatial normalizer anchored on the uniform vector fixes
the chosen common atom without changing the physical chart. -/
theorem preserves_root_of_anchoredPermutation
    (W : Matrix I I ℂ) (iso : Wᴴ * W = 1) (unit : W *ᵥ η = η)
    (p : Equiv.Perm Atom)
    (atoms : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) :
    Commute W P₀ := by
  have inverseFixes : Wᴴ *ᵥ η = η := by
    calc
      _ = Wᴴ *ᵥ (W *ᵥ η) := congrArg (Wᴴ *ᵥ ·) unit.symm
      _ = _ := by rw [Matrix.mulVec_mulVec,iso,Matrix.one_mulVec]
  have moves := congrArg (· *ᵥ η) (atoms D.root)
  change (W * P₀ * Wᴴ) *ᵥ η = C.split.codeAtom (p D.root) *ᵥ η at moves
  rw [← Matrix.mulVec_mulVec,inverseFixes,← Matrix.mulVec_mulVec,D.line D.root,
    ite_eq_left rfl,unit,D.line] at moves
  have fixes : p D.root = D.root := by
    by_contra off
    rw [ite_eq_right off] at moves
    exact one_ne_zero (congrFun moves (Classical.choice ‹Nonempty I›))
  have stable : W * P₀ * Wᴴ = P₀ := by
    rw [atoms D.root,fixes]
  change W * P₀ = P₀ * W
  calc
    _ = (W * P₀ * Wᴴ) * W := by rw [Matrix.mul_assoc,iso,Matrix.mul_one]
    _ = _ := by rw [stable]

omit [Nonempty I] in
/-- The nonnegative weighted return gives a permutation on the
already selected, original common colour classes. -/
theorem exists_weightedReturn_permutation (W B : Matrix I I ℂ)
    (iso : Wᴴ * W = 1) (preserves : Commute W P₀)
    (read : B * P₀ = W * P₀)
    (nonnegative : ∀ i j, 0 ≤ B i j) (transfer : ∀ i j, B i j = 0 → W i j = 0) :
    ∃ p : Equiv.Perm (Quotient D.classes),
      ∀ i j, Quotient.mk D.classes i ≠ p (Quotient.mk D.classes j) → W i j = 0 := by
  let _ : Fintype (Quotient D.classes) := Fintype.ofFinite _
  let c : ℂ := (Real.sqrt (D.size : ℝ) : ℂ)⁻¹
  let J := checkerboardComponentAverages (Quotient.mk D.classes) c
  have positive : 0 < c := by
    rw [show c = ((Real.sqrt (D.size : ℝ))⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
    exact Complex.zero_lt_real.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.sizeLive)))
  obtain ⟨Jiso,Jgram⟩ := checkerboardComponentAverages_classAverage D.classes D.size D.sizeLive D.sizes
  have projection : J * Jᴴ = P₀ := Jgram.trans D.average.symm
  have onChart : B * J = W * J := by
    have keep : P₀ * J = J := by
      rw [← projection,Matrix.mul_assoc,Jiso,Matrix.mul_one]
    simpa only [Matrix.mul_assoc,keep] using congrArg (· * J) read
  have commutes : Commute W (J * Jᴴ) := by rwa [projection]
  exact exists_componentPermutation_of_weightedReturn _ positive W B iso nonnegative transfer Jiso commutes onChart

end SymPlGH.TwoSorted.NativeBankShoreData
