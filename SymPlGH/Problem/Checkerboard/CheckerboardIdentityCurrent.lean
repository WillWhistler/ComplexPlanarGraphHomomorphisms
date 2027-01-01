module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedIdentityAnchor
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnSquare

/-!
# The common-code identity current

The common atoms give the occupied chart at the identity
unitary. The rectangular chart rows are zero off the
component blocks and have normalized square norm on them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
    (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "Id" => (1 : Matrix I I ℂ)

private theorem sqrtNat_star_mul (n : ℕ) :
    star (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  rw [show star (Real.sqrt (n : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) from Complex.conj_ofReal _,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The common atom chart has square row norm zero or the inverse
physical shore cardinal, as required by its two-site passage. -/
theorem identityCurrent_rowNorm (a₀ : Atom)
    (line : ∀ a, A a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R host).Finite)
    (a b : I) :
    let v (g : Atom) := C.carriedAtomProbeChart Id a₀ (a,b) g
    star v ⬝ᵥ v = 0 ∨ (Fintype.card I : ℂ) * (star v ⬝ᵥ v) = 1 := by
  intro v
  obtain ⟨classes,size,positive,sizes,_,uniform⟩ :=
    C.exists_nativeUniformAtomComponents a₀ line typed complete finite
  obtain ⟨count,_,support,flat⟩ :=
    C.flatCodeAtoms_of_uniformClassAverage a₀ classes size positive sizes uniform finite
  have entry (g : Atom) : v g = (C.codeAtomLength a₀)⁻¹ * A g a b := by
    simp only [v, C.carriedAtomProbeChart_entry, Matrix.one_mul]
  by_cases same : classes.r a b
  · right
    have atomTrace (g : Atom) : (A g).trace = (C.split.size a₀ : ℂ) := by
      rw [C.split.codeAtom_trace, C.oneMultiplicity, mul_one, C.uniformSize g a₀]
    have total := congrArg Matrix.trace C.split.codeAtom_sum
    rw [Matrix.trace_sum, Matrix.trace_one] at total
    simp only [atomTrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, count] at total
    have len : star (C.codeAtomLength a₀) * C.codeAtomLength a₀ = (C.split.size a₀ : ℂ) :=
      sqrtNat_star_mul (C.split.size a₀)
    have sizeLive : (size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    have rankLive : (C.split.size a₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos a₀).ne'
    have modulus (g : Atom) : star (A g a b) * A g a b = (size : ℂ)⁻¹ ^ 2 := by
      calc
        _ = (‖A g a b‖ : ℂ) ^ 2 := Complex.conj_mul' (A g a b)
        _ = _ := by rw [flat g a b same, Complex.ofReal_inv, Complex.ofReal_natCast]
    have term (g : Atom) :
        star (v g) * v g = (C.split.size a₀ : ℂ)⁻¹ * (size : ℂ)⁻¹ ^ 2 := by
      rw [entry, star_mul, star_inv₀]
      calc
        _ = ((star (C.codeAtomLength a₀))⁻¹ * (C.codeAtomLength a₀)⁻¹) * (star (A g a b) * A g a b) := by ring
        _ = _ := by rw [← mul_inv_rev, mul_comm (C.codeAtomLength a₀) (star (C.codeAtomLength a₀)), len, modulus]
    simp only [dotProduct, Pi.star_apply, term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, count, ← total]
    field_simp [sizeLive, rankLive]
  · left
    simp only [dotProduct, Pi.star_apply, entry, support _ _ _ same, mul_zero, star_zero, Finset.sum_const_zero]

end SymPlGH.TwoSorted.NativeUniformCodeModel
