module

public import SymPlGH.Evaluation.Odd.Fine.FineComponent

/-!
# A passing component below a passing projection (Lemma 15.16)

See Lemma 15.16.

Below a nonzero passing projection `e`, a nonzero passing projection `z` of least rank among those with `z e = z`
is a passing component: every passing projection `q` has `q z = z` or `q z = 0` (`exists_passingComponent_le`).
Indeed `q z` is a passing projection (`PassingProj.mul`) below `z` and below `e`, so if it is not zero its rank is at
least that of `z`, and a projection below `z` of the same rank is `z` (`proj_eq_of_le_of_rank`). For the fine strands
on a slot resolution this gives a passing component of the fine reference below any nonzero passing projection, with
orthonormal coordinates of its range (`FineCodeData.exists_strandComponent_le`), in the form of
`FineCodeData.exists_strandComponent`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure

section Below

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
  {c : ∀ j, Matrix (Y j × X) (X × Y j) ℂ}

/-- **A passing component below a passing projection**: below a nonzero passing projection `e` there is a nonzero
passing projection `z` with `z e = z` such that every passing projection `q` has `q z = z` or `q z = 0`. -/
theorem exists_passingComponent_le (cu' : ∀ j, c j * (c j)ᴴ = 1) {e : Matrix X X ℂ}
    (he : PassingProj m η laws c e) (he0 : e ≠ 0) :
    ∃ z, PassingProj m η laws c z ∧ z ≠ 0 ∧ z * e = z ∧
      ∀ q, PassingProj m η laws c q → q * z = z ∨ q * z = 0 := by
  classical
  have ex : ∃ n, ∃ z, PassingProj m η laws c z ∧ z ≠ 0 ∧ z * e = z ∧ z.rank = n :=
    ⟨_, e, he, he0, he.idem, rfl⟩
  obtain ⟨z, hz, hz0, hze, hzr⟩ := Nat.find_spec ex
  refine ⟨z, hz, hz0, hze, fun q hq => ?_⟩
  by_cases h0 : q * z = 0
  · exact Or.inr h0
  left
  have hw := hq.mul cu' hz
  have le : z * (q * z) = q * z := by
    calc z * (q * z) = z * q * z := (Matrix.mul_assoc _ _ _).symm
      _ = q * z * z := by rw [hz.central q hq.mem]
      _ = q * z := by rw [Matrix.mul_assoc, hz.idem]
  have hwe : q * z * e = q * z := by rw [Matrix.mul_assoc, hze]
  have r1 : (q * z).rank ≤ z.rank := Matrix.rank_mul_le_right _ _
  have r2 : Nat.find ex ≤ (q * z).rank := Nat.find_min' ex ⟨q * z, hw, h0, hwe, rfl⟩
  exact proj_eq_of_le_of_rank hw.idem hw.adj hz.adj le (by omega)

end Below

section Strands

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k)

/-- **A passing component of the fine reference below a passing projection** (Lemma 15.16): below a nonzero
projection `h` passing both strand carriers there is a corner `V` of the reference with `V Vᴴ h = V Vᴴ`, `V Vᴴ`
nonzero and passing both carriers, below which every passing projection is `0` or `V Vᴴ`. -/
theorem exists_strandComponent_le {h : Matrix (Fin k) (Fin k) ℂ}
    (hh : PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) h) (hh0 : h ≠ 0) :
    ∃ (r : ℕ) (V : Matrix (Fin k) (Fin r) ℂ) (_ : CornerData R.refAlg V) (_ : V * Vᴴ ∈ R.refAlg),
      V * Vᴴ ≠ 0 ∧ V * Vᴴ * h = V * Vᴴ ∧
      PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (d.strandPassages R) (V * Vᴴ) ∧
      (∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) := by
  obtain ⟨z, hz, hz0, hzh, hmin⟩ := exists_passingComponent_le (fun p => (R.compPass_unitary' _).2) hh hh0
  obtain ⟨r, V, hV, hVz⟩ := exists_cornerData hz.idem hz.adj hz.central
  refine ⟨r, V, hV, hVz ▸ hz.mem, hVz ▸ hz0, hVz ▸ hzh, hVz ▸ hz, fun z' hz' => hVz ▸ hmin z' hz'⟩

end FineCodeData

end Strands

end SymPlGH.Evaluation.Odd.Fine
