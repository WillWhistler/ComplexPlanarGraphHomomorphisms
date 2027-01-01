module

public import SymPlGH.Problem.Native.NativeFilledReaderAssignedRows
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# The filled completion and the original inverse own passage
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ} (F : D.FilledReaderCurrent pass ψ)

local notation "W" => F.placed.representative
local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "Id" => (1 : Matrix I I ℂ)
local notation "scale" => (Real.sqrt (Fintype.card I : ℝ) : ℂ)

/-- The inverse chart contains the adjoints of the actual
occupied columns, in the original atom order. -/
def completionInverseChart : Matrix (I × I) Atom ℂ :=
  ((C.carriedAtomProbeChart W D.root).map (starRingEnd ℂ)).submatrix Prod.swap id

/-- Its physical passage uses the original ordered row and
column lifts, with the same common normalization. -/
def completionOwnPassage : Matrix (Atom × I) (I × Atom) ℂ :=
  checkerboardCurrentOppositePassage scale F.completionInverseChart

omit [Nonempty I] in
/-- Expand each filled slice in the original bank atom order. -/
theorem reader_inCommonAtoms (u : X) : filledReaderKraus pass ψ u =
    ∑ g : Atom, F.completionTable u g • (W * A g) := by
  calc
    _ = ∑ h, F.coefficient h u • (W * F.individual.codeAtom h) := F.reader u
    _ = ∑ h, ∑ g : Atom, if F.commonOwner g = h then F.coefficient h u • (W * A g) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [F.individualAtom h,Matrix.mul_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hit : F.commonOwner g = h
      · rw [ite_eq_left hit,ite_eq_left hit]
      · rw [ite_eq_right hit,ite_eq_right hit,Matrix.mul_zero,smul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_eq_single (F.commonOwner g)]
      · rw [ite_eq_left rfl]
        rfl
      · intro h _ off
        exact ite_eq_right (Ne.symm off)
      · simp

private theorem ownPassage_factor : (star scale * scale) *
    ((C.codeAtomLength D.root)⁻¹ * (C.codeAtomLength D.root)⁻¹) = (D.size : ℂ) := by
  have scaleSq : star scale * scale = (Fintype.card I : ℂ) := by
    rw [show star scale = scale from Complex.conj_ofReal _,← Complex.ofReal_mul,Real.mul_self_sqrt]
    · exact Complex.ofReal_natCast _
    · exact Nat.cast_nonneg _
  have lengthSq : C.codeAtomLength D.root * C.codeAtomLength D.root = (C.split.size D.root : ℂ) := by
    unfold NativeUniformCodeModel.codeAtomLength
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt,Complex.ofReal_natCast]
    exact Nat.cast_nonneg _
  have diag (i : I) : A D.root i i = (D.size : ℂ)⁻¹ := by
    rw [D.average,matrixClassAverage_map_entry D.classes D.sizes,ite_eq_left (D.classes.refl i)]
  have sizeRead : (C.split.size D.root : ℂ) = (Fintype.card I : ℂ) * (D.size : ℂ)⁻¹ := by
    calc
      _ = (A D.root).trace := by rw [C.split.codeAtom_trace,C.oneMultiplicity,mul_one]
      _ = _ := by simp only [Matrix.trace,Matrix.diag,diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have live : (D.size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.sizeLive.ne'
  have colours : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [scaleSq,← mul_inv_rev,lengthSq,sizeRead]
  field_simp [live,colours]

/-- The inverse's own passage uses the very same physical
matrix coefficient as the old filled block. -/
theorem completionOwnPassage_entry (y x : I) (g h : Atom) :
    passageBlock F.completionOwnPassage y x g h =
      (D.size : ℂ) * ((W * A g) y x * star ((W * A h) y x)) := by
  change passageBlock (checkerboardCurrentOppositePassage scale F.completionInverseChart) y x g h = _
  rw [checkerboardCurrentOppositePassage_block]
  have entry (a : Atom) : F.completionInverseChart (x,y) a =
    (C.codeAtomLength D.root)⁻¹ * star ((W * A a) y x) := by
    change star (C.carriedAtomProbeChart W D.root (y,x) a) = _
    rw [C.carriedAtomProbeChart_entry,star_mul,star_inv₀,
      show star (C.codeAtomLength D.root) = C.codeAtomLength D.root from Complex.conj_ofReal _,mul_comm]
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,star_star,entry]
  have realLength : star (C.codeAtomLength D.root) = C.codeAtomLength D.root := Complex.conj_ofReal _
  rw [star_mul,star_inv₀,realLength,star_star,← ownPassage_factor (D := D)]
  ring

variable [DecidableEq X]

/-- The whole assigned-shore square of the filled completion,
on the inverse chart of its original occupied current. -/
theorem completionOwnPassage_natural (blocks : CheckerboardBlockProjections pass)
    (fine : NativeSplitCodeClasses F.individual (F.commonOwner D.root)) :
    pass * (Id ⊗ₖ F.completionTable) = (F.completionTable ⊗ₖ Id) * F.completionOwnPassage := by
  rw [matrixCarrierNaturality_iff_block]
  intro y x
  ext u g
  have a := congrFun (F.assigned_rows blocks fine y x g) u
  change (passageBlock pass y x * F.completionTable) u g =
    ((D.size : ℂ) * star ((W * A g) y x)) * filledReaderKraus pass ψ u y x at a
  rw [a,F.reader_inCommonAtoms u,Matrix.mul_apply (M := F.completionTable)]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,F.completionOwnPassage_entry,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

end SymPlGH.TwoSorted.NativeBankShoreData.FilledReaderCurrent
