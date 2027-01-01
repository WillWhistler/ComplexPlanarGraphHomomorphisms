module

public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
public import SymPlGH.Evaluation.Odd.Structure.OuterProjections
public import SymPlGH.Evaluation.Odd.Structure.GaloisHadamard

/-!
# The point projections at a support pair (Corollary 15.10)

See Corollary 15.10. At the two charts of a support pair
(`DoubleHadamardCharts`), in the S-form coordinates `(λ,r)` of the rows:

* `pointProj_hermitian`, `pointProj_idempotent`, `sum_pointProj`, `trace_pointProj`:
  `z_{I,J} = z^L_I z^R_J` is an orthogonal projection, the `z_{I,J}` resolve the identity, and
  `Tr z_{I,J}` is the number of left fine classes in `I`, the constant `m` of Corollary 15.10
  (`OddSupportPair.classRefinement`), so `z_{I,J}` has rank `m`;
* `fine_commute_rightOuter`, `leftOuter_commute_rightOuter`, `fine_le_leftOuter` (from
  OuterProjections) apply to `X.sForm had` with `X.outer`;
* `trace_fine_fine`: `Tr(P_λ H P_μ H^*) = h_R h_L` (with `U = q^{-1/2} H`,
  `Tr(P_λ Q'_μ) = h_R h_L / q = 1/m`);
* `core_map_pow_isHadamard_of_cyclic` (Corollary 15.10): `H^{∘s}` is Hadamard for every `s`
  prime to the entry period.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {S T : Finset (Fin q)}

namespace DoubleHadamardCharts

variable (X : DoubleHadamardCharts P S T) (had : (core P).IsHadamard)

/-- The S-form of the right chart (Corollary 15.10). -/
abbrev sForm := X.rightForm.sForm had

/-- The left outer class of a left fine class (Corollary 15.10). -/
abbrev outer : S → Fin (Fintype.card (Fin q) / T.card) := X.right.outerOfFine X.left

include X in
theorem live : (Fintype.card S : ℂ) * Fintype.card (Fin (Fintype.card (Fin q) / S.card)) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨X.right.anchor⟩).ne')
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨X.right.referenceClass⟩).ne')

include had in
theorem pointProj_hermitian (I : Fin (Fintype.card (Fin q) / T.card))
    (J : Fin (Fintype.card (Fin q) / S.card)) :
    (SForm.pointProj ((core P).submatrix (MaskedDoubleHadamardForm.rowIndex X.right).symm
      X.right.column.symm) X.outer I J).IsHermitian :=
  (X.sForm had).pointProj_hermitian X.outer I J

include had in
theorem pointProj_idempotent (I : Fin (Fintype.card (Fin q) / T.card))
    (J : Fin (Fintype.card (Fin q) / S.card)) :
    IsIdempotentElem (SForm.pointProj ((core P).submatrix
      (MaskedDoubleHadamardForm.rowIndex X.right).symm X.right.column.symm) X.outer I J) :=
  (X.sForm had).pointProj_idempotent X.outer I J

include had in
/-- **For Corollary 15.10**: the `z_{I,J}` resolve the identity. -/
theorem sum_pointProj :
    ∑ I, ∑ J, SForm.pointProj ((core P).submatrix
      (MaskedDoubleHadamardForm.rowIndex X.right).symm X.right.column.symm) X.outer I J = 1 :=
  (X.sForm had).sum_pointProj X.live rfl X.outer

include had in
/-- **For Corollary 15.10**: `Tr z_{I,J} = m`, the number of left fine classes in `I`. -/
theorem trace_pointProj (I : Fin (Fintype.card (Fin q) / T.card))
    (J : Fin (Fintype.card (Fin q) / S.card)) :
    trace (SForm.pointProj ((core P).submatrix
      (MaskedDoubleHadamardForm.rowIndex X.right).symm X.right.column.symm) X.outer I J) =
      (Fintype.card {l : S // X.outer l = I} : ℂ) :=
  (X.sForm had).trace_pointProj X.live
    (fun l r J => Unitary.mul_star_self_of_mem (X.rightForm.sForm_K_unit had l r J)) X.outer I J

include had in
/-- **For Corollary 15.10**: `Tr(P_λ H P_μ H^*) = h_R h_L` for a left fine class `λ` (S-form) and a right
fine class `μ` (T-form). -/
theorem trace_fine_fine (l : S) (μ : T) :
    trace (diagonal (fun a => if a ∈ Finset.univ.filter (fun a => (X.right.row a).2 = l) then (1 : ℂ) else 0) *
      core P * diagonal (fun j => if j ∈ Finset.univ.filter (fun j => (X.left.row j).2 = μ) then (1 : ℂ) else 0) *
      (core P)ᴴ) =
      ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) *
        Fintype.card (Fin (Fintype.card (Fin q) / T.card))) := by
  have flat (x y : Fin q) : core P x y * conj (core P x y) = 1 :=
    Unitary.mul_star_self_of_mem (had.apply_mem x y)
  rw [trace_flat (core P) flat]
  have rows : (Finset.univ.filter (fun a => (X.right.row a).2 = l)).card =
      Fintype.card (Fin (Fintype.card (Fin q) / S.card)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun a => (X.right.row a.val).1
        invFun := fun r => ⟨X.right.row.symm (r,l),by simp⟩
        left_inv := fun a => Subtype.ext (X.right.row.injective (by
          rw [Equiv.apply_symm_apply]; exact Prod.ext rfl a.property.symm))
        right_inv := fun r => by simp }
  have cols : (Finset.univ.filter (fun j => (X.left.row j).2 = μ)).card =
      Fintype.card (Fin (Fintype.card (Fin q) / T.card)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun a => (X.left.row a.val).1
        invFun := fun r => ⟨X.left.row.symm (r,μ),by simp⟩
        left_inv := fun a => Subtype.ext (X.left.row.injective (by
          rw [Equiv.apply_symm_apply]; exact Prod.ext rfl a.property.symm))
        right_inv := fun r => by simp }
  rw [rows,cols]

end DoubleHadamardCharts

variable {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **For Corollary 15.10**: at a cyclic datum, `H^{∘s}` is a complex Hadamard matrix for
every `s` prime to the entry period, so `U_s = q^{-1/2} H^{∘s}` is unitary. -/
theorem core_map_pow_isHadamard_of_cyclic (C : FramedCyclicPresentation D period)
    (positive : 0 < q) (s : ℕ) (coprime : s.Coprime period) :
    ((core D.presentation).map (· ^ s)).IsHadamard :=
  isHadamard_map_pow_coprime (C.local_isHadamard positive) period C.entryPositive
    (fun i j => by
      rw [← map_pow,C.entryPeriodic,map_one]) s coprime

end SymPlGH.Evaluation.Odd
