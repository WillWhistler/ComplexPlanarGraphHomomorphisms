module

public import SymPlGH.Evaluation.Odd.Fine.SHostLaws
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The matrix laws of the fine self-passage R_L (Section 15)

See Section 15.

A probe exchange of the library (`NativeProbeExchange`) carries its COPY laws as `MatrixPassNatural` for the
exchange and for the reversed exchange `secondProbeExchange`, and its unit laws as `ProbeExchangeUnits`.
These are the r-fields of `SHostMatrixLaws`:

* `throughCopy_of_second`: the COPY law of the reversed exchange is the product square of the exchange
  through its second strand;
* `copyAdjKronOne_mul_apply`, `mul_oneKronCopyAdj_apply`: the COPY maps on coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

section Exchange

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Entry formula for multiplying by the adjoint coordinate copy tensored with the identity. -/
theorem copyAdjKronOne_mul_apply (M : Matrix ((Q × Q) × P) V ℂ) (q : Q) (p : P) (v : V) :
    (((coordinateCopy (C := Q))ᴴ ⊗ₖ (1 : Matrix P P ℂ)) * M) (q, p) v = M ((q, q), p) v := by
  rw [kronOneMul_apply, Finset.sum_eq_single (q, q)]
  · simp [coordinateCopy]
  · intro b _ hb; simp [coordinateCopy, hb]
  · simp

/-- Entry formula for multiplying on the right by the identity tensored with the adjoint coordinate
    copy. -/
theorem mul_oneKronCopyAdj_apply (A : Matrix V (P × Q) ℂ) (v : V) (p : P)
    (a b : Q) : (A * ((1 : Matrix P P ℂ) ⊗ₖ (coordinateCopy (C := Q))ᴴ)) v (p, (a, b)) =
      if a = b then A v (p, a) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · by_cases e : a = b
    · subst e
      rw [Finset.sum_eq_single a]
      · simp [kroneckerMap_apply, coordinateCopy]
      · intro c _ hc; simp [kroneckerMap_apply, coordinateCopy, Ne.symm hc]
      · simp
    · simp only [e, ite_false]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [kroneckerMap_apply, conjTranspose_apply, coordinateCopy, one_apply_eq, one_mul]
      split_ifs with h
      · exact absurd ((Prod.mk.injEq _ _ _ _).mp h |>.1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply, hc]
  · simp

/-- **The product square through the second strand from the COPY law of the reversed exchange**:
the blocks of `secondProbeExchange C` multiply as the COPY of `Q`. -/
theorem throughCopy_of_second (C : Matrix (Q × P) (P × Q) ℂ)
    (h : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := Q))ᴴ) :
    C * ((1 : Matrix P P ℂ) ⊗ₖ (coordinateCopy (C := Q))ᴴ) =
      ((coordinateCopy (C := Q))ᴴ ⊗ₖ (1 : Matrix P P ℂ)) * successiveCarrierPassage C C := by
  have hb := (matrixPassNatural_copyProduct_iff _).mp h
  ext ⟨q, p⟩ ⟨p', ⟨q₁, q₂⟩⟩
  have e := congrFun (congrFun (hb q q₂ q₁) p) p'
  simp only [Matrix.mul_apply, passageBlock, secondProbeExchange, submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk] at e
  rw [mul_oneKronCopyAdj_apply, copyAdjKronOne_mul_apply]
  change _ = passageBlock (successiveCarrierPassage C C) p p' (q, q) (q₁, q₂)
  rw [passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, kroneckerMap_apply, passageBlock]
  rw [Finset.sum_congr rfl fun h _ => mul_comm _ _, e]
  by_cases hq : q₁ = q₂
  · subst hq; simp [passageBlock]
  · simp [hq, Ne.symm hq]

/-- **The unit flip of the passing strand from the unit law of a probe exchange.** -/
theorem unitForm_of_units (C : Matrix (Q × P) (P × Q) ℂ) (u : ProbeExchangeUnits C) :
    C * ((onesCol P ⊗ₖ (1 : Matrix Q Q ℂ)) * (Carrier.leftUnitorMat Q)ᴴ) =
      ((1 : Matrix Q Q ℂ) ⊗ₖ onesCol P) * (Carrier.rightUnitorMat Q)ᴴ := by
  apply unitForm_of_passNatural
  rw [matrixPassNatural_unitPoint_iff]
  intro a
  ext y z
  have h := u.first y a z
  simp only [onesCol, of_apply, one_smul, Matrix.sum_apply, passageBlock, Matrix.one_apply]
  rw [h]

/-- **The unit square of the second strand from the unit law of a probe exchange.** -/
theorem throughUnitForm_of_units (C : Matrix (Q × P) (P × Q) ℂ) (u : ProbeExchangeUnits C) :
    C * (((1 : Matrix P P ℂ) ⊗ₖ onesCol Q) * (Carrier.rightUnitorMat P)ᴴ) =
      (onesCol Q ⊗ₖ (1 : Matrix P P ℂ)) * (Carrier.leftUnitorMat P)ᴴ := by
  ext ⟨q, p⟩ p'
  have h := u.second q p p'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Carrier.rightUnitorMat, Carrier.leftUnitorMat, of_apply, onesCol, Matrix.one_apply]
  rw [Finset.sum_eq_single p']
  · simpa using h
  · intro b _ hb; simp [hb]
  · simp

end Exchange

section Laws

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The matrix laws of the S-host** (Section 15) from the laws of a probe exchange `r` of `D_L` with
itself (the fields of `NativeProbeExchange`: unitary, COPY on both strands, both units), the four-cycle
`S = conj(T)` and `T^*`, given the braid. -/
theorem shostMatrixLaws_of (r : Matrix (S × S) (S × S) ℂ) (iso : rᴴ * r = 1) (coiso : r * rᴴ = 1)
    (copyLeft : MatrixPassNatural (successiveCablePassage r r) r (coordinateCopy (C := S))ᴴ)
    (copyRight : MatrixPassNatural (successiveCablePassage (secondProbeExchange r)
      (secondProbeExchange r)) (secondProbeExchange r) (coordinateCopy (C := S))ᴴ)
    (units : ProbeExchangeUnits r)
    (braid : ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS C F hadamard) * (Carrier.assocMat S S I)ᴴ *
        (r ⊗ₖ (1 : Matrix I I ℂ)) * Carrier.assocMat S S I *
        ((1 : Matrix S S ℂ) ⊗ₖ (transitS C F hadamard)ᴴ) =
      (Carrier.assocMat S I S)ᴴ * ((transitS C F hadamard)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat I S S * ((1 : Matrix I I ℂ) ⊗ₖ r) * (Carrier.assocMat I S S)ᴴ *
        (fourCycleS C F hadamard ⊗ₖ (1 : Matrix S S ℂ)) * Carrier.assocMat S I S) :
    SHostMatrixLaws (coordinateCopy (C := S))ᴴ (coordinateCopy (C := I))ᴴ (onesCol S) (onesCol I) r
      (fourCycleS C F hadamard) (transitS C F hadamard)ᴴ where
  r_iso := iso
  r_coiso := coiso
  s_iso := fourCycleS_isometry C F hadamard
  s_coiso := fourCycleS_coisometry C F hadamard
  r_mul := mulForm_of_passNatural copyLeft
  r_through := throughForm_of (throughCopy_of_second r copyRight)
  s_mul := fourCycleS_mul C F hadamard
  s_through := fourCycleS_through C F hadamard
  r_unit := unitForm_of_units r units
  r_unitThrough := throughUnitForm_of_units r units
  s_unit := fourCycleS_unit C F hadamard
  s_unitThrough := fourCycleS_unitThrough C F hadamard
  braid := braid

end Laws

end SymPlGH.Evaluation.Odd.Fine
