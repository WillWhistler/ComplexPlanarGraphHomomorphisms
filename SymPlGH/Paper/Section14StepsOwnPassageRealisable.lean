module

public import SymPlGH.Paper.Section14StepsTransportRealisable
public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Paper.Section14StepsOwnColour

/-!
# The passage of the own colour through a displacement wire is realisable (Section 14.6, Lemma 14.17 (e))

On the matrices `V ⊗ V^∨` of the colour wire of a side, the maps `F_l(e_x ⊗ X) = δ_x X` and
`F_r^*(Y) = ∑_z Y δ_z ⊗ e_z` are the adjoint of the copying tensor on the row leg and the copying tensor on the
column leg; both are realisable, and so is their composite `ownMat` (`ownMat_bank`). Compressed to a displacement
wire `𝕄` with a realisable projection, `n` times this composite is the passage `P_{zx}[𝕄]` of the own colour
(`ownPass_eq_compressed`), which is therefore realisable (`passM_realisable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOwnPassage

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame
open scoped Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The own colour on all matrices**: `e_x ⊗ e_a ⊗ e_b ↦ [x = a] e_a ⊗ e_b ⊗ e_b`, the map `F_r^* F_l`. -/
def ownMat (ι : Type) [DecidableEq ι] : Matrix ((ι × ι) × ι) (ι × (ι × ι)) ℂ :=
  Matrix.of fun p q => if q.1 = q.2.1 ∧ p.1.1 = q.2.1 ∧ p.1.2 = q.2.2 ∧ p.2 = q.2.2 then 1 else 0

variable {D}

/-- **The composite `F_r^* F_l` is realisable** on the matrices of the colour wire of a side. -/
theorem ownMat_bank {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    Realisable ((controlWire D c).prodWire (controlWire D c).matrices)
      ((controlWire D c).matrices.prodWire (controlWire D c)) (ownMat (Fin q)) := by
  set V := controlWire D c
  have s0 := controlWire_copyAdj D c
  have du : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ D.neutralCodeMapBank V.dualWord V.dualWord V.dualChart V.dualChart :=
    V.dual.unit
  have s1 := D.neutralCodeMapBank_parallel s0 du
  have s1' := D.neutralCodeMapBank_assocInputRight s1
  have s2 : coordinateCopy (C := Fin q) ∈ D.neutralCodeMapBank V.dualWord (Fin.append V.dualWord V.word)
      V.dualChart (orderedProductChart V.dualChart V.chart) := by
    rw [controlWire_dualWord D c, controlWire_dualChart D c]; exact controlWire_copy D c
  have s3 := D.neutralCodeMapBank_parallel V.unit s2
  have s4 := bank_assocOutputLeft s3
  have s5 := D.neutralCodeMapBank_series (by convert matricesChart_iso V <;> rfl) s1' s4
  have e : ((((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ coordinateCopy (C := Fin q)).submatrix
      (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)) id) *
      (((coordinateCopy (C := Fin q))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)).submatrix id
        (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm)) = ownMat (Fin q) := by
    ext ⟨⟨a, b⟩, z⟩ ⟨x, ⟨a', b'⟩⟩
    simp only [ownMat, Matrix.of_apply, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, conjTranspose_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, coordinateCopy,
      Prod.mk.injEq]
    by_cases h1 : x = a' <;> by_cases h2 : a = a' <;> by_cases h3 : b = b' <;> by_cases h4 : z = b' <;>
      simp_all [eq_comm, ite_and]
  rw [e] at s5
  exact s5

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

/-- **The passage of the own colour is the compressed composite**:
`P[𝕄] = n (B^* ⊗ 1) F_r^* F_l (1 ⊗ B)` for the isometry `B` of `𝕄` into the matrices. -/
theorem ownPass_eq_compressed (M : DisplacementWire A) :
    StepsFromRight.passM M = (Fintype.card (Fin q) : ℂ) •
      (((dispBasis M)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * ownMat (Fin q) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ dispBasis M)) := by
  ext ⟨g, z⟩ ⟨x, g'⟩
  simp only [StepsFromRight.passM, StepsDisplacement.pass, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, conjTranspose_apply, dispBasis, ownMat,
    Prod.mk.injEq]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp [Finset.sum_ite_eq, Complex.star_def]
  ring

/-- **The passage of the own colour through a displacement wire is realisable** (Lemma 14.17 (e)), for a
displacement wire with a realisable projection. -/
theorem passM_realisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)] (M : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj M)) :
    RealisablePassage (controlWire D c) (dispFrame (controlWire D c) M proj) (StepsFromRight.passM M) := by
  set V := controlWire D c
  have a1 := D.neutralCodeMapBank_parallel V.unit (StepsBaseVectorMap.dispBasis_bank V M proj)
  have a2 := ownMat_bank c
  have a3 := D.neutralCodeMapBank_parallel (StepsTransport.dispBasis_adj_bank V M proj) V.unit
  have t1 := D.neutralCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ V.iso (matricesChart_iso V)]; ext i j; by_cases h : i = j <;>
      simp [Matrix.one_apply, h]) a1 a2
  have t2 := D.neutralCodeMapBank_series
    (by rw [(V.matrices.prodWire V).iso]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) t1 a3
  have t3 := D.neutralCodeMapBank_smul t2 (Fintype.card (Fin q) : ℂ)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  unfold RealisablePassage
  rw [ownPass_eq_compressed, Matrix.mul_assoc]
  exact t3

end SymPlGH.Paper.StepsOwnPassage
