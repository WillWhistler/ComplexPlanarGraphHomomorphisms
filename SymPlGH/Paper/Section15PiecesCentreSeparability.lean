module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreCentre
public import SymPlGH.Paper.Section15ZeroAlgCentreColumn
public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15LoopsEndCutForm

/-!
# The separability diagram of the grade-zero algebra is the projection onto its centre (Lemma 15.63)

For a product `m`, a passage `c` of an object through itself and a vector `𝔴` of its tensor square, the
separability diagram is `x ↦ m (𝔴₁ ⊗ m c (𝔴₂ ⊗ x))`: the two legs of `𝔴` are multiplied to `x` from the two sides,
the second after it has been carried past `x`. As a matrix it is `m (1 ⊗ m c) α (𝔴 ⊗ 1) λ⁻¹` (`sepDiagramMat`), the
matrix of `sepMorW` (`sepDiagramMat_eq_mat`); by associativity it is `m (m ⊗ 1)(1 ⊗ c)(𝔴 ⊗ 1)`
(`sepDiagramPrinted_eq`).

On the grade-zero algebra `𝔄` with the normalised product `m_𝔄 = s^{1/2} ι^* m (ι ⊗ ι)` and unit
`u_𝔄 = s^{-1/2} ι^* 𝟙` (a special dagger Frobenius algebra, `m_𝔄 m_𝔄^* = 1`) and its passage
`c_𝔄 = (ι^* ⊗ ι^*) c (ι ⊗ ι)` through itself, the separability diagram `zeroAlgSepD₀` with the cup `m_𝔄^* u_𝔄` is the
centre projection `Z_𝔄 = ι^* Z ι` read on `𝔄` (`zeroAlgSepD₀_eq_centreProj`): the factor `κ` is `1` in this
normalisation. With the product `m₀ = ι^* m (ι ⊗ ι)` and the unit `u₀ = ι^* 𝟙` of Step 1, for which
`m₀ m₀^* = 1/|Γ|`, the factor is the printed one: `Z_𝔄 = |Γ| m₀ (m₀ ⊗ 1)(1 ⊗ c_𝔄)(𝔴 ⊗ 1)`, `𝔴 = m₀^* u₀`,
`|Γ| = s_R s_L` (`zeroAlgCentreProj_eq_printed`).

The proof reads the diagram through the inclusion `ι` of `𝔄` in the doubled wire `𝖢` (`sepDiagramMat_compress`): the
part of grade zero is closed under the product and kept by the passage, and the cup lies in `𝔅 ⊗ 𝔅`; so the diagram on
`𝔄` is `ι^*` of the diagram on `𝖢` with the cup `(Q ⊗ Q) m^* 𝟙`, which is `|Γ|⁻¹ Λ` (Step 4, `loopProj_printed`); and
`ι^* Λ ι = ι^* Q Λ ι = Z_𝔄`.

The passage of `𝔄` through itself carries its unit across, `c_𝔄 (x ⊗ u_𝔄) = u_𝔄 ⊗ x` (`zeroAlgSelf_rightUnit`), and
the diagram is the map `m (1 ⊗ m c)(m^* ⊗ 1)` after the unit is placed on the left (`sepDiagramMat_eq_sepCore`).

Paper: Lemma 15.63 (Step 3, *The centre*: `Z = |Γ| m (m ⊗ 1)(1 ⊗ c_𝔄)(𝔴 ⊗ 1)`, read in coordinates as the projection
onto the span of the units of the summands); Lemma 15.62 (Step 4, the projection of the loops `Λ = |Γ| m B`);
Lemma 15.67 (the normalised product and unit of `𝔄`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The separability diagram as a matrix -/

section Generic

variable {H : Type} [Fintype H] [DecidableEq H]

/-- **The separability diagram as a matrix**: `x ↦ m (𝔴₁ ⊗ m c (𝔴₂ ⊗ x))`, that is `m (1 ⊗ m c) α (𝔴 ⊗ 1) λ⁻¹`. -/
def sepDiagramMat (m : Matrix H (H × H) ℂ) (c : Matrix (H × H) (H × H) ℂ) (w : Matrix (H × H) Unit ℂ) :
    Matrix H H ℂ :=
  m * ((1 : Matrix H H ℂ) ⊗ₖ (m * c)) * Coord.permMatrix (Equiv.prodAssoc H H H) * (w ⊗ₖ (1 : Matrix H H ℂ)) *
    Coord.permMatrix (Equiv.punitProd H).symm

/-- **The matrix of `sepMorW` is the separability diagram** with the cup `m^* u`. -/
theorem sepDiagramMat_eq_mat (m : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) (c : Matrix (H × H) (H × H) ℂ) :
    Coord.mat (sepMorW Coord.dagger (X := (⟨H⟩ : Coord)) (Coord.ofMat (X := (⟨H⟩ : Coord) ⊗ (⟨H⟩ : Coord)) m)
      (Coord.ofMat (X := 𝟙_ Coord) (Y := (⟨H⟩ : Coord)) u)
      (Coord.ofMat (X := (⟨H⟩ : Coord) ⊗ (⟨H⟩ : Coord)) (Y := (⟨H⟩ : Coord) ⊗ (⟨H⟩ : Coord)) c)) =
      sepDiagramMat m c (mᴴ * u) :=
  rfl

/-- **The separability diagram as printed**: `m (m ⊗ 1)(1 ⊗ c)(𝔴 ⊗ 1)`, with the reassociations made explicit. -/
def sepDiagramPrinted (m : Matrix H (H × H) ℂ) (c : Matrix (H × H) (H × H) ℂ) (w : Matrix (H × H) Unit ℂ) :
    Matrix H H ℂ :=
  m * multiplyFirstPair m * ((1 : Matrix H H ℂ) ⊗ₖ c) * Coord.permMatrix (Equiv.prodAssoc H H H) *
    (w ⊗ₖ (1 : Matrix H H ℂ)) * Coord.permMatrix (Equiv.punitProd H).symm

/-- **For an associative product the two forms of the diagram agree.** -/
theorem sepDiagramPrinted_eq {m : Matrix H (H × H) ℂ} (c : Matrix (H × H) (H × H) ℂ) (w : Matrix (H × H) Unit ℂ)
    (hm : m * multiplyFirstPair m = m * ((1 : Matrix H H ℂ) ⊗ₖ m)) :
    sepDiagramPrinted m c w = sepDiagramMat m c w := by
  unfold sepDiagramPrinted sepDiagramMat
  rw [hm, Matrix.mul_assoc m ((1 : Matrix H H ℂ) ⊗ₖ m), ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The entries of the separability diagram. -/
theorem sepDiagramMat_apply (m : Matrix H (H × H) ℂ) (c : Matrix (H × H) (H × H) ℂ) (w : Matrix (H × H) Unit ℂ)
    (z x : H) :
    sepDiagramMat m c w z x = loopSum m (m * c) w z x :=
  loopShape_eq_loopSum m (m * c) w z x

/-- The separability diagram is quadratic in the product. -/
theorem sepDiagramMat_smul_mul (m : Matrix H (H × H) ℂ) (c : Matrix (H × H) (H × H) ℂ) (w : Matrix (H × H) Unit ℂ)
    (a : ℂ) : sepDiagramMat (a • m) c w = (a * a) • sepDiagramMat m c w := by
  simp only [sepDiagramMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.kronecker_smul, smul_smul]

/-- The map `m (1 ⊗ N)(m^* ⊗ 1)` of the separability diagram before the unit is placed: from `H ⊗ H` to `H`. -/
def sepCore (m : Matrix H (H × H) ℂ) (N : Matrix H (H × H) ℂ) : Matrix H (H × H) ℂ :=
  m * ((1 : Matrix H H ℂ) ⊗ₖ N) * (mᴴ ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc H H H).symm id

private theorem sepCup_tail (m : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) :
    Coord.permMatrix (Equiv.prodAssoc H H H) * ((mᴴ * u) ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.punitProd H).symm =
      (mᴴ ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc H H H).symm id * insertLeftUnit u := by
  rw [Coord.mul_permMatrix, Coord.permMatrix_mul]
  ext ⟨a, b, e⟩ x
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, id_eq, Fintype.sum_prod_type, Fintype.sum_unique, Equiv.prodAssoc_symm_apply,
    Equiv.punitProd_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  split_ifs <;> simp

/-- **The separability diagram with the cup `m^* u` is `m (1 ⊗ m c)(m^* ⊗ 1)` after the unit is placed on the
left.** -/
theorem sepDiagramMat_eq_sepCore (m : Matrix H (H × H) ℂ) (c : Matrix (H × H) (H × H) ℂ) (u : Matrix H Unit ℂ) :
    sepDiagramMat m c (mᴴ * u) = sepCore m (m * c) * insertLeftUnit u := by
  have e1 : sepDiagramMat m c (mᴴ * u) = m * ((1 : Matrix H H ℂ) ⊗ₖ (m * c)) *
      (Coord.permMatrix (Equiv.prodAssoc H H H) * ((mᴴ * u) ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.punitProd H).symm) := by
    simp only [sepDiagramMat, Matrix.mul_assoc]
  have e2 : sepCore m (m * c) * insertLeftUnit u = m * ((1 : Matrix H H ℂ) ⊗ₖ (m * c)) *
      ((mᴴ ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc H H H).symm id * insertLeftUnit u) := by
    simp only [sepCore, Matrix.mul_assoc]
  rw [e1, e2, sepCup_tail]

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Maps of the two factors carry a unit placed on the left. -/
theorem kron_insertLeftUnit (B B' : Matrix H C ℂ) (η : Matrix C Unit ℂ) :
    (B ⊗ₖ B') * insertLeftUnit η = insertLeftUnit (B * η) * B' := by
  ext ⟨a, b⟩ x
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, id_eq, Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Maps of the two factors carry a unit placed on the right. -/
theorem kron_insertRightUnit (A A' : Matrix H C ℂ) (η : Matrix C Unit ℂ) :
    (A ⊗ₖ A') * insertRightUnit η = insertRightUnit (A' * η) * A := by
  ext ⟨a, b⟩ x
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, id_eq, Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun y _ => by ring


private theorem kron3_permAssoc (A : Matrix C H ℂ) :
    (A ⊗ₖ (A ⊗ₖ A)) * Coord.permMatrix (Equiv.prodAssoc H H H) =
      Coord.permMatrix (Equiv.prodAssoc C C C) * ((A ⊗ₖ A) ⊗ₖ A) := by
  rw [Coord.mul_permMatrix, Coord.permMatrix_mul]
  ext ⟨a, b, e⟩ ⟨⟨x, y⟩, z⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply]
  ring

private theorem cup_kron_permUnit (w : Matrix (C × C) Unit ℂ) (A : Matrix C H ℂ) :
    (w ⊗ₖ A) * Coord.permMatrix (Equiv.punitProd H).symm =
      (w ⊗ₖ (1 : Matrix C C ℂ)) * Coord.permMatrix (Equiv.punitProd C).symm * A := by
  rw [Coord.mul_permMatrix, Coord.mul_permMatrix]
  ext ⟨⟨a, b⟩, e⟩ x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id,
    Equiv.punitProd_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The separability diagram read through an isometry onto a range that the maps keep**: for `ι^* ι = 1` and
`P = ι ι^*`, if the product keeps the range (`P m (P ⊗ P) = m (P ⊗ P)`), the passage commutes with `P ⊗ P` and the
cup lies in the range of `P ⊗ P`, then the diagram of the compressed maps is the compression of the diagram. -/
theorem sepDiagramMat_compress (ι : Matrix C H ℂ) (hι : ιᴴ * ι = 1) (m : Matrix C (C × C) ℂ)
    (c : Matrix (C × C) (C × C) ℂ) (w : Matrix (C × C) Unit ℂ)
    (hm : ι * ιᴴ * m * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) = m * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)))
    (hc : c * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) = ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) * c)
    (hw : ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) * w = w) :
    sepDiagramMat (ιᴴ * m * (ι ⊗ₖ ι)) ((ιᴴ ⊗ₖ ιᴴ) * c * (ι ⊗ₖ ι)) ((ιᴴ ⊗ₖ ιᴴ) * w) =
      ιᴴ * sepDiagramMat m c w * ι := by
  set P := ι * ιᴴ with hP
  have hk : (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) = P ⊗ₖ P := by rw [← Matrix.mul_kronecker_mul]
  have hPι : P * ι = ι := by rw [hP, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hkι : (P ⊗ₖ P) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by rw [← Matrix.mul_kronecker_mul, hPι]
  have hN : ιᴴ * m * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * c * (ι ⊗ₖ ι)) = ιᴴ * (m * c) * (ι ⊗ₖ ι) := by
    calc ιᴴ * m * (ι ⊗ₖ ι) * ((ιᴴ ⊗ₖ ιᴴ) * c * (ι ⊗ₖ ι))
        = ιᴴ * m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ)) * c * (ι ⊗ₖ ι) := by simp only [Matrix.mul_assoc]
      _ = ιᴴ * m * (c * (P ⊗ₖ P) * (ι ⊗ₖ ι)) := by rw [hk, hc]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (m * c) * (ι ⊗ₖ ι) := by rw [Matrix.mul_assoc c, hkι]; simp only [Matrix.mul_assoc]
  have hcι : c * (ι ⊗ₖ ι) = (P ⊗ₖ P) * (c * (ι ⊗ₖ ι)) := by
    calc c * (ι ⊗ₖ ι) = c * ((P ⊗ₖ P) * (ι ⊗ₖ ι)) := by rw [hkι]
      _ = (P ⊗ₖ P) * (c * (ι ⊗ₖ ι)) := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hPN : P * (m * c * (ι ⊗ₖ ι)) = m * c * (ι ⊗ₖ ι) := by
    calc P * (m * c * (ι ⊗ₖ ι)) = P * m * (c * (ι ⊗ₖ ι)) := by simp only [Matrix.mul_assoc]
      _ = P * m * (P ⊗ₖ P) * (c * (ι ⊗ₖ ι)) := by
          conv_lhs => rw [hcι]
          simp only [Matrix.mul_assoc]
      _ = m * ((P ⊗ₖ P) * (c * (ι ⊗ₖ ι))) := by rw [hm, Matrix.mul_assoc]
      _ = m * c * (ι ⊗ₖ ι) := by rw [← hcι, Matrix.mul_assoc]
  have h1 : (ι ⊗ₖ ι) * ((1 : Matrix H H ℂ) ⊗ₖ (ιᴴ * (m * c) * (ι ⊗ₖ ι))) =
      ((1 : Matrix C C ℂ) ⊗ₖ (m * c)) * (ι ⊗ₖ (ι ⊗ₖ ι)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← hP, Matrix.mul_assoc P, hPN]
  have h2 : ((ι ⊗ₖ ι) ⊗ₖ ι) * (((ιᴴ ⊗ₖ ιᴴ) * w) ⊗ₖ (1 : Matrix H H ℂ)) = w ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hk, hw]
  unfold sepDiagramMat
  rw [hN]
  calc ιᴴ * m * (ι ⊗ₖ ι) * ((1 : Matrix H H ℂ) ⊗ₖ (ιᴴ * (m * c) * (ι ⊗ₖ ι))) *
        Coord.permMatrix (Equiv.prodAssoc H H H) * (((ιᴴ ⊗ₖ ιᴴ) * w) ⊗ₖ (1 : Matrix H H ℂ)) *
        Coord.permMatrix (Equiv.punitProd H).symm
      = ιᴴ * m * ((1 : Matrix C C ℂ) ⊗ₖ (m * c)) * ((ι ⊗ₖ (ι ⊗ₖ ι)) * Coord.permMatrix (Equiv.prodAssoc H H H)) *
          (((ιᴴ ⊗ₖ ιᴴ) * w) ⊗ₖ (1 : Matrix H H ℂ)) * Coord.permMatrix (Equiv.punitProd H).symm := by
        rw [Matrix.mul_assoc (ιᴴ * m), h1]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * ((1 : Matrix C C ℂ) ⊗ₖ (m * c)) * Coord.permMatrix (Equiv.prodAssoc C C C) *
          ((w ⊗ₖ ι) * Coord.permMatrix (Equiv.punitProd H).symm) := by
        rw [kron3_permAssoc, ← h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [cup_kron_permUnit]; simp only [Matrix.mul_assoc]

end Generic

/-! ### The separability diagram of the doubled wire -/

section Doubled

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The cup `(Q ⊗ Q) m^* 𝟙` of the grade-zero algebra in the doubled wire, as a column. -/
abbrev sepCupCol : Matrix (stringWire d (loopWord true) × stringWire d (loopWord true)) Unit ℂ :=
  (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) * (loopMul d true)ᴴ * loopOnes d true

/-- **The separability diagram of the doubled wire with the cup of the grade-zero algebra is `|Γ|⁻¹ Λ`**:
`m (1 ⊗ m c)(𝔴 ⊗ 1) = m B` (Step 4). -/
theorem sepDiagramMat_loop :
    sepDiagramMat (loopMul d true) (loopCross d true) (sepCupCol d) = loopMul d true * loopRight d true := by
  ext z x
  rw [sepDiagramMat_apply, loopMul_loopRight_apply]
  have e : (Matrix.of fun k (_ : Unit) => loopCup d true k) = sepCupCol d := by
    ext k u
    rw [Matrix.of_apply, loopCup_eq]
  rw [e]
  rfl

/-- The part of grade zero of the doubled wire is closed under the product: `Q m (Q ⊗ Q) = m (Q ⊗ Q)`. -/
theorem gradeZero_mul_closed_mat :
    gradeZeroProj d (loopWord true) * loopMul d true *
        (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) =
      loopMul d true * (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) := by
  have hQ := gradeZeroProj_isOrth d (loopWord true)
  have hg : (loopMul d true * (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true))) *
      (loopMul d true * (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)))ᴴ =
      (((fineCount d true * fineCount d (!true) : ℕ) : ℂ))⁻¹ • gradeZeroProj d (loopWord true) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hQ.hermitian, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gradeZeroProj d _ ⊗ₖ gradeZeroProj d _), ← Matrix.mul_kronecker_mul, hQ.idempotent,
      ← Matrix.mul_assoc, loopMul_gram]
  rw [Matrix.mul_assoc]
  exact range_of_gram hQ.hermitian hQ.idempotent hg

/-- The passage of the doubled wire through itself commutes with `Q ⊗ Q`. -/
theorem loopCross_gradeZero :
    loopCross d true * (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) =
      (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) * loopCross d true :=
  stringCross_intertwine _ _ (GradeZeroString.ofActual d (loopWord true) (gradeZeroProj_actual d (loopWord true)))
    (GradeZeroString.ofActual d (loopWord true) (gradeZeroProj_actual d (loopWord true)))

/-- The cup of the grade-zero algebra lies in the range of `Q ⊗ Q`. -/
theorem sepCupCol_proj :
    (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) * sepCupCol d = sepCupCol d := by
  have hQ := gradeZeroProj_isOrth d (loopWord true)
  rw [sepCupCol, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ.idempotent]

/-- **The separability diagram read through an isometry onto the part of grade zero**: for `ι ι^* = Q`,
`m₀ (1 ⊗ m₀ c₀)(𝔴₀ ⊗ 1) = |Γ|⁻¹ ι^* Λ ι` for `m₀ = ι^* m (ι ⊗ ι)`, `c₀ = (ι^* ⊗ ι^*) c (ι ⊗ ι)` and
`𝔴₀ = m₀^* ι^* 𝟙`. -/
theorem sepDiagramMat_gradeZero {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (ι : Matrix (stringWire d (loopWord true)) Xo ℂ) (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = gradeZeroProj d (loopWord true)) :
    sepDiagramMat (centreMul₀ d true ι) ((ιᴴ ⊗ₖ ιᴴ) * loopCross d true * (ι ⊗ₖ ι))
        ((centreMul₀ d true ι)ᴴ * centreUnit₀ d true ι) =
      (((gradingOrder d true : ℕ) : ℂ))⁻¹ • (ιᴴ * loopProj d true * ι) := by
  have hw : (centreMul₀ d true ι)ᴴ * centreUnit₀ d true ι = (ιᴴ ⊗ₖ ιᴴ) * sepCupCol d := by
    rw [centreMul₀, centreUnit₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, sepCupCol, ← hp]
    have hQ1 : ι * ιᴴ * loopOnes d true = loopOnes d true := by rw [hp, gradeZeroProj_loopOnes]
    have hk : (ιᴴ ⊗ₖ ιᴴ) * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) = ιᴴ ⊗ₖ ιᴴ := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hι, Matrix.one_mul]
    rw [show (ιᴴ ⊗ₖ ιᴴ) * ((loopMul d true)ᴴ * ι) * (ιᴴ * loopOnes d true) =
        (ιᴴ ⊗ₖ ιᴴ) * (loopMul d true)ᴴ * (ι * ιᴴ * loopOnes d true) by simp only [Matrix.mul_assoc], hQ1]
    conv_rhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk]
  have hc := sepDiagramMat_compress ι hι (loopMul d true) (loopCross d true) (sepCupCol d)
    (by rw [hp]; exact gradeZero_mul_closed_mat d) (by rw [hp]; exact loopCross_gradeZero d)
    (by rw [hp]; exact sepCupCol_proj d)
  rw [hw]
  unfold centreMul₀
  rw [hc, sepDiagramMat_loop, loopProj_printed, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hg : ((gradingOrder d true : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (gradingOrder_pos d true).ne'
  rw [inv_mul_cancel₀ hg, one_smul]

/-- The passage of the doubled wire through itself carries `𝟙` across: `c (y ⊗ 𝟙) = 𝟙 ⊗ y`. -/
theorem loopCross_ones_right :
    loopCross d true * insertRightUnit (loopOnes d true) = insertLeftUnit (loopOnes d true) := by
  ext ⟨x', y'⟩ y
  simp only [Matrix.mul_apply, insertRightUnit, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, id, Fintype.sum_prod_type, loopOnes, Matrix.of_apply, mul_one, one_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact loopCross_wire_ones d true x' y' y

end Doubled

/-! ### The grade-zero algebra -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιA" => zeroAlgIota M xfer roots conj keep positive d hpc

theorem zeroAlgSelf_eq :
    zeroAlgSelf M xfer roots conj keep positive d hpc = ((ιA)ᴴ ⊗ₖ (ιA)ᴴ) * loopCross d true * (ιA ⊗ₖ ιA) := rfl

/-- The separability diagram of `𝔄`, `zeroAlgSepD₀`, as a matrix. -/
theorem zeroAlgSepD₀_eq_sepDiagramMat :
    zeroAlgSepD₀ M xfer roots conj keep positive d hpc =
      sepDiagramMat (zeroAlgMul M xfer roots conj keep positive d hpc) (zeroAlgSelf M xfer roots conj keep positive d hpc)
        ((zeroAlgMul M xfer roots conj keep positive d hpc)ᴴ * zeroAlgUnit M xfer roots conj keep positive d hpc) :=
  rfl

/-- **The separability diagram of `𝔄` in the normalisation of Step 3**: with `m₀ = ι^* m (ι ⊗ ι)`, `u₀ = ι^* 𝟙`
and the cup `𝔴 = m₀^* u₀`, `Z_𝔄 = |Γ| m₀ (1 ⊗ m₀ c_𝔄)(𝔴 ⊗ 1)`. -/
theorem zeroAlgCentreProj_eq_sep₀ :
    zeroAlgCentreProj M xfer roots conj keep positive d hpc =
      ((gradingOrder d true : ℕ) : ℂ) • sepDiagramMat (centreMul₀ d true ιA)
        (zeroAlgSelf M xfer roots conj keep positive d hpc) ((centreMul₀ d true ιA)ᴴ * centreUnit₀ d true ιA) := by
  have hι := zeroAlgBundle_iso M xfer roots conj keep positive d hpc
  have hp := zeroAlgBundle_range M xfer roots conj keep positive d hpc
  rw [zeroAlgSelf_eq, sepDiagramMat_gradeZero d ιA hι hp, smul_smul]
  have hg : ((gradingOrder d true : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (gradingOrder_pos d true).ne'
  have hQ : (ιA)ᴴ * gradeZeroProj d (loopWord true) = (ιA)ᴴ := by
    rw [← hp, ← Matrix.mul_assoc, hι, Matrix.one_mul]
  rw [mul_inv_cancel₀ hg, one_smul, zeroAlgCentreProj, centreProj, ← Matrix.mul_assoc ((ιA)ᴴ), hQ]

/-- **Lemma 15.63, the centre, as printed**: `Z_𝔄 = |Γ| m₀ (m₀ ⊗ 1)(1 ⊗ c_𝔄)(𝔴 ⊗ 1)` with the product `m₀` and unit
`u₀` of Step 1 and the cup `𝔴 = m₀^* u₀`, `|Γ| = s_R s_L`. -/
theorem zeroAlgCentreProj_eq_printed :
    zeroAlgCentreProj M xfer roots conj keep positive d hpc =
      ((gradingOrder d true : ℕ) : ℂ) • sepDiagramPrinted (centreMul₀ d true ιA)
        (zeroAlgSelf M xfer roots conj keep positive d hpc) ((centreMul₀ d true ιA)ᴴ * centreUnit₀ d true ιA) := by
  have hA := (zeroAlgBundle_laws M xfer roots conj keep positive d hpc).assoc
  have hσ := zeroAlgScale_ne M d
  have hassoc : centreMul₀ d true ιA * multiplyFirstPair (centreMul₀ d true ιA) =
      centreMul₀ d true ιA * ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ centreMul₀ d true ιA) := by
    have e1 : ∀ (a : ℂ) (m : Matrix (BA).X.Xo ((BA).X.Xo × (BA).X.Xo) ℂ),
        multiplyFirstPair (a • m) = a • multiplyFirstPair m := fun a m => by
      unfold multiplyFirstPair; rw [Matrix.smul_kronecker]; rfl
    have hA' : (zeroAlgScale M d • centreMul₀ d true ιA) *
        multiplyFirstPair (zeroAlgScale M d • centreMul₀ d true ιA) =
        (zeroAlgScale M d • centreMul₀ d true ιA) *
          ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ (zeroAlgScale M d • centreMul₀ d true ιA)) := hA
    rw [e1, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul] at hA'
    exact smul_right_injective _ (mul_ne_zero hσ hσ) hA'
  rw [sepDiagramPrinted_eq _ _ hassoc]
  exact zeroAlgCentreProj_eq_sep₀ M xfer roots conj keep positive d hpc

/-- **Lemma 15.63, the centre, in the normalisation of Lemma 15.67** (`κ = 1`): for the special product `m_𝔄` and the
unit `u_𝔄` of the grade-zero algebra, the separability diagram `zeroAlgSepD₀ = m_𝔄 (1 ⊗ m_𝔄 c_𝔄)(𝔴 ⊗ 1)`, the cup
`𝔴 = m_𝔄^* u_𝔄`, is the centre projection `Z_𝔄 = ι_𝔄^* Z ι_𝔄`. -/
theorem zeroAlgSepD₀_eq_centreProj :
    zeroAlgSepD₀ M xfer roots conj keep positive d hpc = zeroAlgCentreProj M xfer roots conj keep positive d hpc := by
  have hσ := zeroAlgScale_ne M d
  have hσr : star (zeroAlgScale M d) = zeroAlgScale M d := Complex.conj_ofReal _
  have hw : (zeroAlgMul M xfer roots conj keep positive d hpc)ᴴ * zeroAlgUnit M xfer roots conj keep positive d hpc =
      (centreMul₀ d true ιA)ᴴ * centreUnit₀ d true ιA := by
    rw [zeroAlgMul, zeroAlgUnit, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσr,
      mul_inv_cancel₀ hσ, one_smul]
  have hs : zeroAlgScale M d * zeroAlgScale M d = ((gradingOrder d true : ℕ) : ℂ) := by
    rw [zeroAlgScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [zeroAlgSepD₀_eq_sepDiagramMat, hw, zeroAlgMul, sepDiagramMat_smul_mul, hs]
  exact (zeroAlgCentreProj_eq_sep₀ M xfer roots conj keep positive d hpc).symm

/-- **The separability diagram of `𝔄` in the printed form `m_𝔄 (m_𝔄 ⊗ 1)(1 ⊗ c_𝔄)(𝔴 ⊗ 1)`** (`κ = 1`). -/
theorem zeroAlgSepPrinted_eq_centreProj :
    sepDiagramPrinted (zeroAlgMul M xfer roots conj keep positive d hpc)
        (zeroAlgSelf M xfer roots conj keep positive d hpc)
        ((zeroAlgMul M xfer roots conj keep positive d hpc)ᴴ * zeroAlgUnit M xfer roots conj keep positive d hpc) =
      zeroAlgCentreProj M xfer roots conj keep positive d hpc := by
  rw [sepDiagramPrinted_eq _ _ (zeroAlgBundle_laws M xfer roots conj keep positive d hpc).assoc,
    ← zeroAlgSepD₀_eq_sepDiagramMat]
  exact zeroAlgSepD₀_eq_centreProj M xfer roots conj keep positive d hpc

/-- **The passage of `𝔄` through itself carries its unit across**: `c_𝔄 (x ⊗ u_𝔄) = u_𝔄 ⊗ x`. -/
theorem zeroAlgSelf_rightUnit :
    zeroAlgSelf M xfer roots conj keep positive d hpc *
        insertRightUnit (zeroAlgUnit M xfer roots conj keep positive d hpc) =
      insertLeftUnit (zeroAlgUnit M xfer roots conj keep positive d hpc) := by
  have hp := zeroAlgBundle_range M xfer roots conj keep positive d hpc
  have hι := zeroAlgBundle_iso M xfer roots conj keep positive d hpc
  have hQ1 : ιA * centreUnit₀ d true ιA = loopOnes d true := by
    rw [centreUnit₀, ← Matrix.mul_assoc, hp, gradeZeroProj_loopOnes]
  have hR : (ιA ⊗ₖ ιA) * insertRightUnit (centreUnit₀ d true ιA) = insertRightUnit (loopOnes d true) * ιA := by
    rw [kron_insertRightUnit, hQ1]
  have hL : ((ιA)ᴴ ⊗ₖ (ιA)ᴴ) * (insertLeftUnit (loopOnes d true) * ιA) = insertLeftUnit (centreUnit₀ d true ιA) := by
    rw [← Matrix.mul_assoc, kron_insertLeftUnit, Matrix.mul_assoc, hι, Matrix.mul_one, centreUnit₀]
  have hu : zeroAlgUnit M xfer roots conj keep positive d hpc = (zeroAlgScale M d)⁻¹ • centreUnit₀ d true ιA := rfl
  rw [hu, insertRightUnit_smul, insertLeftUnit_smul, Matrix.mul_smul]
  refine congrArg _ ?_
  rw [zeroAlgSelf_eq]
  calc ((ιA)ᴴ ⊗ₖ (ιA)ᴴ) * loopCross d true * (ιA ⊗ₖ ιA) * insertRightUnit (centreUnit₀ d true ιA)
      = ((ιA)ᴴ ⊗ₖ (ιA)ᴴ) * (loopCross d true * insertRightUnit (loopOnes d true)) * ιA := by
        rw [Matrix.mul_assoc _ (ιA ⊗ₖ ιA), hR]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [loopCross_ones_right, Matrix.mul_assoc, hL]

end SymPlGH.Paper.Section15Steps
