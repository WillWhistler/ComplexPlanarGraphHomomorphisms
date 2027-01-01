module

public import SymPlGH.Evaluation.Odd.Fine.HostOpening
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine host `D_R ⊗_τ D_L` on the labels as a special dagger Frobenius algebra (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17.

On the labels `FineProbeLabel S T true × FineProbeLabel S T false` the product of the fine host
(`FineCodeData.hostProductMat`) is the opened product of the two COPY algebras through `τ`
(`hostProductMat_eq`). The passage `R_0 = τᴴ` of `D_R` through `D_L` is the exchange of the family
(`FineCodeData.back`), unitary, natural for the coproducts of both strands (the adjoints of the COPY laws
of the exchanges) and flipping both units (`ProbeExchangeUnits`). So the host is special dagger Frobenius
with the unit `η ⊗ η`, the product of the two columns of ones (`labelHost_laws`), and the squared norm of
the unit is the number of labels (the `unitNorm` of `labelGraded`).

With grade projections on the labels satisfying the laws of `GradedFrobenius`, the host is a graded
standard Frobenius algebra (`labelGraded`); the grading by the one-point group is one such
(`labelUngraded`, with column scalar `1`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped Kronecker

section Units

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **An exchange with the unit laws flips the unit of the strand it passes**: the column of ones of
`P` passes `C : P ⊗ Q → Q ⊗ P` as the unit carrier. -/
theorem passNatural_onesCol_of_units {C : Matrix (Q × P) (P × Q) ℂ} (h : ProbeExchangeUnits C) :
    MatrixPassNatural unitCarrierPassage C (onesCol P) := by
  unfold MatrixPassNatural
  ext ⟨u, v⟩ ⟨_, b⟩
  have e := h.first u v b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage,
    submatrix_apply, onesCol, of_apply, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Fintype.sum_unique]
  rw [e]

omit [DecidableEq P] in
theorem onesCol_unitNormSq : ((onesCol P)ᴴ * onesCol P) () () = Fintype.card P := by
  simp [Matrix.mul_apply, onesCol, Finset.card_univ]

end Units

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The labels of the fine host `D_R ⊗ D_L`. -/
abbrev HostLabel (S T : Finset (Fin q)) : Type := FineProbeLabel S T true × FineProbeLabel S T false

/-- **The unit of the fine host** `η ⊗ η`: the product of the two columns of ones. -/
abbrev hostLabelUnit : Matrix (HostLabel S T) Unit ℂ :=
  columnTensor (onesCol (FineProbeLabel S T true)) (onesCol (FineProbeLabel S T false))

/-- The passage `R_0 = τᴴ` of `D_R` through `D_L` is the exchange of the family. -/
theorem exch_true_false : d.exch true false = (d.exch false true)ᴴ := d.back

/-- **The product of the fine host is the opened product through `R_0`**: `(μ_R ⊗ μ_L)(I ⊗ R_0ᴴ ⊗ I)`. -/
theorem hostProductMat_eq :
    d.hostProductMat = Structure.openedMul (coordinateCopy (C := FineProbeLabel S T true))ᴴ
      (d.exch true false)ᴴ (coordinateCopy (C := FineProbeLabel S T false))ᴴ := by
  rw [d.exch_true_false, conjTranspose_conjTranspose]

/-- **The fine host `D_R ⊗_τ D_L` is a special dagger Frobenius algebra** (Lemmas 15.16 and 15.17) on
the labels, with the unit `η ⊗ η`. -/
theorem labelHost_laws : SpecialDaggerFrobeniusMatrix d.hostProductMat (hostLabelUnit (S := S) (T := T)) 1 := by
  have u : (d.exch true false)ᴴ * d.exch true false = 1 := (d.F.exchange true false).iso
  have u' : d.exch true false * (d.exch true false)ᴴ = 1 := (d.F.exchange true false).coiso
  have v : (d.exch false true)ᴴ * d.exch false true = 1 := (d.F.exchange false true).iso
  have v' : d.exch false true * (d.exch false true)ᴴ = 1 := (d.F.exchange false true).coiso
  have hc := successiveCablePassage_unitary _ _ u u' u u'
  have hd := successiveCablePassage_unitary _ _ v v' v v'
  have natK : MatrixPassNatural (d.exch true false)
      (successiveCablePassage (d.exch true false) (d.exch true false))
      (coordinateCopy (C := FineProbeLabel S T true))ᴴᴴ :=
    MatrixPassNatural.adjoint (d.F.exchange true false).copyLeft hc.2 u
  have natA₀ : MatrixPassNatural (d.exch false true)
      (successiveCablePassage (d.exch false true) (d.exch false true))
      (coordinateCopy (C := FineProbeLabel S T false))ᴴᴴ :=
    MatrixPassNatural.adjoint (d.F.exchange false true).copyLeft hd.2 v
  have hadj : (d.exch true false)ᴴ = d.exch false true := by
    rw [d.exch_true_false, conjTranspose_conjTranspose]
  have natA : MatrixPassNatural (d.exch true false)ᴴ
      (successiveCablePassage (d.exch true false)ᴴ (d.exch true false)ᴴ)
      (coordinateCopy (C := FineProbeLabel S T false))ᴴᴴ := by
    rw [hadj]; exact natA₀
  have unitK : MatrixPassNatural unitCarrierPassage (d.exch true false)
      (onesCol (FineProbeLabel S T true)) :=
    passNatural_onesCol_of_units (d.F.exchange true false).units
  have unitA : MatrixPassNatural unitCarrierPassage (d.exch true false)ᴴ
      (onesCol (FineProbeLabel S T false)) := by
    rw [hadj]; exact passNatural_onesCol_of_units (d.F.exchange false true).units
  rw [d.hostProductMat_eq]
  exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ coordinateCopy_specialDaggerFrobenius
    coordinateCopy_specialDaggerFrobenius u u' natK natA unitK unitA

/-- **The fine host on the labels as a graded standard Frobenius algebra** for grade projections on the
labels with the laws of `GradedFrobenius` (Lemmas 15.17 and 15.16). -/
def labelGraded {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (P : Γ → Matrix (HostLabel S T) (HostLabel S T) ℂ) (P_herm : ∀ g, (P g)ᴴ = P g)
    (P_mul : ∀ g h, P g * P h = if g = h then P g else 0) (P_sum : ∑ g, P g = 1)
    (fusion : ∀ g h, P (g + h) * d.hostProductMat * (P g ⊗ₖ P h) = d.hostProductMat * (P g ⊗ₖ P h))
    (unit_zero : P 0 * hostLabelUnit = hostLabelUnit) (σ : ℝ) (σ_pos : 0 < σ)
    (column : ∀ g, d.hostProductMat * ((1 : Matrix (HostLabel S T) (HostLabel S T) ℂ) ⊗ₖ P g) *
      d.hostProductMatᴴ = (σ : ℂ) • 1) :
    GradedFrobenius (HostLabel S T) Γ where
  m := d.hostProductMat
  η := hostLabelUnit
  laws := d.labelHost_laws
  unitNorm := by
    change ((columnTensor (onesCol (FineProbeLabel S T true)) (onesCol (FineProbeLabel S T false)))ᴴ *
      columnTensor (onesCol (FineProbeLabel S T true)) (onesCol (FineProbeLabel S T false))) () () = _
    rw [Structure.columnTensor_unitNormSq, onesCol_unitNormSq, onesCol_unitNormSq, Fintype.card_prod,
      Nat.cast_mul]
  P := P
  P_herm := P_herm
  P_mul := P_mul
  P_sum := P_sum
  fusion := fusion
  unit_zero := unit_zero
  σ := σ
  σ_pos := σ_pos
  column := column

/-- **The fine host on the labels with the grading by the one-point group**: the only grade is the
whole host, with column scalar `1` (`m mᴴ = 1`). -/
def labelUngraded : GradedFrobenius (HostLabel S T) Unit :=
  d.labelGraded (fun _ => 1) (fun _ => conjTranspose_one) (fun _ _ => by simp)
    (by simp) (fun _ _ => by rw [Matrix.one_mul]) (Matrix.one_mul _) 1 one_pos
    (fun _ => by rw [one_kronecker_one, Matrix.mul_one, d.labelHost_laws.special]; simp)

theorem labelUngraded_m : d.labelUngraded.m = d.hostProductMat := rfl

theorem labelUngraded_η : d.labelUngraded.η = hostLabelUnit := rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
