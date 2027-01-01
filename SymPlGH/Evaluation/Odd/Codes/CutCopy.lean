module

public import SymPlGH.Evaluation.Odd.Codes.CutMatrix
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeLiteral
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# Codes read at the cut as COPY codes (Section 15 and Lemma 15.17)

Section 15 and Lemma 15.17.

At the matching cut the grade code, `Z` and `J` are COPY codes on their points (`GradeCode`,
`SuperBlocks.superBlockCode`, `LoopComparison.Points.copyCode`), and their points are even, so the
super symmetry of `ω` acts on pairs of points as the literal exchange. A lifted structure whose
product and unit read at the points of the cut as the COPY product and the vector of ones, and
whose crossings read there as the literal exchanges, satisfies all the laws of a lifted code at the
cut (`CutCopyReading.toCutLift`), hence is a lifted code family (`CutCopyReading.family`): braided
commutativity, the naturality of the crossings and the braid relations are theorems, not
hypotheses.

* `CutMatrixLift`: the laws at the cut in matrix form (special dagger Frobenius, commutativity,
  naturality of the crossings, braids, unit norm), and `CutMatrixLift.toCutLift`.
* `CutCopyReading`: the readings are COPY codes with literal crossings, `toMatrixLift`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH SymPlGH.CopyPartition
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

/-- **Lifted structural maps with their laws at the cut in matrix form.** -/
structure CutMatrixLift (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (σ : Type) (E : Set B.Pt) where
  mem : σ → N.ι
  mul : ∀ s, N.obj (mem s) ⊗ N.obj (mem s) ⟶ N.obj (mem s)
  unit : ∀ s, 𝟙_ C ⟶ N.obj (mem s)
  mul_actual : ∀ s, mul s ∈ act.actual
  unit_actual : ∀ s, unit s ∈ act.actual
  letter_mul : ∀ s b, (mul s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage (mem s) b).map) ≫ (α_ _ _ _).inv ≫
      ((N.letterPassage (mem s) b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul s)
  letter_unit : ∀ s b, (λ_ _).inv ≫ (unit s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (ρ_ _).inv ≫ (_ ◁ unit s)
  size : σ → ℕ
  neutral : ∀ s, B.neutral (N.obj (mem s))
  wire : Λ
  reaches : B.CutReaches (letter wire) E
  frob : ∀ s, ∀ α ∈ E, SpecialDaggerFrobeniusMatrix (B.mulAt (mul s) α) (B.unitAt (unit s) α) 1
  comm : ∀ s, ∀ α ∈ E,
    B.mulAt (mul s) α * B.crossAt (N.cross (mem s) (mem s)).map α = B.mulAt (mul s) α
  cross_mul : ∀ s t, ∀ α ∈ E, MatrixPassNatural
    (successiveCablePassage (B.crossAt (N.cross (mem s) (mem t)).map α)
      (B.crossAt (N.cross (mem s) (mem t)).map α))
    (B.crossAt (N.cross (mem s) (mem t)).map α) (B.mulAt (mul s) α)
  cross_unit : ∀ s t, ∀ α ∈ E, MatrixPassNatural
    (unitCarrierPassage (H := B.idx (N.obj (mem t)) α α))
    (B.crossAt (N.cross (mem s) (mem t)).map α) (B.unitAt (unit s) α)
  braid : ∀ s t u, ∀ α ∈ E, ProbeHalfBraid (B.crossAt (N.cross (mem s) (mem t)).map α)
    (B.crossAt (N.cross (mem s) (mem u)).map α) (B.crossAt (N.cross (mem t) (mem u)).map α)
  fixesCopy : ∀ s, ∀ α ∈ E,
    B.crossAt (N.cross (mem s) (mem s)).map α * (B.mulAt (mul s) α)ᴴ = (B.mulAt (mul s) α)ᴴ
  unit_norm : ∀ s, ∀ α ∈ E, (B.unitAt (unit s) α)ᴴ * B.unitAt (unit s) α = ((size s : ℂ)) • 1

namespace CutMatrixLift

variable {N : SymmetricNeutralFamily act letter} {B : BlockReading d} {σ : Type}
  {E : Set B.Pt} (L : CutMatrixLift N B σ E)

/-- **The laws at the cut from their matrix form.** -/
def toCutLift : CutLift N B σ E where
  mem := L.mem
  mul := L.mul
  unit := L.unit
  mul_actual := L.mul_actual
  unit_actual := L.unit_actual
  letter_mul := L.letter_mul
  letter_unit := L.letter_unit
  size := L.size
  neutral := L.neutral
  wire := L.wire
  reaches := L.reaches
  cut_assoc s α hα := BlockReading.cut_assoc (L.neutral s) _ α (L.frob s α hα).assoc
  cut_unit_mul s α hα := BlockReading.cut_unit_mul (L.neutral s) _ _ α (L.frob s α hα).leftUnit
  cut_mul_unit s α hα := BlockReading.cut_mul_unit (L.neutral s) _ _ α (L.frob s α hα).rightUnit
  cut_special s α hα := BlockReading.cut_special (L.neutral s) _ α (L.frob s α hα).special
  cut_frobenius s α hα := BlockReading.cut_frobenius (L.neutral s) _ α (L.frob s α hα).frobenius
  cut_comm s α hα := BlockReading.cut_comm (L.neutral s) _ _ α (L.comm s α hα)
  cut_cross_mul s t α hα :=
    BlockReading.cut_cross_mul (L.neutral s) (L.neutral t) _ _ α (L.cross_mul s t α hα)
  cut_cross_unit s t α hα :=
    BlockReading.cut_cross_unit (L.neutral s) (L.neutral t) _ _ α (L.cross_unit s t α hα)
  cut_braid s t u α hα :=
    BlockReading.cut_braid (L.neutral s) (L.neutral t) (L.neutral u) _ _ _ α (L.braid s t u α hα)
  cut_fixesCopy s α hα := BlockReading.cut_fixesCopy (L.neutral s) _ _ α (L.fixesCopy s α hα)
  cut_unit_norm s α hα := BlockReading.cut_unit_norm _ α _ (L.unit_norm s α hα)

/-- The lifted code family. -/
def family : LiftedCodeFamily N σ := L.toCutLift.family

end CutMatrixLift

section Literal

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The COPY is fixed by the exchange. -/
theorem copy_mul_exchange :
    (coordinateCopy (C := Y))ᴴ * coordinateCodeExchange (D := Y) (X := Y) =
      (coordinateCopy (C := Y))ᴴ := by
  ext i ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, coordinateCodeExchange, coordinateCopy,
    Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.mk.injEq, id, Matrix.conjTranspose_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> (try subst_vars) <;> simp_all [ite_and, eq_comm]

/-- The exchange fixes the COPY. -/
theorem exchange_mul_copy :
    coordinateCodeExchange (D := Y) (X := Y) * (coordinateCopy (C := Y))ᴴᴴ =
      (coordinateCopy (C := Y))ᴴᴴ := by
  rw [Matrix.conjTranspose_conjTranspose]
  ext ⟨a, b⟩ c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, coordinateCodeExchange, coordinateCopy,
    Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.mk.injEq, id]
  by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb, ite_and]

/-- The all-ones vector has squared norm the dimension. -/
theorem onesVec_norm : (onesVec Y)ᴴ * onesVec Y = ((Fintype.card Y : ℕ) : ℂ) • 1 := by
  ext i j
  simp [onesVec, Matrix.mul_apply]

end Literal

/-- **Lifted structural maps read at the cut as COPY codes with literal crossings.** -/
structure CutCopyReading (N : SymmetricNeutralFamily act letter) (B : BlockReading d)
    (σ : Type) (E : Set B.Pt) where
  mem : σ → N.ι
  mul : ∀ s, N.obj (mem s) ⊗ N.obj (mem s) ⟶ N.obj (mem s)
  unit : ∀ s, 𝟙_ C ⟶ N.obj (mem s)
  mul_actual : ∀ s, mul s ∈ act.actual
  unit_actual : ∀ s, unit s ∈ act.actual
  letter_mul : ∀ s b, (mul s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage (mem s) b).map) ≫ (α_ _ _ _).inv ≫
      ((N.letterPassage (mem s) b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul s)
  letter_unit : ∀ s b, (λ_ _).inv ≫ (unit s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (ρ_ _).inv ≫ (_ ◁ unit s)
  size : σ → ℕ
  neutral : ∀ s, B.neutral (N.obj (mem s))
  wire : Λ
  reaches : B.CutReaches (letter wire) E
  /-- At the cut the product is the COPY product of the points, the unit the vector of ones. -/
  mul_copy : ∀ s, ∀ α ∈ E, B.mulAt (mul s) α = (coordinateCopy (C := B.idx (N.obj (mem s)) α α))ᴴ
  unit_copy : ∀ s, ∀ α ∈ E, B.unitAt (unit s) α = onesVec (B.idx (N.obj (mem s)) α α)
  /-- The crossings read as the literal exchange of the points (the super symmetry on even
  points). -/
  cross_literal : ∀ s t, ∀ α ∈ E, B.crossAt (N.cross (mem s) (mem t)).map α =
    coordinateCodeExchange (D := B.idx (N.obj (mem s)) α α) (X := B.idx (N.obj (mem t)) α α)
  /-- The number of points over the cut. -/
  size_card : ∀ s, ∀ α ∈ E, size s = Fintype.card (B.idx (N.obj (mem s)) α α)

namespace CutCopyReading

variable {N : SymmetricNeutralFamily act letter} {B : BlockReading d} {σ : Type}
  {E : Set B.Pt} (L : CutCopyReading N B σ E)

/-- **The laws at the cut of COPY readings with literal crossings** (Lemma 15.17: the
codes are even, so braided commutativity, the naturality of the crossings and the braid
relations hold). -/
def toMatrixLift : CutMatrixLift N B σ E where
  mem := L.mem
  mul := L.mul
  unit := L.unit
  mul_actual := L.mul_actual
  unit_actual := L.unit_actual
  letter_mul := L.letter_mul
  letter_unit := L.letter_unit
  size := L.size
  neutral := L.neutral
  wire := L.wire
  reaches := L.reaches
  frob s α hα := by rw [L.mul_copy s α hα, L.unit_copy s α hα]; exact copy_specialDaggerFrobenius
  comm s α hα := by rw [L.mul_copy s α hα, L.cross_literal s s α hα]; exact copy_mul_exchange
  cross_mul s t α hα := by
    rw [L.mul_copy s α hα, L.cross_literal s t α hα, successive_literal]
    exact literal_passNatural _
  cross_unit s t α hα := by
    rw [L.unit_copy s α hα, L.cross_literal s t α hα, unitCarrier_literal]
    exact literal_passNatural _
  braid s t u α hα := by
    rw [L.cross_literal s u α hα, L.cross_literal t u α hα]
    exact probeHalfBraid_self_literal_literal _
  fixesCopy s α hα := by
    rw [L.mul_copy s α hα, L.cross_literal s s α hα]; exact exchange_mul_copy
  unit_norm s α hα := by rw [L.unit_copy s α hα, L.size_card s α hα]; exact onesVec_norm

/-- **The lifted code family of codes read at the cut as even COPY codes.** -/
def family : LiftedCodeFamily N σ := L.toMatrixLift.family

end CutCopyReading

end SymPlGH.Evaluation.Odd.Codes
