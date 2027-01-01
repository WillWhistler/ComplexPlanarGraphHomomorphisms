module

public import SymPlGH.Decision.ReplicaDatum.MixedTables
public import SymPlGH.Decision.ReplicaDatum.Frame

/-!
# The mixed replica of a framed product datum

Section 41, the synchronised power, and Section 42, the replica of a cyclic datum: each colour is replaced by
an ordered `d`-tuple and each generator by the grouped product of its digit images, with one original label at each
occurrence, kept even for coincident tables. The digit images are given by digit maps
`ψ : Fin d → (K →*₀ F.K)` (on the roots and zeros of a cyclic datum, digit `i` is `z ↦ φ(z)^{λ_i}`). For a framed
product datum `D` over a presentation `P` with residue palette `R`:

* `Presentation.replicaBy P ψ`: the block `repBlockBy ψ B` and the fields `repTableBy ψ f` with the same labels;
* `ResiduePalette.replicaBy R ψ`: the same orders and the same grade at every label;
* `FramedProductData.replicaBy D ψ`: the same root orders, periods and framed orders, with the replicated gauges.

The gauged block of the replica is the replica of the gauged block (`replicaBy_presentation_block`), and its framed
families are the replicas of the framed families of `D` at the same residues (`mem_replicaBy_leftFamilies`). Hence every
field label of the replica carries the replica of a field of `D` with the same grade (`replicaByLeftOrigin`; Section
42: every new diagram comes from an old one with the same
incidences), and every field of `D` has a label of the
replica with the same grade carrying its replica (`replicaByLeftLabel`): the original label choice in every digit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

variable {l r : ℕ}

/-- **The mixed replica of a presentation** (Section 41) through the digit maps `ψ`: the block
`repBlockBy ψ B` on the replica colours, and every field `repTableBy ψ f` at its original label. -/
def Presentation.replicaBy (P : Presentation l r) {d : ℕ} {F : ExactFieldPresentation}
    (ψ : Fin d → P.field.K →*₀ F.K) : Presentation (l ^ d) (r ^ d) where
  field := F
  block := repBlockBy ψ P.block
  leftFields := P.leftFields.map (repTableBy ψ)
  rightFields := P.rightFields.map (repTableBy ψ)

namespace Presentation

variable (P : Presentation l r) {d : ℕ} {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K)

/-- The left labels of the replica are the original labels. -/
def replicaByLeftLabel : Fin P.leftFields.length ≃ Fin (P.replicaBy ψ).leftFields.length :=
  finCongr (List.length_map _).symm

/-- The right labels of the replica are the original labels. -/
def replicaByRightLabel : Fin P.rightFields.length ≃ Fin (P.replicaBy ψ).rightFields.length :=
  finCongr (List.length_map _).symm

/-- The left fields of the mixed replica are the replicated left fields. -/
theorem replicaBy_leftFields_get (μ : Fin (P.replicaBy ψ).leftFields.length) :
    (P.replicaBy ψ).leftFields.get μ =
      repTableBy ψ (P.leftFields.get ((P.replicaByLeftLabel ψ).symm μ)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [Presentation.replicaBy, List.getElem_map]
  rfl

/-- The right fields of the mixed replica are the replicated right fields. -/
theorem replicaBy_rightFields_get (μ : Fin (P.replicaBy ψ).rightFields.length) :
    (P.replicaBy ψ).rightFields.get μ =
      repTableBy ψ (P.rightFields.get ((P.replicaByRightLabel ψ).symm μ)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [Presentation.replicaBy, List.getElem_map]
  rfl

end Presentation

/-- **The mixed replica of a residue palette**: the same orders, and at every label the grade of the original
label. -/
def ResiduePalette.replicaBy {P : Presentation l r} (R : ResiduePalette P) {d : ℕ} {F : ExactFieldPresentation}
    (ψ : Fin d → P.field.K →*₀ F.K) : ResiduePalette (P.replicaBy ψ) where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade := R.left_grade ∘ (P.replicaByLeftLabel ψ).symm
  right_grade := R.right_grade ∘ (P.replicaByRightLabel ψ).symm
  leftGrade_lt _ := R.leftGrade_lt _
  rightGrade_lt _ := R.rightGrade_lt _

variable {P : Presentation l r} {R : ResiduePalette P}

/-- **The mixed replica of a framed product datum** (Section 42: the period `h`, the residues and both core indices
are kept at the replica): the same root orders, gauge periods and framed orders, with the replicated gauges. -/
def FramedProductData.replicaBy (D : FramedProductData P R) {d : ℕ} {F : ExactFieldPresentation}
    (ψ : Fin d → P.field.K →*₀ F.K) : FramedProductData (P.replicaBy ψ) (R.replicaBy ψ) where
  leftRootOrder := D.leftRootOrder
  leftRootPositive := D.leftRootPositive
  leftRootOrZero mark x := by
    rw [P.replicaBy_leftFields_get ψ]
    exact repTableBy_rootOrZero ψ (fun z => D.leftRootOrZero _ z) x
  rightRootOrder := D.rightRootOrder
  rightRootPositive := D.rightRootPositive
  rightRootOrZero mark y := by
    rw [P.replicaBy_rightFields_get ψ]
    exact repTableBy_rootOrZero ψ (fun z => D.rightRootOrZero _ z) y
  leftGauge := repTableBy ψ D.leftGauge
  rightGauge := repTableBy ψ D.rightGauge
  leftPeriod := D.leftPeriod
  rightPeriod := D.rightPeriod
  leftPeriodPositive := D.leftPeriodPositive
  rightPeriodPositive := D.rightPeriodPositive
  leftOriginalPeriod := D.leftOriginalPeriod
  rightOriginalPeriod := D.rightOriginalPeriod
  leftGaugeOrder := repTableBy_pow_eq_one ψ D.leftGaugeOrder
  rightGaugeOrder := repTableBy_pow_eq_one ψ D.rightGaugeOrder
  leftFramedOrder := D.leftFramedOrder
  rightFramedOrder := D.rightFramedOrder
  leftFramedPositive := D.leftFramedPositive
  rightFramedPositive := D.rightFramedPositive
  leftFramedDivides := D.leftFramedDivides
  rightFramedDivides := D.rightFramedDivides

namespace FramedProductData

/-- **The gauged block of a framed datum** over the field of the presentation: `g_L(a) B(a, b) g_R(b)`. -/
def gaugedBlock (D : FramedProductData P R) (a : Fin l) (b : Fin r) : P.field.K :=
  D.leftGauge a * P.block a b * D.rightGauge b

/-- The block of the presentation of a framed datum is its gauged block. -/
theorem presentation_block_eq (D : FramedProductData P R) (a : Fin l) (b : Fin r) :
    D.presentation.block a b = D.gaugedBlock a b := rfl

variable (D : FramedProductData P R) {d : ℕ} {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K)

/-- **The matrix of the mixed replica** (Section 41, `H_λ = ⊗_i σ_{λ_i}(H)`): the gauged block of the replica
is the replica of the gauged block. -/
theorem replicaBy_presentation_block (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    (D.replicaBy ψ).presentation.block x y = repBlockBy ψ D.presentation.block x y := by
  have h := repTableBy_mul_repBlockBy_mul ψ P.block D.leftGauge D.rightGauge x y
  exact h

/-- The entries of the matrix of the mixed replica: the digit product of the digit maps of the gauged block. -/
theorem replicaBy_presentation_block_apply (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    (D.replicaBy ψ).presentation.block x y = ∏ i, ψ i (D.gaugedBlock (digits l d x i) (digits r d y i)) :=
  D.replicaBy_presentation_block ψ x y

/-- **The left field sets of the mixed replica**: the framed family of the replica at each residue consists of the
replicas of the framed family of `D` at that residue. -/
theorem mem_replicaBy_leftFamilies (residue : Fin D.leftFramedOrder) (t : Fin (l ^ d) → F.K) :
    t ∈ (D.replicaBy ψ).leftFamilies residue ↔ ∃ s ∈ D.leftFamilies residue, t = repTableBy ψ s :=
  mem_framedProductTableFinset_map_repTableBy ψ P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) _ (fun _ => rfl) D.leftRootOrder
    D.leftRootPositive D.leftRootOrZero _ D.leftGauge D.leftPeriod D.leftFramedOrder residue t

/-- **The right field sets of the mixed replica** consist of the replicas of the framed family of `D` at each
residue. -/
theorem mem_replicaBy_rightFamilies (residue : Fin D.rightFramedOrder) (t : Fin (r ^ d) → F.K) :
    t ∈ (D.replicaBy ψ).rightFamilies residue ↔ ∃ s ∈ D.rightFamilies residue, t = repTableBy ψ s :=
  mem_framedProductTableFinset_map_repTableBy ψ P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) _ (fun _ => rfl) D.rightRootOrder
    D.rightRootPositive D.rightRootOrZero _ D.rightGauge D.rightPeriod D.rightFramedOrder residue t

/-- **A replica field has an original with the same label** (Section 42): every left field label of the mixed
replica carries the replica of a left field of `D` of the same grade. -/
theorem exists_replicaByLeftOrigin (μ : Fin (D.replicaBy ψ).presentation.leftFields.length) :
    ∃ ν : Fin D.presentation.leftFields.length,
      D.residuePalette.left_grade ν = (D.replicaBy ψ).residuePalette.left_grade μ ∧
        (D.replicaBy ψ).presentation.leftFields.get μ = repTableBy ψ (D.presentation.leftFields.get ν) := by
  have hmem := framedTableField_grade_mem (D.replicaBy ψ).leftFamilies μ
  obtain ⟨s, hs, heq⟩ := (D.mem_replicaBy_leftFamilies ψ _ _).mp hmem
  obtain ⟨ν, hgrade, hget⟩ := exists_framedTableFieldLabel D.leftFamilies _ s hs
  refine ⟨ν, congrArg Fin.val hgrade, ?_⟩
  change (framedTableFieldList (D.replicaBy ψ).leftFamilies).get μ = _
  rw [heq]
  change repTableBy ψ s = repTableBy ψ ((framedTableFieldList D.leftFamilies).get ν)
  rw [hget]

/-- Every right field label of the mixed replica carries the replica of a right field of `D` of the same grade. -/
theorem exists_replicaByRightOrigin (μ : Fin (D.replicaBy ψ).presentation.rightFields.length) :
    ∃ ν : Fin D.presentation.rightFields.length,
      D.residuePalette.right_grade ν = (D.replicaBy ψ).residuePalette.right_grade μ ∧
        (D.replicaBy ψ).presentation.rightFields.get μ = repTableBy ψ (D.presentation.rightFields.get ν) := by
  have hmem := framedTableField_grade_mem (D.replicaBy ψ).rightFamilies μ
  obtain ⟨s, hs, heq⟩ := (D.mem_replicaBy_rightFamilies ψ _ _).mp hmem
  obtain ⟨ν, hgrade, hget⟩ := exists_framedTableFieldLabel D.rightFamilies _ s hs
  refine ⟨ν, congrArg Fin.val hgrade, ?_⟩
  change (framedTableFieldList (D.replicaBy ψ).rightFamilies).get μ = _
  rw [heq]
  change repTableBy ψ s = repTableBy ψ ((framedTableFieldList D.rightFamilies).get ν)
  rw [hget]

/-- **Every original field has a replica label** (Section 42): every left field of `D` has a left label of the
mixed replica of the same grade carrying its replica. -/
theorem exists_replicaByLeftLabel (ν : Fin D.presentation.leftFields.length) :
    ∃ μ : Fin (D.replicaBy ψ).presentation.leftFields.length,
      (D.replicaBy ψ).residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
        (D.replicaBy ψ).presentation.leftFields.get μ = repTableBy ψ (D.presentation.leftFields.get ν) := by
  have hmem := framedTableField_grade_mem D.leftFamilies ν
  have hrep : repTableBy ψ (D.presentation.leftFields.get ν) ∈
      (D.replicaBy ψ).leftFamilies (framedTableFieldGrade D.leftFamilies ν) :=
    (D.mem_replicaBy_leftFamilies ψ _ _).mpr ⟨_, hmem, rfl⟩
  obtain ⟨μ, hgrade, hget⟩ := exists_framedTableFieldLabel (D.replicaBy ψ).leftFamilies _ _ hrep
  exact ⟨μ, congrArg Fin.val hgrade, hget⟩

/-- Every right field of `D` has a right label of the mixed replica of the same grade carrying its replica. -/
theorem exists_replicaByRightLabel (ν : Fin D.presentation.rightFields.length) :
    ∃ μ : Fin (D.replicaBy ψ).presentation.rightFields.length,
      (D.replicaBy ψ).residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
        (D.replicaBy ψ).presentation.rightFields.get μ = repTableBy ψ (D.presentation.rightFields.get ν) := by
  have hmem := framedTableField_grade_mem D.rightFamilies ν
  have hrep : repTableBy ψ (D.presentation.rightFields.get ν) ∈
      (D.replicaBy ψ).rightFamilies (framedTableFieldGrade D.rightFamilies ν) :=
    (D.mem_replicaBy_rightFamilies ψ _ _).mpr ⟨_, hmem, rfl⟩
  obtain ⟨μ, hgrade, hget⟩ := exists_framedTableFieldLabel (D.replicaBy ψ).rightFamilies _ _ hrep
  exact ⟨μ, congrArg Fin.val hgrade, hget⟩

/-- A chosen original of a left field label of the mixed replica. -/
def replicaByLeftOrigin (μ : Fin (D.replicaBy ψ).presentation.leftFields.length) :
    Fin D.presentation.leftFields.length :=
  Classical.choose (D.exists_replicaByLeftOrigin ψ μ)

/-- A chosen original of a right field label of the mixed replica. -/
def replicaByRightOrigin (μ : Fin (D.replicaBy ψ).presentation.rightFields.length) :
    Fin D.presentation.rightFields.length :=
  Classical.choose (D.exists_replicaByRightOrigin ψ μ)

/-- A chosen mixed replica label of a left field of `D`. -/
def replicaByLeftLabel (ν : Fin D.presentation.leftFields.length) :
    Fin (D.replicaBy ψ).presentation.leftFields.length :=
  Classical.choose (D.exists_replicaByLeftLabel ψ ν)

/-- A chosen mixed replica label of a right field of `D`. -/
def replicaByRightLabel (ν : Fin D.presentation.rightFields.length) :
    Fin (D.replicaBy ψ).presentation.rightFields.length :=
  Classical.choose (D.exists_replicaByRightLabel ψ ν)

/-- The left origin of every mixed replica field has the same grade and the field is the mixed
    replica of the origin. -/
theorem replicaByLeftOrigin_spec (μ : Fin (D.replicaBy ψ).presentation.leftFields.length) :
    D.residuePalette.left_grade (D.replicaByLeftOrigin ψ μ) = (D.replicaBy ψ).residuePalette.left_grade μ ∧
      (D.replicaBy ψ).presentation.leftFields.get μ =
        repTableBy ψ (D.presentation.leftFields.get (D.replicaByLeftOrigin ψ μ)) :=
  Classical.choose_spec (D.exists_replicaByLeftOrigin ψ μ)

/-- The right origin of every mixed replica field has the same grade and the field is the mixed
    replica of the origin. -/
theorem replicaByRightOrigin_spec (μ : Fin (D.replicaBy ψ).presentation.rightFields.length) :
    D.residuePalette.right_grade (D.replicaByRightOrigin ψ μ) = (D.replicaBy ψ).residuePalette.right_grade μ ∧
      (D.replicaBy ψ).presentation.rightFields.get μ =
        repTableBy ψ (D.presentation.rightFields.get (D.replicaByRightOrigin ψ μ)) :=
  Classical.choose_spec (D.exists_replicaByRightOrigin ψ μ)

/-- The mixed replica label of every left field has the same grade and the mixed replica of that
    field. -/
theorem replicaByLeftLabel_spec (ν : Fin D.presentation.leftFields.length) :
    (D.replicaBy ψ).residuePalette.left_grade (D.replicaByLeftLabel ψ ν) = D.residuePalette.left_grade ν ∧
      (D.replicaBy ψ).presentation.leftFields.get (D.replicaByLeftLabel ψ ν) =
        repTableBy ψ (D.presentation.leftFields.get ν) :=
  Classical.choose_spec (D.exists_replicaByLeftLabel ψ ν)

/-- The mixed replica label of every right field has the same grade and the mixed replica of that
    field. -/
theorem replicaByRightLabel_spec (ν : Fin D.presentation.rightFields.length) :
    (D.replicaBy ψ).residuePalette.right_grade (D.replicaByRightLabel ψ ν) = D.residuePalette.right_grade ν ∧
      (D.replicaBy ψ).presentation.rightFields.get (D.replicaByRightLabel ψ ν) =
        repTableBy ψ (D.presentation.rightFields.get ν) :=
  Classical.choose_spec (D.exists_replicaByRightLabel ψ ν)

end FramedProductData

end SymPlGH.TwoSorted
