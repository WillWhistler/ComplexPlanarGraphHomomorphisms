module

public import SymPlGH.Decision.ReplicaDatum.Tables

/-!
# The synchronized replica of a framed product datum

Section 41, the synchronised power, and Section 42, the replica of a cyclic datum: the synchronized
replica of order `d` replaces each colour by an ordered `d`-tuple and each generator by its grouped
`d`-fold tensor power, retaining the same labels and legal incidences. The replica is read in a
field `F` through a field homomorphism `φ` of the field of the datum, so that it may also be taken
over an extension (the identity of the field gives the replica itself). For a framed product datum
`D` over a presentation `P` with residue palette `R`:

* `Presentation.replica P d φ`: the block `(φ B)^{⊗d}` and the fields `(φ f)^{⊗d}` with the same
  labels;
* `ResiduePalette.replica R d φ`: the same orders and the same grade at every label;
* `FramedProductData.replica D d φ`: the same root orders, periods and framed orders, with the
  replicated gauges.

The framed palette of the replica has the matrix `H^{⊗d}` (`replica_presentation_block`), and its
finite framed families are the replicas of the framed families of `D` at the same residues
(`mem_replica_leftFamilies`). Hence every field label of the replica carries the replica of a field
of `D` with the same grade (`replicaLeftOrigin`, the converse "a replica diagram has an original
with the same incidences"), and every field of `D` has a label of the replica with the same grade
carrying its replica (`replicaLeftLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

variable {l r : ℕ}

/-- **The synchronized replica of a presentation** (Section 41), read in the field `F` through
`φ`: the block `(φ B)^{⊗d}` on the replica colours, and every field `(φ f)^{⊗d}` at its original
label. -/
def Presentation.replica (P : Presentation l r) (d : ℕ) {F : ExactFieldPresentation}
    (φ : P.field.K →+* F.K) : Presentation (l ^ d) (r ^ d) where
  field := F
  block := repBlock d fun a b => φ (P.block a b)
  leftFields := P.leftFields.map fun f => repTable d fun z => φ (f z)
  rightFields := P.rightFields.map fun f => repTable d fun z => φ (f z)

namespace Presentation

variable (P : Presentation l r) (d : ℕ) {F : ExactFieldPresentation} (φ : P.field.K →+* F.K)

/-- The left labels of the replica are the original labels. -/
def replicaLeftLabel : Fin P.leftFields.length ≃ Fin (P.replica d φ).leftFields.length :=
  finCongr (List.length_map _).symm

/-- The right labels of the replica are the original labels. -/
def replicaRightLabel : Fin P.rightFields.length ≃ Fin (P.replica d φ).rightFields.length :=
  finCongr (List.length_map _).symm

/-- The left fields of the replica are the replicated left fields. -/
theorem replica_leftFields_get (μ : Fin (P.replica d φ).leftFields.length) :
    (P.replica d φ).leftFields.get μ =
      repTable d fun z => φ (P.leftFields.get ((P.replicaLeftLabel d φ).symm μ) z) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [Presentation.replica, List.getElem_map]
  rfl

/-- The right fields of the replica are the replicated right fields. -/
theorem replica_rightFields_get (μ : Fin (P.replica d φ).rightFields.length) :
    (P.replica d φ).rightFields.get μ =
      repTable d fun z => φ (P.rightFields.get ((P.replicaRightLabel d φ).symm μ) z) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [Presentation.replica, List.getElem_map]
  rfl

end Presentation

/-- **The replica of a residue palette**: the same orders, and at every label the grade of the
original label. -/
def ResiduePalette.replica {P : Presentation l r} (R : ResiduePalette P) (d : ℕ)
    {F : ExactFieldPresentation} (φ : P.field.K →+* F.K) : ResiduePalette (P.replica d φ) where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade := R.left_grade ∘ (P.replicaLeftLabel d φ).symm
  right_grade := R.right_grade ∘ (P.replicaRightLabel d φ).symm
  leftGrade_lt _ := R.leftGrade_lt _
  rightGrade_lt _ := R.rightGrade_lt _

variable {P : Presentation l r} {R : ResiduePalette P}

/-- **The replica of a framed product datum** (Section 42: the period `h`, the residues and both
core indices are kept at the replica): the same root orders, gauge periods and framed orders, with the
replicated gauges. -/
def FramedProductData.replica (D : FramedProductData P R) (d : ℕ) {F : ExactFieldPresentation}
    (φ : P.field.K →+* F.K) : FramedProductData (P.replica d φ) (R.replica d φ) where
  leftRootOrder := D.leftRootOrder
  leftRootPositive := D.leftRootPositive
  leftRootOrZero mark x := by
    rw [P.replica_leftFields_get d φ]
    exact repTable_rootOrZero d (fun z => rootOrZero_map φ (D.leftRootOrZero _ z)) x
  rightRootOrder := D.rightRootOrder
  rightRootPositive := D.rightRootPositive
  rightRootOrZero mark y := by
    rw [P.replica_rightFields_get d φ]
    exact repTable_rootOrZero d (fun z => rootOrZero_map φ (D.rightRootOrZero _ z)) y
  leftGauge := repTable d fun z => φ (D.leftGauge z)
  rightGauge := repTable d fun z => φ (D.rightGauge z)
  leftPeriod := D.leftPeriod
  rightPeriod := D.rightPeriod
  leftPeriodPositive := D.leftPeriodPositive
  rightPeriodPositive := D.rightPeriodPositive
  leftOriginalPeriod := D.leftOriginalPeriod
  rightOriginalPeriod := D.rightOriginalPeriod
  leftGaugeOrder := repTable_pow_eq_one d fun z => by
    have h := congrArg φ (D.leftGaugeOrder z)
    rw [map_pow, map_one] at h
    exact h
  rightGaugeOrder := repTable_pow_eq_one d fun z => by
    have h := congrArg φ (D.rightGaugeOrder z)
    rw [map_pow, map_one] at h
    exact h
  leftFramedOrder := D.leftFramedOrder
  rightFramedOrder := D.rightFramedOrder
  leftFramedPositive := D.leftFramedPositive
  rightFramedPositive := D.rightFramedPositive
  leftFramedDivides := D.leftFramedDivides
  rightFramedDivides := D.rightFramedDivides

namespace FramedProductData

variable (D : FramedProductData P R) (d : ℕ) {F : ExactFieldPresentation} (φ : P.field.K →+* F.K)

/-- **The matrix of the replica is `H^{⊗d}`** (Section 41): the gauged block of the replica is
the replica of the gauged block. -/
theorem replica_presentation_block (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    (D.replica d φ).presentation.block x y =
      repBlock d (fun a b => φ (D.presentation.block a b)) x y := by
  have h := repTable_mul_repBlock_mul d (fun a b => φ (P.block a b)) (fun z => φ (D.leftGauge z))
    (fun z => φ (D.rightGauge z)) x y
  refine h.trans ?_
  simp only [repBlock_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = φ (D.leftGauge _ * P.block _ _ * D.rightGauge _)
  rw [map_mul, map_mul]

/-- **The left field sets of the replica** (Section 42: its field sets consist of the powers
`f^{⊗d}` with the original labels): the framed family of the replica at each residue consists of
the replicas of the framed family of `D` at that residue. -/
theorem mem_replica_leftFamilies (residue : Fin D.leftFramedOrder) (t : Fin (l ^ d) → F.K) :
    t ∈ (D.replica d φ).leftFamilies residue ↔
      ∃ s ∈ D.leftFamilies residue, t = repTable d fun z => φ (s z) :=
  mem_framedProductTableFinset_map_repTable d φ P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) _ (fun _ => rfl) D.leftRootOrder
    D.leftRootPositive D.leftRootOrZero _ D.leftGauge D.leftPeriod D.leftFramedOrder residue t

/-- **The right field sets of the replica** consist of the replicas of the framed family of `D` at
each residue. -/
theorem mem_replica_rightFamilies (residue : Fin D.rightFramedOrder) (t : Fin (r ^ d) → F.K) :
    t ∈ (D.replica d φ).rightFamilies residue ↔
      ∃ s ∈ D.rightFamilies residue, t = repTable d fun z => φ (s z) :=
  mem_framedProductTableFinset_map_repTable d φ P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) _ (fun _ => rfl) D.rightRootOrder
    D.rightRootPositive D.rightRootOrZero _ D.rightGauge D.rightPeriod D.rightFramedOrder residue t

/-- **A replica field has an original with the same label** (Section 42: a replica diagram
has an original with the same incidences, by an original for every generator with its
label): every left field label of the replica carries the replica of a left field of `D` of the
same grade. -/
theorem exists_replicaLeftOrigin (μ : Fin (D.replica d φ).presentation.leftFields.length) :
    ∃ ν : Fin D.presentation.leftFields.length,
      D.residuePalette.left_grade ν = (D.replica d φ).residuePalette.left_grade μ ∧
        (D.replica d φ).presentation.leftFields.get μ =
          repTable d fun z => φ (D.presentation.leftFields.get ν z) := by
  have hmem := framedTableField_grade_mem (D.replica d φ).leftFamilies μ
  obtain ⟨s, hs, heq⟩ := (D.mem_replica_leftFamilies d φ _ _).mp hmem
  obtain ⟨ν, hgrade, hget⟩ := exists_framedTableFieldLabel D.leftFamilies _ s hs
  refine ⟨ν, congrArg Fin.val hgrade, ?_⟩
  change (framedTableFieldList (D.replica d φ).leftFamilies).get μ = _
  rw [heq]
  change (repTable d fun z => φ (s z)) =
    repTable d fun z => φ ((framedTableFieldList D.leftFamilies).get ν z)
  rw [hget]

/-- Every right field label of the replica carries the replica of a right field of `D` of the same
grade. -/
theorem exists_replicaRightOrigin (μ : Fin (D.replica d φ).presentation.rightFields.length) :
    ∃ ν : Fin D.presentation.rightFields.length,
      D.residuePalette.right_grade ν = (D.replica d φ).residuePalette.right_grade μ ∧
        (D.replica d φ).presentation.rightFields.get μ =
          repTable d fun z => φ (D.presentation.rightFields.get ν z) := by
  have hmem := framedTableField_grade_mem (D.replica d φ).rightFamilies μ
  obtain ⟨s, hs, heq⟩ := (D.mem_replica_rightFamilies d φ _ _).mp hmem
  obtain ⟨ν, hgrade, hget⟩ := exists_framedTableFieldLabel D.rightFamilies _ s hs
  refine ⟨ν, congrArg Fin.val hgrade, ?_⟩
  change (framedTableFieldList (D.replica d φ).rightFamilies).get μ = _
  rw [heq]
  change (repTable d fun z => φ (s z)) =
    repTable d fun z => φ ((framedTableFieldList D.rightFamilies).get ν z)
  rw [hget]

/-- **Every original field has a replica label** (Section 42): every left field of `D` has a
left label of the replica of the same grade carrying its replica. -/
theorem exists_replicaLeftLabel (ν : Fin D.presentation.leftFields.length) :
    ∃ μ : Fin (D.replica d φ).presentation.leftFields.length,
      (D.replica d φ).residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
        (D.replica d φ).presentation.leftFields.get μ =
          repTable d fun z => φ (D.presentation.leftFields.get ν z) := by
  have hmem := framedTableField_grade_mem D.leftFamilies ν
  have hrep : (repTable d fun z => φ (D.presentation.leftFields.get ν z)) ∈
      (D.replica d φ).leftFamilies (framedTableFieldGrade D.leftFamilies ν) :=
    (D.mem_replica_leftFamilies d φ _ _).mpr ⟨_, hmem, rfl⟩
  obtain ⟨μ, hgrade, hget⟩ := exists_framedTableFieldLabel (D.replica d φ).leftFamilies _ _ hrep
  exact ⟨μ, congrArg Fin.val hgrade, hget⟩

/-- Every right field of `D` has a right label of the replica of the same grade carrying its
replica. -/
theorem exists_replicaRightLabel (ν : Fin D.presentation.rightFields.length) :
    ∃ μ : Fin (D.replica d φ).presentation.rightFields.length,
      (D.replica d φ).residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
        (D.replica d φ).presentation.rightFields.get μ =
          repTable d fun z => φ (D.presentation.rightFields.get ν z) := by
  have hmem := framedTableField_grade_mem D.rightFamilies ν
  have hrep : (repTable d fun z => φ (D.presentation.rightFields.get ν z)) ∈
      (D.replica d φ).rightFamilies (framedTableFieldGrade D.rightFamilies ν) :=
    (D.mem_replica_rightFamilies d φ _ _).mpr ⟨_, hmem, rfl⟩
  obtain ⟨μ, hgrade, hget⟩ := exists_framedTableFieldLabel (D.replica d φ).rightFamilies _ _ hrep
  exact ⟨μ, congrArg Fin.val hgrade, hget⟩

/-- A chosen original of a left field label of the replica. -/
def replicaLeftOrigin (μ : Fin (D.replica d φ).presentation.leftFields.length) :
    Fin D.presentation.leftFields.length :=
  Classical.choose (D.exists_replicaLeftOrigin d φ μ)

/-- A chosen original of a right field label of the replica. -/
def replicaRightOrigin (μ : Fin (D.replica d φ).presentation.rightFields.length) :
    Fin D.presentation.rightFields.length :=
  Classical.choose (D.exists_replicaRightOrigin d φ μ)

/-- A chosen replica label of a left field of `D`. -/
def replicaLeftLabel (ν : Fin D.presentation.leftFields.length) :
    Fin (D.replica d φ).presentation.leftFields.length :=
  Classical.choose (D.exists_replicaLeftLabel d φ ν)

/-- A chosen replica label of a right field of `D`. -/
def replicaRightLabel (ν : Fin D.presentation.rightFields.length) :
    Fin (D.replica d φ).presentation.rightFields.length :=
  Classical.choose (D.exists_replicaRightLabel d φ ν)

/-- The left origin of every replica field has the same grade and the field is the replica of the
    origin field. -/
theorem replicaLeftOrigin_spec (μ : Fin (D.replica d φ).presentation.leftFields.length) :
    D.residuePalette.left_grade (D.replicaLeftOrigin d φ μ) =
        (D.replica d φ).residuePalette.left_grade μ ∧
      (D.replica d φ).presentation.leftFields.get μ =
        repTable d fun z => φ (D.presentation.leftFields.get (D.replicaLeftOrigin d φ μ) z) :=
  Classical.choose_spec (D.exists_replicaLeftOrigin d φ μ)

/-- The right origin of every replica field has the same grade and the field is the replica of the
    origin field. -/
theorem replicaRightOrigin_spec (μ : Fin (D.replica d φ).presentation.rightFields.length) :
    D.residuePalette.right_grade (D.replicaRightOrigin d φ μ) =
        (D.replica d φ).residuePalette.right_grade μ ∧
      (D.replica d φ).presentation.rightFields.get μ =
        repTable d fun z => φ (D.presentation.rightFields.get (D.replicaRightOrigin d φ μ) z) :=
  Classical.choose_spec (D.exists_replicaRightOrigin d φ μ)

/-- The replica label of every left field has the same grade and the replica of that field. -/
theorem replicaLeftLabel_spec (ν : Fin D.presentation.leftFields.length) :
    (D.replica d φ).residuePalette.left_grade (D.replicaLeftLabel d φ ν) =
        D.residuePalette.left_grade ν ∧
      (D.replica d φ).presentation.leftFields.get (D.replicaLeftLabel d φ ν) =
        repTable d fun z => φ (D.presentation.leftFields.get ν z) :=
  Classical.choose_spec (D.exists_replicaLeftLabel d φ ν)

/-- The replica label of every right field has the same grade and the replica of that field. -/
theorem replicaRightLabel_spec (ν : Fin D.presentation.rightFields.length) :
    (D.replica d φ).residuePalette.right_grade (D.replicaRightLabel d φ ν) =
        D.residuePalette.right_grade ν ∧
      (D.replica d φ).presentation.rightFields.get (D.replicaRightLabel d φ ν) =
        repTable d fun z => φ (D.presentation.rightFields.get ν z) :=
  Classical.choose_spec (D.exists_replicaRightLabel d φ ν)

end FramedProductData

end SymPlGH.TwoSorted
