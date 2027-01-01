module

public import SymPlGH.Decision.ReplicaDatum.Cyclic
public import SymPlGH.Decision.Even.Sound
public import SymPlGH.Decision.ReplicaDatum.Neutral
/-!
# The replica datum of Sections 41 and 42 in one statement

Section 41, the synchronised power, and Section 42, the replica of a cyclic datum. `replicaAtRoots_spec`
collects the properties of the replica at roots `C.replicaAtRoots d` of order `d > 0` of a cyclic
datum `C` used by the even and odd decision branches: a frame with a conjugation and the square
roots `√n`, `n ≤ q ^ d`; the matrix `H^{⊗d}`; the normalized source `U^{⊗d}`; field sets consisting
of the replicas `f^{⊗d}` with the original grades; the same tag period, framed orders and even
datum; finite raw type passed to the replica; and the neutral tables of the replica, which are the
replicas of the neutral tables of `C`. Quantities in different fields are compared in `ℂ`.
`exists_replica` states that some replica frame with a cyclic datum has these properties.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ}

/-- The coefficient map of the replica at roots keeps the complex embedding. -/
theorem rootCoefficients_complexEmbedding (C : FramedCyclicPresentation D period) (d : ℕ)
    (z : P.field.K) :
    (C.rootField d).complexEmbedding (C.rootCoefficients d z) = P.field.complexEmbedding z := by
  change (C.rootField d).complexEmbedding (C.rootLift d (C.embed z)) = _
  rw [complexEmbedding_of_intoQbar (C.rootLift d) (C.rootLift_spec d).1]
  exact complexEmbedding_of_intoQbar C.embed C.preserve z
/-- **The synchronized replica at roots of a cyclic datum** (Section 42, the replica of a cyclic datum), with
a conjugation and the square roots in the field of its frame (Section 14): the period `h`, the residues and
both core indices are kept at the replica `D'`; its matrix `H^{⊗d}` is complex Hadamard of order `q^d`, its
field sets consist of the powers `f^{⊗d}` with the original labels, and the normalized source becomes
`U^{⊗d}`; finite type passes to the replica; and the neutral pair: the neutral tables of the replica are the
replicas of the neutral tables. The replica is the
replica frame `D.replica d (C.rootCoefficients d)` with the cyclic datum `C.replicaAtRoots d`. -/
theorem replicaAtRoots_spec (C : FramedCyclicPresentation D period) (d : ℕ) (hd : 0 < d) :
    (D.replica d (C.rootCoefficients d)).ConjugationRoots ∧
    (∀ x y, (P.replica d (C.rootCoefficients d)).field.complexEmbedding
        ((D.replica d (C.rootCoefficients d)).presentation.block x y) =
      ∏ i, P.field.complexEmbedding (D.presentation.block (digits q d x i) (digits q d y i))) ∧
    (∀ x y, (C.replicaAtRoots d).field.complexEmbedding
        ((((D.replica d (C.rootCoefficients d)).presentation.coefficientExtend
          (C.replicaAtRoots d).embed.toRingHom).edgeScaled (C.replicaAtRoots d).root⁻¹).block x y) =
      ∏ i, C.field.complexEmbedding
        (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
          (digits q d x i) (digits q d y i))) ∧
    (∀ μ, ∃ ν, D.residuePalette.left_grade ν = (D.replica d (C.rootCoefficients d)).residuePalette.left_grade μ ∧
      ∀ x, (P.replica d (C.rootCoefficients d)).field.complexEmbedding
          ((D.replica d (C.rootCoefficients d)).presentation.leftFields.get μ x) =
        ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
    (∀ ν, ∃ μ, (D.replica d (C.rootCoefficients d)).residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
      ∀ x, (P.replica d (C.rootCoefficients d)).field.complexEmbedding
          ((D.replica d (C.rootCoefficients d)).presentation.leftFields.get μ x) =
        ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
    (∀ μ, ∃ ν, D.residuePalette.right_grade ν = (D.replica d (C.rootCoefficients d)).residuePalette.right_grade μ ∧
      ∀ y, (P.replica d (C.rootCoefficients d)).field.complexEmbedding
          ((D.replica d (C.rootCoefficients d)).presentation.rightFields.get μ y) =
        ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
    (∀ ν, ∃ μ, (D.replica d (C.rootCoefficients d)).residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
      ∀ y, (P.replica d (C.rootCoefficients d)).field.complexEmbedding
          ((D.replica d (C.rootCoefficients d)).presentation.rightFields.get μ y) =
        ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
    (C.replicaAtRoots d).tagPeriod = C.tagPeriod ∧
    (D.replica d (C.rootCoefficients d)).leftFramedOrder = D.leftFramedOrder ∧
    (D.replica d (C.rootCoefficients d)).rightFramedOrder = D.rightFramedOrder ∧
    (IsEvenDatum D period → IsEvenDatum (D.replica d (C.rootCoefficients d)) period) ∧
    (C.HasFiniteRawType → (C.replicaAtRoots d).HasFiniteRawType) ∧
    (∀ f ∈ C.leftNeutralTables, ∃ f' ∈ (C.replicaAtRoots d).leftNeutralTables, ∀ p,
      (C.replicaAtRoots d).field.complexEmbedding (f' p) =
        ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) ∧
    (∀ f' ∈ (C.replicaAtRoots d).leftNeutralTables, ∃ f ∈ C.leftNeutralTables, ∀ p,
      (C.replicaAtRoots d).field.complexEmbedding (f' p) =
        ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) := by
  refine ⟨C.replicaAtRoots_conjugationRoots d, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
    isEvenDatum_replica hd (C.rootCoefficients d), C.hasFiniteRawType_of_replica hd _, ?_, ?_⟩
  · intro x y
    rw [D.replica_presentation_block d _ x y, repBlock_apply]
    change (C.rootField d).complexEmbedding (∏ i, C.rootCoefficients d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootCoefficients_complexEmbedding d _
  · intro x y
    exact C.replicaThrough_normalizedEntry d (C.rootCoefficients d) (C.rootField d)
      (AlgHom.id ℚ (C.rootField d).K) (C.rootLift d) (fun _ => rfl) (fun _ => rfl)
      (C.rootLift_spec d).1 x y
  · intro μ
    obtain ⟨hgrade, hget⟩ := D.replicaLeftOrigin_spec d (C.rootCoefficients d) μ
    refine ⟨_, hgrade, fun x => ?_⟩
    rw [hget, repTable_apply]
    change (C.rootField d).complexEmbedding (∏ i, C.rootCoefficients d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootCoefficients_complexEmbedding d _
  · intro ν
    obtain ⟨hgrade, hget⟩ := D.replicaLeftLabel_spec d (C.rootCoefficients d) ν
    refine ⟨_, hgrade, fun x => ?_⟩
    rw [hget, repTable_apply]
    change (C.rootField d).complexEmbedding (∏ i, C.rootCoefficients d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootCoefficients_complexEmbedding d _
  · intro μ
    obtain ⟨hgrade, hget⟩ := D.replicaRightOrigin_spec d (C.rootCoefficients d) μ
    refine ⟨_, hgrade, fun y => ?_⟩
    rw [hget, repTable_apply]
    change (C.rootField d).complexEmbedding (∏ i, C.rootCoefficients d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootCoefficients_complexEmbedding d _
  · intro ν
    obtain ⟨hgrade, hget⟩ := D.replicaRightLabel_spec d (C.rootCoefficients d) ν
    refine ⟨_, hgrade, fun y => ?_⟩
    rw [hget, repTable_apply]
    change (C.rootField d).complexEmbedding (∏ i, C.rootCoefficients d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootCoefficients_complexEmbedding d _
  · intro f hf
    refine ⟨_, C.replicaThrough_mem_leftNeutralTables d (C.rootCoefficients d) (C.rootField d)
      (AlgHom.id ℚ (C.rootField d).K) (C.rootLift d) (fun _ => rfl) (fun _ => rfl)
      (C.rootLift_spec d).1 hd hf, fun p => ?_⟩
    change (C.rootField d).complexEmbedding (∏ i, C.rootLift d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      complexEmbedding_of_intoQbar (C.rootLift d) (C.rootLift_spec d).1 _
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := C.exists_leftNeutralTables_of_replicaThrough d (C.rootCoefficients d)
      (C.rootField d) (AlgHom.id ℚ (C.rootField d).K) (C.rootLift d) (fun _ => rfl) (fun _ => rfl)
      (C.rootLift_spec d).1 hd hf'
    refine ⟨f, hf, fun p => ?_⟩
    change (C.rootField d).complexEmbedding (∏ i, C.rootLift d _) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      complexEmbedding_of_intoQbar (C.rootLift d) (C.rootLift_spec d).1 _


/-- **The synchronized replica of a cyclic datum** (Section 42, the replica of a cyclic
datum): some replica frame with a cyclic datum has the properties of `replicaAtRoots_spec`. -/
theorem exists_replica (C : FramedCyclicPresentation D period) (d : ℕ) (hd : 0 < d) :
    ∃ (P' : Presentation (q ^ d) (q ^ d)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period),
      D'.ConjugationRoots ∧
      (∀ x y, P'.field.complexEmbedding (D'.presentation.block x y) =
        ∏ i, P.field.complexEmbedding (D.presentation.block (digits q d x i) (digits q d y i))) ∧
      (∀ x y, C'.field.complexEmbedding
          (((D'.presentation.coefficientExtend C'.embed.toRingHom).edgeScaled C'.root⁻¹).block x y) =
        ∏ i, C.field.complexEmbedding
          (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
            (digits q d x i) (digits q d y i))) ∧
      (∀ μ, ∃ ν, D.residuePalette.left_grade ν = D'.residuePalette.left_grade μ ∧
        ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
          ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
      (∀ ν, ∃ μ, D'.residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
        ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
          ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
      (∀ μ, ∃ ν, D.residuePalette.right_grade ν = D'.residuePalette.right_grade μ ∧
        ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
          ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
      (∀ ν, ∃ μ, D'.residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
        ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
          ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
      C'.tagPeriod = C.tagPeriod ∧
      D'.leftFramedOrder = D.leftFramedOrder ∧ D'.rightFramedOrder = D.rightFramedOrder ∧
      (IsEvenDatum D period → IsEvenDatum D' period) ∧
      (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      (∀ f ∈ C.leftNeutralTables, ∃ f' ∈ C'.leftNeutralTables, ∀ p,
        C'.field.complexEmbedding (f' p) =
          ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) ∧
      (∀ f' ∈ C'.leftNeutralTables, ∃ f ∈ C.leftNeutralTables, ∀ p,
        C'.field.complexEmbedding (f' p) =
          ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) :=
  ⟨_, _, D.replica d (C.rootCoefficients d), C.replicaAtRoots d, C.replicaAtRoots_spec d hd⟩

end SymPlGH.TwoSorted.FramedCyclicPresentation
