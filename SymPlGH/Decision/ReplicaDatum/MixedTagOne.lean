module

public import SymPlGH.Decision.ReplicaDatum.MixedFrame
public import SymPlGH.Problem.RouteSDyadicEntrance

/-!
# The word of tag one at the mixed replica

Section 44 (the replica and the linear test of Theorem 41.3 are used, with the support pair of Lemma 15.5 at
the replica) and Section 42, the replica of a cyclic datum (a product field is nonzero exactly when its
original is, as seen on constant tuples, so the same branch applies). The word of tag one
of the odd cyclic evaluators (`HasLocalTagOneWord`) passes to the mixed replica `D.replicaBy ψ` through any digit maps
`ψ`: the word relabelled by replica labels of the same grades has the replica of its table, and the replica of a
nonzero table is nonzero.

* `repTableBy_ne_zero`: at the replica colour all of whose digits equal a colour where the table is nonzero, the
  replica is a product of nonzero digit images.
* `gradedProductTable_map_of_repBy`: products of relabelled words are replicated products.
* `FramedProductData.hasLocalTagOneWord_replicaBy`: a nonzero word of tag one passes to the mixed replica. The
  synchronized replica `D.replica d φ` is the mixed replica at the constant digit map `φ`, so this is also the passage
  to the synchronized replica (`FramedProductData.hasLocalTagOneWord_replica`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted
open scoped BigOperators

variable {d : ℕ}

/-- **The replica of a nonzero table through digit maps is nonzero**: at the replica colour all of whose digits
equal a colour where the table is nonzero, it is a product of nonzero digit images. -/
theorem repTableBy_ne_zero {K K' : Type*} [Field K] [Field K'] (ψ : Fin d → K →*₀ K') {q : ℕ} {f : Fin q → K}
    (hf : f ≠ 0) : repTableBy ψ f ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hf
  intro zero
  have h := congrFun zero ((digits q d).symm fun _ => a)
  rw [repTableBy_apply] at h
  simp only [Equiv.apply_symm_apply, Pi.zero_apply] at h
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (map_ne_zero (ψ i)).mpr ha) h

/-- **Products of relabelled words are replicated products** through digit maps (the forward direction of
`gradedProductTable_of_repBy`). -/
theorem gradedProductTable_map_of_repBy {K K' : Type*} [Field K] [Field K'] (ψ : Fin d → K →*₀ K') {q : ℕ}
    {fields : List (Fin q → K)} {fields' : List (Fin (q ^ d) → K')}
    (τ : Fin fields.length → Fin fields'.length) (h : ∀ ν, fields'.get (τ ν) = repTableBy ψ (fields.get ν))
    (word : List (Fin fields.length)) :
    gradedProductTable fields' (word.map τ) = repTableBy ψ (gradedProductTable fields word) := by
  induction word with
  | nil =>
    funext x
    simp [gradedProductTable, repTableBy]
  | cons ν rest ih =>
    change fields'.get (τ ν) * gradedProductTable fields' (rest.map τ) =
      repTableBy ψ (fields.get ν * gradedProductTable fields rest)
    rw [ih, h, ← repTableBy_mul]

end SymPlGH.Decision.ReplicaDatum

namespace SymPlGH.TwoSorted.FramedProductData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R) {d : ℕ}
  {F : ExactFieldPresentation} (ψ : Fin d → P.field.K →*₀ F.K) (period : ℕ)

/-- The mixed replica keeps the left grades of the local palette. -/
theorem replicaBy_localLeftGrade (ν : Fin D.presentation.leftFields.length) :
    (FramedCyclicPresentation.localPalette (D.replicaBy ψ) period).left_grade (D.replicaByLeftLabel ψ ν) =
      (FramedCyclicPresentation.localPalette D period).left_grade ν := by
  change (D.replicaBy ψ).residuePalette.left_grade (D.replicaByLeftLabel ψ ν) % _ =
    D.residuePalette.left_grade ν % _
  rw [(D.replicaByLeftLabel_spec ψ ν).1]
  rfl

/-- The mixed replica keeps the right grades of the local palette. -/
theorem replicaBy_localRightGrade (ν : Fin D.presentation.rightFields.length) :
    (FramedCyclicPresentation.localPalette (D.replicaBy ψ) period).right_grade (D.replicaByRightLabel ψ ν) =
      (FramedCyclicPresentation.localPalette D period).right_grade ν := by
  change (D.replicaBy ψ).residuePalette.right_grade (D.replicaByRightLabel ψ ν) % _ =
    D.residuePalette.right_grade ν % _
  rw [(D.replicaByRightLabel_spec ψ ν).1]
  rfl

/-- **A word of tag one passes to the mixed replica** (Section 44: the support pair of Lemma 15.5 is taken at the
replica, and the same branch applies): a nonzero word of actual marks of grade one on a shore,
relabelled by mixed replica labels of the same grades, is a nonzero word of grade one of the mixed replica. -/
theorem hasLocalTagOneWord_replicaBy
    (h : HasLocalTagOneWord (FramedCyclicPresentation.localPalette D period)) :
    HasLocalTagOneWord (FramedCyclicPresentation.localPalette (D.replicaBy ψ) period) := by
  rcases h with ⟨word, grade, live⟩ | ⟨word, grade, live⟩
  · refine Or.inl ⟨word.map (D.replicaByLeftLabel ψ), ?_, ?_⟩
    · rw [List.map_map]
      have hg : (FramedCyclicPresentation.localPalette (D.replicaBy ψ) period).left_grade ∘
          D.replicaByLeftLabel ψ = (FramedCyclicPresentation.localPalette D period).left_grade :=
        funext (D.replicaBy_localLeftGrade ψ period)
      rw [hg]
      exact grade
    · intro zero
      exact repTableBy_ne_zero ψ live ((gradedProductTable_map_of_repBy ψ (D.replicaByLeftLabel ψ)
        (fun ν => (D.replicaByLeftLabel_spec ψ ν).2) word).symm.trans zero)
  · refine Or.inr ⟨word.map (D.replicaByRightLabel ψ), ?_, ?_⟩
    · rw [List.map_map]
      have hg : (FramedCyclicPresentation.localPalette (D.replicaBy ψ) period).right_grade ∘
          D.replicaByRightLabel ψ = (FramedCyclicPresentation.localPalette D period).right_grade :=
        funext (D.replicaBy_localRightGrade ψ period)
      rw [hg]
      exact grade
    · intro zero
      exact repTableBy_ne_zero ψ live ((gradedProductTable_map_of_repBy ψ (D.replicaByRightLabel ψ)
        (fun ν => (D.replicaByRightLabel_spec ψ ν).2) word).symm.trans zero)

end SymPlGH.TwoSorted.FramedProductData
