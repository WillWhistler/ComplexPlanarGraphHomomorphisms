module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.FinePaletteLift
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal

/-!
# The matrices of the left shore with the exact transfer of their fine palette

Lemmas 15.16 and 15.8 (the fine palette of a support pair, all of whose placed
operators are original ones up to nonzero scalars, every scalar of its field read in the original field),
Section 15 and Lemma 15.16 (the matrices of the left shore).

* `fineToLocal_of_read`: a fine palette whose scalars are read in the local field and whose placed operators are local
  ones up to nonzero local scalars, the port currents reduced, has the exact transfer of its bank (`FineToLocal`).
* `LocalToFine`, `localToFine_of_labels`: the exact transfer of the local bank to the bank of a fine palette, the fine
  port currents reduced; a fine palette carrying the original marks (`SupportFinePalette.MarkLabels`) has it.
* `OddSupportPair.exists_fineFamilyRL_transfer_of_cyclic`: the fine palette of a support pair carrying the original
  marks, with the source vector of the seed, the fine family with `R_L` at the flat field, and the exact transfers of
  the banks in both directions.
* `OddSupportPair.exists_shoreMatrices_transfer`, `OddSupportPair.exists_shoreMatrices_transfer₂`: matrices of the left
  shore whose fine palette has the exact transfer of its bank to the local palette, so that the members of the fine
  palette (the wire of `D_L` at the fine chart among them) are members of the local palette, and in the second form
  also the exact transfer of the local bank to the fine one: the two banks agree at every boundary, the currents
  reduced.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **The exact transfer of the bank of a fine palette from the readings of its scalars and operators**
(Section 15): every scalar of the fine field is a scalar of the local field, and every placed operator of the fine
palette is a placed operator of the local palette up to a nonzero local scalar, the port currents reduced. -/
theorem fineToLocal_of_read {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
    (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
    (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder)
    (fieldT : ∀ s : X.presentation.field.K, ∃ s' : D.presentation.field.K,
      X.presentation.field.complexEmbedding s = D.presentation.field.complexEmbedding s')
    (opT : ∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → X.palette.PortCurrent)
      (p' : Fin b → X.palette.PortCurrent) (G : MarkedRectangularOperator X.palette u v p p'),
      ∃ (G₀ : MarkedRectangularOperator (FramedCyclicPresentation.localPalette D period) u v
          (fun i => (ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder) (p i).1,
            ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) (p i).2))
          (fun i => (ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder) (p' i).1,
            ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) (p' i).2)))
        (s : D.presentation.field.K), s ≠ 0 ∧ ∀ y x,
        X.presentation.field.complexEmbedding (G.table y x) =
          D.presentation.field.complexEmbedding (s * G₀.table y x)) :
    FineToLocal D period X hl hr := by
  intro a b Y Z _ _ u v p p' J K T h
  obtain ⟨G, s, live, read⟩ := h
  obtain ⟨G₀, s₀, live₀, hG⟩ := opT u v p p' G
  obtain ⟨s', hs'⟩ := fieldT s
  have e₀ : D.presentation.field.complexEmbedding s₀ ≠ 0 := (map_ne_zero _).mpr live₀
  have e : X.presentation.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have live' : s' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact e hs'
  refine ⟨G₀, s' / s₀, div_ne_zero live' live₀, ?_⟩
  ext y x
  have hr' := congrFun (congrFun read y) x
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hr' ⊢
  rw [hG, map_mul, hs'] at hr'
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff e₀, mul_comm]
  exact hr'

variable (D period) in
/-- **The exact transfer of the local bank to the bank of a fine palette**: a member of the local bank at the
reductions of fine port currents is a member of the fine bank at those currents, with the same charts. With
`FineToLocal` the two banks agree at every boundary. -/
def LocalToFine {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
    (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
    (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder) : Prop :=
  ∀ {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ}
    {T : Matrix Z Y ℂ},
    T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v
      (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))
      (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) J K →
    T ∈ X.palette.currentCodeMapBank u v p p' J K

/-- **The exact transfer of the local bank to a fine palette carrying the original marks** (Lemma 15.16): every original
operator at the reduced currents is a fine operator at the prescribed currents with the same table. -/
theorem localToFine_of_labels {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
    (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
    (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder)
    (labels : X.MarkLabels (FramedCyclicPresentation.localPalette D period) hl hr) :
    LocalToFine D period X hl hr :=
  fun h => labels.bank_subset h

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The fine family at a support pair of a cyclic datum with the exact transfers of the banks**
(Lemmas 15.16 and 15.8, Section 15): the fine palette carrying the original marks, with the source
vector of the seed, the
exact transfers of its bank to the local palette and of the local bank to it, and the fine family with `R_L` at the
flat field. -/
theorem OddSupportPair.exists_fineFamilyRL_transfer_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport,
      (∃ w₀ : Fin q → ℂ, w₀ ≠ 0 ∧ (∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
        (∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
        (∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)) ∧
        ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) =
          κL * (core D.presentation *ᵥ w₀) j) ∧
      (∃ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder)
        (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder),
        Record.FineToLocal D period X hl hr ∧ Record.LocalToFine D period X hl hr) ∧
      ∃ F : NativeNeutralProbeFamily X.palette (FineProbeLabel pair.rightSupport pair.leftSupport),
      F.shore = id ∧
      F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport)
          pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _) ∧
      F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card) × pair.leftSupport)
          pair.leftSupport ℂ).submatrix charts.left.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle charts.right charts.left).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i x j, star (F.chart i x j) = F.chart i x j) ∧
      (F.exchange false false).exchange = restrictProbePassage charts.rightForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing
          fun s : pair.rightSupport => X.presentation.field.complexEmbedding
            (X.fieldR (charts.right.column.symm (charts.right.referenceClass, s)))))) ∧
      (F.exchange true true).exchange = restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing
          fun t : pair.leftSupport => X.presentation.field.complexEmbedding
            (X.fieldL (charts.left.column.symm (charts.left.referenceClass, t)))))) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  obtain ⟨X, seed, -, fieldT, hl, hr, opT, ⟨labels⟩⟩ := pair.exists_supportFinePalette_marks period
    C.entryPositive (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word) conj keep roots C.tagPeriod C.two_le
    ((Nat.gcd_dvd_right _ _).trans C.entryDivides) ((Nat.gcd_dvd_right _ _).trans C.entryDivides)
    C.leftRoots C.rightRoots
  exact ⟨X, seed, ⟨hl, hr, Record.fineToLocal_of_read X hl hr fieldT opT,
    Record.localToFine_of_labels X hl hr labels⟩,
    X.exists_fineFamilyRL charts.right charts.rightForm charts.left charts.leftForm⟩

/-- **The matrices of the left shore whose fine bank agrees with the local bank** (Section 15, Lemma 15.16,
Theorems 15.9 and 15.11 and Corollary 15.10): at every support pair of a cyclic datum with finite raw type there are
matrices of the left shore whose fine palette has the exact transfer of its bank to the local palette and of the local
bank to it, the currents reduced. -/
theorem OddSupportPair.exists_shoreMatrices_transfer₂ (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ M : pair.ShoreMatrices C finite charts,
      ∃ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder)
        (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder),
        Record.FineToLocal D period M.X hl hr ∧ Record.LocalToFine D period M.X hl hr := by
  -- the palette with the transfers of the banks, the seed source and the fine family
  obtain ⟨X, ⟨w₀, hw₀, hS₀, hT₀, ⟨κ, hκ, field⟩, κL, hκL, fieldL⟩, ⟨hl, hr, xfer, back⟩, Ff, fsh, fchL, fchR, -, -,
    frt, -, -, frl, frr⟩ := pair.exists_fineFamilyRL_transfer_of_cyclic C finite charts conj keep roots
  obtain ⟨M, hM⟩ := pair.exists_shoreMatrices_of_family C finite charts conj keep roots X w₀ hw₀ hS₀ hT₀ κ hκ
    field Ff fsh fchL fchR frl κL hκL fieldL frr frt
  subst hM
  exact ⟨M, hl, hr, xfer, back⟩

end SymPlGH.Evaluation.Odd
