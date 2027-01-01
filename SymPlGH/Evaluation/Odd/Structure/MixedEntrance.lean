module

public import SymPlGH.Evaluation.Odd.Structure.TwoMaskPalette
public import SymPlGH.Evaluation.Odd.Structure.MixedBraid
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts

/-!
# The mixed half-braid at a support pair of a cyclic datum (Section 15)

Theorem 15.11: the mixed half-braids
`(I_X ⊗ C)(c^L_X ⊗ I)(I ⊗ c^R_X) = (c^R_X ⊗ I)(I ⊗ c^L_X)(C ⊗ I_X)` for every charge object `X`,
`C` the literal exchange, with `ξ := w` supported on `S` and `U w` supported on `T`.

The gadgets are read at `raisedTwoMaskPalette` of the two actual masks of Lemma 15.8; the
source vector is the field of the support pair (`OddSupportPair.exists_sourceSupport`) and the
class refinement is Corollary 15.10 (`OddSupportPair.classRefinement`).

* `OddSupportPair.mixedBraids` (two moduli dividing a period `N`) and
  `OddSupportPair.mixedBraids_of_cyclic`: for the two charts of `DoubleHadamardCharts`, the
  literal exchange of the two codes satisfies the half-braid with the charged passages of the two
  codes at every grade `n` of the right code and `(N − 1) n` of the left code, through the right
  carrier and through the left carrier (`N` the entry period).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The neutral mask of the left selected unary of a support pair. -/
def OddSupportPair.leftMaskTable (pair : OddSupportPair R) (j : Fin q) : P.field.K :=
  if pair.left.gadget.tensor (fun _ => .inl j) = 0 then 0 else 1

/-- The left mask table reads as the indicator of the left support. -/
theorem OddSupportPair.leftMaskTable_read (pair : OddSupportPair R) (j : Fin q) :
    P.field.complexEmbedding (pair.leftMaskTable j) = if j ∈ pair.leftSupport then 1 else 0 := by
  have read := pair.left.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl j)
  change pair.left.swapShores.gadget.tensor (fun _ => Sum.inr j) = _ at read
  have mem : j ∈ pair.leftSupport ↔ pair.left.gadget.tensor (fun _ => Sum.inl j) ≠ 0 := by
    simp only [OddSupportPair.leftSupport, SelectedUnary.rightSupport, Finset.mem_filter,
      Finset.mem_univ, true_and, read]
    exact Iff.rfl
  by_cases zero : pair.left.gadget.tensor (fun _ => Sum.inl j) = 0
  · have out : j ∉ pair.leftSupport := fun h => mem.mp h zero
    simp [leftMaskTable, zero, out]
  · have inside : j ∈ pair.leftSupport := mem.mpr zero
    simp [leftMaskTable, zero, inside]

/-- The left mask is a placed neutral field (for Lemma 13.12). -/
theorem OddSupportPair.nonempty_leftMask (pair : OddSupportPair R)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => false)).Finite) :
    Nonempty (PlacedUnaryField R false 0 (pair.leftMaskTable ∘ leftUnaryIndex)) := by
  obtain ⟨placed⟩ := (pair.left.flatSupportResources_of_finiteRawType finite).mask
  have same : (fun x : SymPlGH.TwoSorted.UnmarkedUnary.Colour q q false =>
      if pair.left.gadget.tensor (fun _ => x.val) = 0 then 0 else 1) =
        pair.leftMaskTable ∘ leftUnaryIndex := by
    funext x
    rcases x with ⟨a | b, typed⟩
    · rfl
    · cases typed
  exact ⟨same ▸ placed⟩

set_option maxHeartbeats 1600000 in
/-- **(Section 15)** at a support pair whose palette has two moduli dividing a period `N` of the
interaction, with finite raw type: for the two charts of Corollary 15.10, the literal exchange of
the two outer codes satisfies the half-braid with the charged passages of `O_R` at the grade `n`
and of `O_L` at the grade `(N − 1) n`, through the right carrier and through the left carrier. -/
theorem OddSupportPair.mixedBraids (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (charts : DoubleHadamardCharts P pair.rightSupport pair.leftSupport) :
    let C := coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
      (X := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core P)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core P)ᵀ) Q_L
    (∀ n : ℕ, ProbeHalfBraid C (carrierPowerPassage P_R n) (carrierPowerPassage Q_R ((N - 1) * n))) ∧
      (∀ n : ℕ, ProbeHalfBraid C (carrierPowerPassage P_L n) (carrierPowerPassage Q_L ((N - 1) * n))) := by
  obtain ⟨placedR⟩ := pair.right.nonempty_rightMask
    (pair.right.flatSupportResources_of_finiteRawType (finite 1 _))
  obtain ⟨placedL⟩ := pair.nonempty_leftMask (finite 1 _)
  let B := raisedTwoMaskPalette pair.leftMaskTable pair.right.rightMaskTable placedL placedR N positive
    leftDivides rightDivides
  let P₂ := (twoMaskPalette pair.leftMaskTable pair.right.rightMaskTable placedL placedR).presentation
  have periodic (a b : Fin q) : P₂.block a b ^ B.leftOrder = 1 := torsion a b
  have embedTorsion (a b : Fin q) : P₂.field.complexEmbedding (P₂.block a b) ^ B.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteB {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays B word).Finite :=
    raisedTwoMask_finite _ _ _ _ _ _ _ _ (finite n word)
  have finiteBT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays B.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose B (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finiteB _)
  let rightPlaced := twoMaskRightPlacement pair.leftMaskTable pair.right.rightMaskTable placedL placedR
    N positive leftDivides rightDivides
  let leftPlaced := twoMaskLeftPlacement pair.leftMaskTable pair.right.rightMaskTable placedL placedR
    N positive leftDivides rightDivides
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := B) _ embedTorsion hadamard rfl _ rightPlaced _
    pair.right.rightSupport_nonempty (pair.right.rightMaskTable_read _) (finiteB _) (finiteB _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := B.transpose) _ (fun a b => embedTorsion b a)
    hadamard.transpose rfl _ leftPlaced _ pair.left.swapShores.rightSupport_nonempty
    pair.leftMaskTable_read (finiteBT _) (finiteBT _)
  let A : PlacedMaskedHadamardForm B P₂.field.complexEmbedding pair.rightSupport :=
    ⟨charts.right, charts.rightForm, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let Bf : PlacedMaskedHadamardForm B.transpose P₂.transpose.field.complexEmbedding pair.leftSupport :=
    ⟨charts.left, charts.leftForm, B₀.classMean, B₀.classSupport, B₀.charged⟩
  let M := twoMaskMirror pair.leftMaskTable pair.right.rightMaskTable placedL placedR N positive
    leftDivides rightDivides
  have edge (a b : Fin q) : P₂.field.complexEmbedding (P₂.block a b ^ (M.period - 1)) =
      star (P₂.field.complexEmbedding (P₂.block a b)) :=
    complexEmbedding_pow_pred P₂ positive torsion a b
  have left (m : Fin P₂.leftFields.length) (a : Fin q) :
      P₂.field.complexEmbedding (P₂.leftFields.get (M.leftLabel m) a) =
        star (P₂.field.complexEmbedding (P₂.leftFields.get m a)) := by
    have only : m = (⟨0, by decide⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst only
    change P.field.complexEmbedding (pair.leftMaskTable a) = star (P.field.complexEmbedding (pair.leftMaskTable a))
    rw [pair.leftMaskTable_read]
    split_ifs <;> simp
  have right (m : Fin P₂.rightFields.length) (b : Fin q) :
      P₂.field.complexEmbedding (P₂.rightFields.get (M.rightLabel m) b) =
        star (P₂.field.complexEmbedding (P₂.rightFields.get m b)) := by
    have only : m = (⟨0, by decide⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst only
    change P.field.complexEmbedding (pair.right.rightMaskTable b) =
      star (P.field.complexEmbedding (pair.right.rightMaskTable b))
    rw [pair.right.rightMaskTable_read]
    split_ifs <;> simp
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := B) rfl periodic _ rightPlaced _
    (pair.right.rightMaskTable_read _)
  obtain ⟨Q⟩ := G.nonempty_fineClassProjection charts.right charts.rightForm hadamard M edge left right
  obtain ⟨w, wLive, wRight, wLeft⟩ := pair.exists_sourceSupport hadamard
  have refine := (pair.classRefinement hadamard charts).2.2.1
  exact MixedBraid.mixed_cyclicBraids_of_source A Bf Q rfl periodic hadamard M edge left right finiteB
    w wLive wRight wLeft refine

variable {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **(Section 15) at a support pair of a cyclic datum**, at the entry period. -/
theorem OddSupportPair.mixedBraids_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    let X := coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
      (X := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    (∀ n : ℕ, ProbeHalfBraid X (carrierPowerPassage P_R n) (carrierPowerPassage Q_R ((period - 1) * n))) ∧
      (∀ n : ℕ, ProbeHalfBraid X (carrierPowerPassage P_L n)
        (carrierPowerPassage Q_L ((period - 1) * n))) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  exact pair.mixedBraids period C.entryPositive (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word) charts

end SymPlGH.Evaluation.Odd
