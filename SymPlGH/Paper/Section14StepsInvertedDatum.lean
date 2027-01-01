module

public import SymPlGH.Paper.Section14LabelWiresDisplacement
public import SymPlGH.Paper.Section14StepsInvertedRestriction

/-!
# Lemma 14.28 at the datum: the passages of `𝒜_L` and `𝒜_R` through the wires `D_c`

At an even datum of finite type, with the algebras `𝒜_L`, `𝒜_R` of the two sides (each the displacement wire with
`W = 1` of its side, embedded in the matrices by `dispBasis`):

* for every `c ∈ 𝒱` the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed with `c⁻¹`; the
  compression of `ĉ` to `𝒜_L` (the passage of `D_c` through `𝒜_L`) is invertible, and its inverse, the passage of
  `𝒜_L` through `D_c`, is the restriction of `T^D` formed with `c⁻¹`;
* the same holds for `𝒜_R`, with the passage `c' = (R^D)^*` of `D` through the right colour wire, so that the passage
  of `𝒜_R` through `D_c` is the restriction of `T^D` formed with `R^D`;
* and a map from `D` to a wire, commuting with the passages of the colour, commutes with these passages and those of
  the algebra through the wire (the last assertion of Lemma 14.27, for the wires `D_c`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsInvertedDatum

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.LabelWiresSlides SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsSquareClassWire SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsInverted
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- The algebra of a side is a displacement wire (`W = 1`) whose orthogonal projection is realisable. -/
theorem algebra_projRealisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q} [Nonempty (Fin q)] {period : ℕ} (pp : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (chA : IsChannel D (controlWire D c) A.E) :
    ∃ _ : RealisableOnMatrices (controlWire D c) (dispProj (StepsDecompositions.DisplacementWire.one A)),
      IsDisplacementWire D (controlWire D c) (StepsDecompositions.DisplacementWire.one A) := by
  have e : (fun g => (StepsDecompositions.DisplacementWire.one A).W * A.E g) = A.E :=
    funext fun g => Matrix.one_mul _
  have hsop : RealisableOnMatrices (controlWire D c) (sop fun g => (StepsDecompositions.DisplacementWire.one A).W * A.E g) := by
    rw [e]; exact chA.realisableOnMatrices period pp torsion
  exact ⟨StepsDisplacementWiresProj.dispProj_of_sop D c _ hsop, StepsDisplacementWireClass.isDisplacementWire_one chA⟩

/-- **Lemma 14.28 (Step II: an induced passage, inverted)**, at an even datum of finite type. For the algebra `𝒜_L`
of the left side, with its embedding `ι_L = dispBasis 1` in the matrices of the left colour wire, and every passage
`c ∈ 𝒱` of `D` through the left colour wire:
the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed with `c⁻¹ = cᴴ`; the induced passage
carries `D ⊗ 𝒜_L` into `𝒜_L ⊗ D` with the compression `S` (the passage of `D_c` through `𝒜_L`); `S` is invertible;
every right inverse `P` of `S` (the passage of `𝒜_L` through `D_c`) is the restriction of `T^D` formed with `c⁻¹`;
and a map `f` from `D` to a wire `X` that commutes with the passages of the left colour commutes with `P` and with
the passage of `𝒜_L` through `X` restricted from `T^X`.
For the algebra `𝒜_R` of the right side the same holds with the passage `c' = (R^D)^*` of `D` through the right
colour wire: the passage of `𝒜_R` through `D_c` is the restriction of `T^D` formed with `R^D`. -/
theorem lemma_14_28 {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) (chordC : ChordCols (blockMatrix D) Q.clL) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D lc) A ∧
      ∀ c, IsClassPassage D V (controlWire D lc) c →
        let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
        let S := dispCompress (inducedPass (passageBlock c)) ι
        (invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * invertedMap c = 1) ∧
        invertedMap c * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 →
          bothLegs cᴴ * (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) = ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) * P) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 →
          ∀ (X : Type) [Fintype X] [DecidableEq X] (pass : Matrix (X × Fin q) (Fin q × X) ℂ) (f : Matrix X Cl ℂ),
            (∀ x' x, passageBlock pass x' x * f = f * passageBlock cᴴ x' x) →
          ∀ P' : Matrix (X × Fin r) (Fin r × X) ℂ,
            bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P' →
            P' * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * P)) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D rc) A ∧
        let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
        let S := dispCompress (inducedPass (passageBlock (RDmat D Q)ᴴ)) ι
        IsClassPassage D V (controlWire D rc) (RDmat D Q)ᴴ ∧
        (invertedMap (RDmat D Q)ᴴ * bothLegs (RDmat D Q) = 1 ∧ bothLegs (RDmat D Q) * invertedMap (RDmat D Q)ᴴ = 1) ∧
        invertedMap (RDmat D Q)ᴴ * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 →
          bothLegs (RDmat D Q) * (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) = ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) * P) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 →
          ∀ (X : Type) [Fintype X] [DecidableEq X] (pass : Matrix (X × Fin q) (Fin q × X) ℂ) (f : Matrix X Cl ℂ),
            (∀ x' x, passageBlock pass x' x * f = f * passageBlock (RDmat D Q) x' x) →
          ∀ P' : Matrix (X × Fin r) (Fin r × X) ℂ,
            bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P' →
            P' * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * P)) := by
  intro wide V
  have pp : 0 < period := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨r, d, nz, A, hA, chA, h⟩ := LabelWiresDisplacement.displacement_left D even leftDivides rightDivides
      positive torsion had lc finiteType Q
    obtain ⟨proj, hM⟩ := algebra_projRealisable D pp torsion lc chA
    refine ⟨r, d, nz, A, hA, fun c hc => ?_⟩
    have mem := (h _ hM proj c hc).1
    have : Nonempty (Fin r) := ⟨0⟩
    exact lemma_14_28_passage (label_of_class D hc) (dispBasis_iso _) (induced_preserves _ mem)
  · obtain ⟨r, d, nz, A, hA, chA, h⟩ := LabelWiresDisplacement.displacement_right D even leftDivides rightDivides
      positive torsion had lc rc finiteType Q chordC
    obtain ⟨proj, hM⟩ := algebra_projRealisable D pp torsion rc chA
    have c'class := (StepsSquareClassWire.labelWire_right D wide leftDivides rightDivides positive torsion had Q lc rc
      chordC (finiteType _ _)).2.2.2.2.2.2
    have mem := (h _ hM proj).1
    have : Nonempty (Fin r) := ⟨0⟩
    have main := lemma_14_28_passage (label_of_class D c'class) (dispBasis_iso _) (induced_preserves _ mem)
    rw [conjTranspose_conjTranspose] at main
    exact ⟨r, d, nz, A, hA, c'class, main⟩

end SymPlGH.Paper.StepsInvertedDatum
