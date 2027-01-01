module

public import SymPlGH.Paper.Section14PrintedFullInvertedStrings
public import SymPlGH.Paper.Section14StepsSquareRangeChord

/-!
# Lemma 14.28 (Step II: an induced passage, inverted), at every wire `D_c`

Lemma 14.28 as printed, at an even datum of finite type, with no hypothesis beyond the datum: the
chord test on the columns comes from finitely many lines at two right terminals
(`chordCols_of_finite`). A wire `D_c` of the family is `D` passed by the left colour through `c⁻¹`
and by the right colour through `R^D`, for every `c ∈ 𝒱` of the left colour. So the passage of
`𝒜_L` through `D_c` is the restriction of `T^D` formed with `c⁻¹`, and the passage of `𝒜_R`
through `D_c`, the same for every `c`, is the restriction of `T^D` formed with `R^D`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsInvertedDatum

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.LabelWiresSlides SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsSquareClassWire SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsInverted
  SymPlGH.Paper.StepsInvertedPrinted
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **Lemma 14.28 (Step II: an induced passage, inverted)**, at an even datum of finite type:

* for every passage `c` of `D` through a colour wire in `𝒱`, the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is
  the inverse of `T^D` formed with `c⁻¹`;
* for `𝒜_L` and every wire `D_c` (`c ∈ 𝒱` of the left colour): the passage of `D_c` through `𝒜_L` is the
  compression `S` of `ĉ`, it is invertible, and its inverse, the passage of `𝒜_L` through `D_c`, is the restriction
  of `T^D` formed with `c⁻¹`;
* for `𝒜_R`: the right colour passes every wire `D_c` by the same `R^D`, so the passage of `𝒜_R` through `D_c`
  does not depend on `c`; the passage of `D_c` through `𝒜_R` is the compression `S` of the induced passage of `(R^D)^*`, it is invertible, and its
  inverse, the passage of `𝒜_R` through `D_c`, is the restriction of `T^D` formed with `R^D`;
* for each of `𝒜_L`, `𝒜_R`, maps between strings of factors and of wires `D_c` that commute with the passages of
  the colour commute with those of the algebra. -/
theorem lemma_14_28_every_wire {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (W : FramedWire D ι) (c : Matrix (ι × Cl) (Cl × ι) ℂ),
      IsClassPassage D V W c →
        invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * invertedMap c = 1) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D lc) A ∧
      let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
      (∀ c, IsClassPassage D V (controlWire D lc) c →
        let S := dispCompress (inducedPass (passageBlock c)) ι
        invertedMap c * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 → Restricts ι cᴴ P)) ∧
      StringMaps ι) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D rc) A ∧
        let ι := dispBasis (StepsDecompositions.DisplacementWire.one A)
        let S := dispCompress (inducedPass (passageBlock (RDmat D Q)ᴴ)) ι
        IsClassPassage D V (controlWire D rc) (RDmat D Q)ᴴ ∧
        invertedMap (RDmat D Q)ᴴ * ((1 : Matrix Cl Cl ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Cl Cl ℂ)) * S ∧
        (∃ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 ∧ P * S = 1) ∧
        (∀ P : Matrix (Cl × Fin r) (Fin r × Cl) ℂ, S * P = 1 → Restricts ι (RDmat D Q) P) ∧
        StringMaps ι) := by
  have wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
  have chordC : ChordCols (blockMatrix D) Q.clL :=
    chordCols_of_finite D Q had (period := period) (by omega)
      (fun x y => by
        change emb (D.presentation.block x y) ^ period = 1
        rw [← map_pow, torsion, map_one])
      leftDivides rightDivides (finiteType 2 _)
  obtain ⟨h1, h2, ⟨r, d, nz, A, hA, hcr, hcomp, hex, hrestr, hs⟩⟩ :=
    lemma_14_28_printed D even leftDivides rightDivides positive torsion had lc rc finiteType Q chordC
  exact ⟨h1, h2, ⟨r, d, nz, A, hA, hcr, hcomp, hex, hrestr, hs⟩⟩

end SymPlGH.Paper.StepsInvertedDatum
