module

public import SymPlGH.Paper.Section14LabelWiresSquaresAt
public import SymPlGH.Paper.Section14StepsCrossingRight
public import SymPlGH.Paper.Section14StepsOwnPassageRealisable
public import SymPlGH.Paper.Section14StepsOtherPassageCompressed
public import SymPlGH.Paper.Section14StepsDisplacementWireClass
public import SymPlGH.Paper.Section14StepsDisplacementWiresStep4Right
public import SymPlGH.Paper.Section14StepsSideAlgebraConj
public import SymPlGH.Paper.Section14StepsOwnColour
public import SymPlGH.Paper.Section14StepsDisplacementType

/-!
# The displacement wires fix every passage of the square classes (Lemma 14.24 (a), (c))

At an even datum of finite type, for the algebra `𝒜` of a side and every displacement wire `𝕄 = W 𝒜` of it:

* (a) for `c ∈ 𝒱` the induced passage `ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}` carries a displacement wire of the
  left side into itself, and its compression `τ^𝕄_c` is a realisable passage of `𝔻_c` through `𝕄` whose entries are
  orthogonal projections with sum `1` in every row and column; for a displacement wire of the right side the same
  holds with the passage `c' = (R^𝔻)^*` of `𝔻` through the right colour wire in place of `c`, which does not depend on
  `c`;
* (c) the passage `c^𝕄` carried from `c` through `𝕄` is `c` itself and the only one, the left colour passing a
  displacement wire of the left side by its own passage and one of the right side by the passage formed with any two
  odd exponents (`displacement_left`, `displacement_right`); through the dual `𝕄^∨`, with the transposed arrays, the
  same holds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresDisplacement

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough SymPlGH.Paper.LabelWiresSlides
  SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannelWire
  SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsChannel
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The displacement wires of the left side fix every element of `𝒱`** (Lemma 14.24 (a), (c)). -/
theorem displacement_left {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    ∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D lc) A ∧ IsChannel D (controlWire D lc) A.E ∧
      ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D lc) M →
        ∀ proj : RealisableOnMatrices (controlWire D lc) (dispProj M),
        ∀ c, IsClassPassage D V (controlWire D lc) c →
          (∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) ∧
          RealisablePassage V (dispFrame (controlWire D lc) M proj)
            (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) ∧
          CheckerboardBlockProjections (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) ∧
          RealisablePassage (controlWire D lc) (dispFrame (controlWire D lc) M proj) (StepsFromRight.passM M) ∧
          CheckerboardBlockProjections (StepsFromRight.passM M) ∧
          Slide (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) (StepsFromRight.passM M) c c ∧
          (∀ T, Slide (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) (StepsFromRight.passM M) c T →
            T = c) ∧
          Slide (mateMat (dispCompress (inducedPass (passageBlock c)) (dispBasis M)))
            (mateMat (StepsFromRight.passM M)) c c ∧
          ∀ T, Slide (mateMat (dispCompress (inducedPass (passageBlock c)) (dispBasis M)))
            (mateMat (StepsFromRight.passM M)) c T → T = c := by
  intro wide V
  have pp : 0 < period := by omega
  obtain ⟨r, d, nz, A, ⟨E, hE, common, hsop, -⟩, least⟩ :=
    exists_sideAlgebraM D lc period pp torsion (finiteType _ _)
  have chA : IsChannel D (controlWire D lc) A.E := isChannel_sideE D lc (finiteType _ _) A hE hsop
  have hA : IsSideAlgebra D (controlWire D lc) A :=
    ⟨fun L _ _ G hG => least G (hG.toMatrix period pp torsion),
     StepsSideAlgebraConj.sideAlgebra_conj D lc A hE common hsop⟩
  refine ⟨r, d, nz, A, hA, chA, fun M hM proj c hc => ?_⟩
  have : Nonempty (Fin r) := ⟨0⟩
  have hG := (StepsDisplacementWireClass.isDisplacementWire_iff chA M).mp hM
  obtain ⟨mem, real, blocks⟩ := StepsClassChannelDatum.classPassage_through_displacementWire D wide leftDivides
    rightDivides positive torsion had Q lc hc (finiteType _ _) hA M proj hG (fun _ => rfl)
  have gReal := StepsOwnPassage.passM_realisable lc M proj
  have gBlocks := StepsOwnColour.passM_blocks M
  have sl : Slide (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) (StepsFromRight.passM M) c c :=
    StepsCrossingRightDisp.crossing_displacement_own M hc.copyLabels hc.copyColours mem
      (fun z x => StepsFromRight.passageBlock_passM M z x)
  have herm_f : ∀ a₁ a₂, (passageBlock (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) a₁ a₂)ᴴ =
      passageBlock (dispCompress (inducedPass (passageBlock c)) (dispBasis M)) a₁ a₂ :=
    fun a₁ a₂ => (blocks.hermitian a₁ a₂).eq
  have herm_g : ∀ b₁ b₂, (passageBlock (StepsFromRight.passM M) b₁ b₂)ᴴ = passageBlock (StepsFromRight.passM M) b₁ b₂ :=
    fun b₁ b₂ => (gBlocks.hermitian b₁ b₂).eq
  have slm := slide_mate sl hc.unitary.2 hc.unitary.1 herm_f herm_g
  exact ⟨mem, real, blocks, gReal, gBlocks, sl, fun T hT => carried_unique blocks gBlocks hT sl, slm,
    fun T hT => carried_unique (StepsClassStrings.mateMat_blocks blocks) (StepsClassStrings.mateMat_blocks gBlocks)
      hT slm⟩

/-- **The displacement wires of the right side fix every element of `𝒱`** (Lemma 14.24 (a), (c)): the wire of the
square classes passes a displacement wire `𝕅` of the right side by the compression of the passage induced by
`c' = (R^𝔻)^*`, which does not depend on `c`; the left colour passes it by the passage formed with any two odd
exponents `u, u'`; and every `c ∈ 𝒱` is carried through `𝕅` and through its dual into itself, and only into itself. -/
theorem displacement_right {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) (chordC : ChordCols (blockMatrix D) Q.clL) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    ∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      IsSideAlgebra D (controlWire D rc) A ∧ IsChannel D (controlWire D rc) A.E ∧
      ∀ N : DisplacementWire A, IsDisplacementWire D (controlWire D rc) N →
        ∀ proj : RealisableOnMatrices (controlWire D rc) (dispProj N),
        (∀ z x g, chat (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ) z x (basis N g) ∈
          Submodule.span ℂ (Set.range (basis N))) ∧
        RealisablePassage V (dispFrame (controlWire D rc) N proj)
          (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ)) (dispBasis N)) ∧
        CheckerboardBlockProjections
          (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ)) (dispBasis N)) ∧
        ∀ u u' : ℤ, Odd u → Odd u' →
          RealisablePassage (controlWire D lc) (dispFrame (controlWire D rc) N proj)
            (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u') ∧
          CheckerboardBlockProjections (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u') ∧
          ∀ c, IsClassPassage D V (controlWire D lc) c →
            Slide (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ)) (dispBasis N))
              (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u') c c ∧
            (∀ T, Slide (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ)) (dispBasis N))
              (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u') c T → T = c) ∧
            Slide (mateMat (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ))
              (dispBasis N))) (mateMat (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u')) c c ∧
            ∀ T, Slide (mateMat (dispCompress (inducedPass (passageBlock (StepsSquareClassWire.RDmat D Q)ᴴ))
              (dispBasis N))) (mateMat (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u')) c T →
              T = c := by
  intro wide V
  have pp : 0 < period := by omega
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  obtain ⟨k, hk⟩ := even.entryPower
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact StepsSystemDatum.odd_coprime_pow he
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have hadWT : ∀ e : ℤ, Odd e → (StepsRuns.pw (blockMatrix D)ᵀ e).IsHadamard := fun e he => by
    rw [StepsRuns.pw_transpose]; exact (StepsRuns.pw_isHadamard had pp roots e (cop e he)).transpose
  obtain ⟨r, d, nz, A, ⟨E, hE, common, hsop, -⟩, least⟩ :=
    exists_sideAlgebraM D rc period pp torsion (finiteType _ _)
  have chA : IsChannel D (controlWire D rc) A.E := isChannel_sideE D rc (finiteType _ _) A hE hsop
  have hA : IsSideAlgebra D (controlWire D rc) A :=
    ⟨fun L _ _ G hG => least G (hG.toMatrix period pp torsion),
     StepsSideAlgebraConj.sideAlgebra_conj D rc A hE common hsop⟩
  refine ⟨r, d, nz, A, hA, chA, fun N hN proj => ?_⟩
  have : Nonempty (Fin r) := ⟨0⟩
  have hG := (StepsDisplacementWireClass.isDisplacementWire_iff chA N).mp hN
  obtain ⟨mem, real, blocks⟩ := StepsClassChannelDatum.classPassage_through_rightDisplacementWire D wide leftDivides
    rightDivides positive torsion had Q lc rc chordC (finiteType _ _) (finiteType _ _) hA N proj hG (fun _ => rfl)
  have c'class := (StepsSquareClassWire.labelWire_right D wide leftDivides rightDivides positive torsion had Q lc rc
    chordC (finiteType _ _)).2.2.2.2.2.2
  have hones := StepsClassChannelDatum.classPassage_ones D c'class
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period pp torsion
  have selfW := StepsClassChannelDatum.classWire_dualWord D wide leftDivides rightDivides positive torsion had Q
  have selfC := StepsClassChannelDatum.classWire_dualChart D wide leftDivides rightDivides positive torsion had Q
  have copyV := classWire_copy D wide leftDivides rightDivides positive torsion had Q rc
  have copyL := controlWire_copy D lc
  refine ⟨mem, real, blocks, fun u u' hu hu' => ?_⟩
  have hS := hG.realisableOnMatrices period pp torsion
  have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop_right D pp torsion had positive lc rc pp
    dvd_rfl leftDivides rightDivides torsion (cop u hu) (cop u' hu') (hadWT u hu) (hadWT u' hu') N hS
  have hmem : ∀ yh y g, StepsOtherColour.kap (blockMatrix D)ᵀ u u' yh y (basis N g) ∈
      Submodule.span ℂ (Set.range (basis N)) := fun yh y g =>
    StepsOtherPassageChannel.kap_mem_of_normal N (hadWT u hu) (hadWT u' hu')
      (hK.finitePowerRays_psi period pp torsion (finiteType _ _)) (least _ hK) yh y g
  have gReal := StepsOtherPassageCompressed.compressionPass_realisable_right D positive lc rc pp pp dvd_rfl
    leftDivides rightDivides torsion torsion had (cop u hu) (cop u' hu') N proj
  have gBlocks : CheckerboardBlockProjections (StepsOtherPassageCompressed.compressionPass N (blockMatrix D)ᵀ u u') :=
    blocksOfArray (StepsOtherPassageCompressed.passageBlock_compressionPass N (blockMatrix D)ᵀ u u')
      (StepsWireSystem.passageArray_compression N (hadWT u hu) (hadWT u' hu') hmem)
  refine ⟨gReal, gBlocks, fun c hc => ?_⟩
  have fin := carriedFinite_of_realisable V (controlWire D lc) (dispFrame (controlWire D rc) N proj) copyV copyL
    (classWire_unit D wide leftDivides rightDivides positive torsion had Q rc) (controlWire_ones_neutral D lc) mirror edges left right real gReal
    hc.realisable (finiteType _ _)
  have sl := (StepsCrossingRight.crossing_right_leftDisplacement_kap N c'class.copyLabels hones mem (hadWT u hu)
    (hadWT u' hu') hmem gBlocks (StepsOtherPassageCompressed.passageBlock_compressionPass N (blockMatrix D)ᵀ u u')
    (label_of_class D hc) fin).2
  have herm_f := fun a₁ a₂ => (blocks.hermitian a₁ a₂).eq
  have herm_g := fun b₁ b₂ => (gBlocks.hermitian b₁ b₂).eq
  have slm := slide_mate sl hc.unitary.2 hc.unitary.1 herm_f herm_g
  exact ⟨sl, fun T hT => carried_unique blocks gBlocks hT sl, slm,
    fun T hT => carried_unique (StepsClassStrings.mateMat_blocks blocks) (StepsClassStrings.mateMat_blocks gBlocks)
      hT slm⟩

end SymPlGH.Paper.LabelWiresDisplacement
