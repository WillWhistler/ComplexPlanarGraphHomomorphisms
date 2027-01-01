module

public import SymPlGH.Paper.Section14LabelWiresDisplacement
public import SymPlGH.Paper.Section14LabelWiresCarried

/-!
# Lemma 14.24 (label wires and their passages)

At an even datum of finite type (`finiteType`: finitely many lines at every boundary), with the colour wires of the
two sides given by their encoder controls:

* there are square classes `Q` of the right side (Lemma 14.12), with the chord tests on rows and columns; the wire
  `𝔻` of the square classes has finitely many realisable passages `c ∈ 𝒱` through the colour wire of the left side,
  among them the `c_u` for every odd `u`;
* **(a)** for every `c ∈ 𝒱` the wire `𝔻_c` passes each factor by a realisable passage: the range of the squares
  `W^{(a)}` by `τ^{(a)}`, which does not depend on `c`, with `τ^{(a)}(e_J ⊗ e^{(-1)}_J) = e^{(-1)}_J ⊗ e_J`; a
  displacement wire of the left side by the compression of `ĉ`; one of the right side by the compression of the
  passage induced by `c' = (R^𝔻)^*`, which does not depend on `c`; a dual factor by the transposed arrays and a
  string by the composite;
* **(b)** for label wires `A`, `B` (realisable copying tensors and vectors `𝟙`), a realisable passage `S` of `A` through `B` between label
  wires and realisable passages `f`, `g` of `A` and `B` through a wire `X`, there is exactly one map `S^X` with
  `F_{BA} (S ⊗ 1) = (1 ⊗ S^X) F_{AB}`; it is a realisable passage between label wires, and `S ↦ S^X` is injective;
* **(c)** for a factor `X` and `c ∈ 𝒱` the passage `c^X` that (b) gives lies in `𝒱`; `c ↦ c^X` is a permutation of
  `𝒱`; it sends `c_a` to `c_{a-2}` for `X = W^{(a)}` (and the dual sends `c_{a-2}` to `c_a`, the inverse
  permutation), and it is the identity for a displacement wire of either side and for its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWires

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough SymPlGH.Paper.LabelWiresSlides
  SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannelWire
  SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsChannel
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **Lemma 14.24 (label wires and their passages).** -/
theorem label_wires {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite) :
    ∃ (m : ℕ) (Q : SquareClasses (blockMatrix D) (Fin m)),
      Q.HalfOrders (period / 2) ∧ ChordRows (blockMatrix D) Q.clR ∧ ChordCols (blockMatrix D) Q.clL ∧
      let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
      let pp : 0 < period := lt_of_lt_of_le Nat.two_pos wide
      let V := classWire D wide leftDivides rightDivides positive torsion had Q
      -- the passages `𝒱` of the wire of the square classes through the left colour wire
      {c | IsClassPassage D V (controlWire D lc) c}.Finite ∧
      (∀ u : ℤ, Odd u → IsClassPassage D V (controlWire D lc) (Q.cuMat u)) ∧
      -- (a) the range of the squares
      (∀ a : ℤ, Odd a →
        RealisablePassageC V.toCharged (squareWire D positive lc Q) (squareTau D Q a) ∧
        ((squareTau D Q a)ᴴ * squareTau D Q a = 1 ∧ squareTau D Q a * (squareTau D Q a)ᴴ = 1) ∧
        (∀ J, squareTau D Q a *ᵥ SymPlGH.Evaluation.Frames.tensorVec (Pi.single J 1) (Pi.single J 1) =
          SymPlGH.Evaluation.Frames.tensorVec (Pi.single J 1) (Pi.single J 1)) ∧
        CheckerboardBlockProjections (squareTau D Q a)) ∧
      -- (a) dual factors and strings
      (∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (Wx : FramedWire D X)
          (Wy : FramedWire D Y) (f : Matrix (X × Fin m) (Fin m × X) ℂ) (g : Matrix (Y × Fin m) (Fin m × Y) ℂ),
        RealisablePassage V Wx f → CheckerboardBlockProjections f → RealisablePassage V Wy g →
        CheckerboardBlockProjections g →
        RealisablePassage V Wx.dual (mateMat f) ∧ CheckerboardBlockProjections (mateMat f) ∧
        RealisablePassage V (Wx.prodWire Wy) (StepsClassStrings.compositePass f g) ∧
        CheckerboardBlockProjections (StepsClassStrings.compositePass f g)) ∧
      -- (a), (c) the displacement wires of the left side
      (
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
              (mateMat (StepsFromRight.passM M)) c T → T = c) ∧
      -- (a), (c) the displacement wires of the right side
      (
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
                T = c) ∧
      -- (b) a passage carried through a wire
      (∀ (A B X : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
          [Nonempty A] [Nonempty B] [Nonempty X] (Va : FramedWire D A) (Vb : FramedWire D B),
        coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
          (orderedProductChart Va.chart Va.chart) →
        coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
          (orderedProductChart Vb.chart Vb.chart) →
        Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word
          emptyPacketChart Va.chart →
        Matrix.of (fun (_ : B) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word
          emptyPacketChart Vb.chart →
        ∀ (S : Matrix (B × A) (A × B) ℂ), RealisablePassage Va Vb S → IsLabelPassage S →
        ∀ (f : Matrix (X × A) (A × X) ℂ) (g : Matrix (X × B) (B × X) ℂ),
          CheckerboardBlockProjections f → CheckerboardBlockProjections g →
          ((∃ Wx : FramedWire D X, RealisablePassage Va Wx f ∧ RealisablePassage Vb Wx g) ∨
            (∃ Wx : ChargedWire D X, RealisablePassageC Va.toCharged Wx f ∧ RealisablePassageC Vb.toCharged Wx g)) →
          (∃! T, Slide f g S T) ∧ Slide f g S (carriedPassage f g S) ∧ IsLabelPassage (carriedPassage f g S) ∧
            RealisablePassage Va Vb (carriedPassage f g S) ∧
            ∀ {S' T : Matrix (B × A) (A × B) ℂ}, Slide f g S T → Slide f g S' T → S = S') ∧
      -- (c) the range of the squares and its dual
      ∀ a : ℤ, Odd a →
      let τ := squareTau D Q a
      let g := passL D pp Q a
      let σ := fun c => carriedPassage τ g c
      (∀ c, IsClassPassage D V (controlWire D lc) c →
        IsClassPassage D V (controlWire D lc) (σ c) ∧ Slide τ g c (σ c) ∧ ∀ T, Slide τ g c T → T = σ c) ∧
      Set.BijOn σ {c | IsClassPassage D V (controlWire D lc) c} {c | IsClassPassage D V (controlWire D lc) c} ∧
      σ (Q.cuMat a) = Q.cuMat (a - 2) ∧
      (∀ c, IsClassPassage D V (controlWire D lc) c → ∃ T, IsClassPassage D V (controlWire D lc) T ∧ σ T = c ∧
        Slide (mateMat τ) (mateMat g) c T ∧ ∀ T', Slide (mateMat τ) (mateMat g) c T' → T' = T) ∧
      Slide (mateMat τ) (mateMat g) (Q.cuMat (a - 2)) (Q.cuMat a) := by
  have hw := StepsSystemDatum.two_le_period_even even leftDivides rightDivides
  have pp : 0 < period := by omega
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨m, Q, half, -⟩ := squareRange_wire_of_finite D positive hw.1 hw.2 pp dvd_rfl leftDivides rightDivides
    torsion torsion had lc rc (fun side => finiteType _ _)
  have : Nonempty (Fin m) := ⟨Q.clR ⟨0, positive⟩⟩
  have chordR := chordRows_of_finite D Q had pp roots leftDivides rightDivides (finiteType _ _)
  have chordC := chordCols_of_finite D Q had pp roots leftDivides rightDivides (finiteType _ _)
  refine ⟨m, Q, half, chordR, chordC, ?_⟩
  intro wide pp' V
  obtain ⟨k, hk⟩ := even.entryPower
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact StepsSystemDatum.odd_coprime_pow he
  have selfW := StepsClassChannelDatum.classWire_dualWord D wide leftDivides rightDivides positive torsion had Q
  have selfC := StepsClassChannelDatum.classWire_dualChart D wide leftDivides rightDivides positive torsion had Q
  refine ⟨StepsClassPassagesFinite.classPassages_finite V (controlWire D lc) (finiteType _ _),
    fun u hu => (labelWire_left D wide leftDivides rightDivides positive torsion had Q pp dvd_rfl torsion lc rc chordR
      (cop u hu)).2, fun a ha => ?_, ?_, LabelWiresDisplacement.displacement_left D even leftDivides rightDivides
      positive torsion had lc finiteType Q, LabelWiresDisplacement.displacement_right D even leftDivides rightDivides
      positive torsion had lc rc finiteType Q chordC, ?_, fun a ha => LabelWiresSquaresAt.squares_permutation D even
      leftDivides rightDivides positive torsion had lc rc finiteType Q chordR chordC a ha⟩
  · have ha2 : Odd (a - 2) := by obtain ⟨j, hj⟩ := ha; exact ⟨j - 1, by omega⟩
    have spec := squareTau_spec D wide leftDivides rightDivides positive torsion had Q lc rc chordR chordC a
      (cop a ha) (cop _ ha2) (finiteType _ _)
    exact ⟨spec.2.2.2, spec.2.1, spec.2.2.1, squareTau_blocks D wide leftDivides rightDivides positive torsion had Q lc
      rc chordR chordC a (cop a ha) (cop _ ha2) (finiteType _ _)⟩
  · intro X Y _ _ _ _ Wx Wy f g hf bf hg bg
    exact ⟨StepsClassStrings.realisablePassage_dualFactor selfW selfC hf, StepsClassStrings.mateMat_blocks bf,
      StepsClassStrings.realisablePassage_composite hf hg, StepsClassStrings.compositePass_blocks bf bg⟩
  · intro A B X _ _ _ _ _ _ _ _ _ Va Vb cA cB oA oB S hS lS f g bf bg hX
    rcases hX with ⟨Wx, hf, hg⟩ | ⟨Wx, hf, hg⟩
    · exact LabelWiresCarried.carried_through D pp torsion finiteType Va Vb Wx cA cB oA oB hf hg hS bf bg lS
    · exact LabelWiresCarried.carried_throughC D pp torsion lc.conjugate lc.compatible finiteType Va Vb Wx cA cB oA oB
        hf hg hS bf bg lS

end SymPlGH.Paper.LabelWires
