module

public import SymPlGH.Paper.Section14WireSystemExists
public import SymPlGH.Even.Direct.Even.EvenRouteEntrance
public import SymPlGH.Decision.ReplicaDatum.Cyclic
public import SymPlGH.Paper.Section14FullDegreeFrame

/-!
# Lemmas 14.13 and 14.19 from finite type

Lemma 14.13 (`lemma_14_13`) and Lemma 14.19 (`holdsWeights_datum_step4`) are proved at a frame whose framed
orders divide the period, with the encoder controls of the two colours, the torsion of the entries, the Hadamard
law and the finiteness of the lines at the boundaries they use as arguments. Here they are stated with finite
type as the only hypothesis, as printed. The weighted Hadamard matrix `W` of an even datum of finite raw type is
put at its degrees modulo the period (`FullDegree.fullDegreeFrame`, Section 10: the weights of `W` at each degree
class modulo its period), and read in the replica of order one at roots (`FramedCyclicPresentation.replicaAtRoots`),
which has the same matrix (`blockMatrix_replicaAtRoots`), a conjugation and the square roots (Section 14, "The
number field"). There the route has its entrance (`exists_evenRouteEntrance`) and its bank shores carry the
encoder controls; the entries are roots of unity of the period, the block is a Hadamard matrix
(`local_isHadamard`), and finite raw type gives finitely many lines at every boundary
(`finite_markedRays_of_rawType`), all collected in `replicaAtRoots_inputs`.

* `CarriesWeights D period D'`: `D'` presents the weighted Hadamard matrix of `D` at the degrees modulo `period`.
* `carriesWeights_fullDegree`: the replica at roots of the frame at the full degrees does.
* `lemma_14_19_printed`, `lemma_14_13_printed`: Lemmas 14.19 and 14.13 at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemDatum

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.Decision.ReplicaDatum
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsSystemHolds
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsRuns
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The matrix of the replica of order one at roots is the matrix of the datum**, at the one digit of each
colour. -/
theorem blockMatrix_replicaAtRoots {period : ℕ} (C : FramedCyclicPresentation D period) (x y : Fin (q ^ 1)) :
    blockMatrix (D.replica 1 (C.rootCoefficients 1)) x y = blockMatrix D (digits q 1 x 0) (digits q 1 y 0) := by
  change (C.rootField 1).complexEmbedding ((D.replica 1 (C.rootCoefficients 1)).presentation.block x y) =
    P.field.complexEmbedding (D.presentation.block (digits q 1 x 0) (digits q 1 y 0))
  rw [D.replica_presentation_block 1 (C.rootCoefficients 1) x y, repBlock_apply, Fin.prod_univ_one]
  change (C.rootField 1).complexEmbedding (C.rootLift 1 (C.embed _)) = _
  rw [complexEmbedding_of_intoQbar _ (C.rootLift_spec 1).1, complexEmbedding_of_intoQbar _ C.preserve]
  rfl

/-- The data of the even datum at the replica of order one at roots: the period, the encoder controls of the
bank shores, the torsion, the Hadamard law and finitely many lines at every boundary. -/
theorem replicaAtRoots_inputs {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    0 < q ^ 1 ∧
    Nonempty (CheckerboardEncoderControl (D.replica 1 (C.rootCoefficients 1)).residuePalette false
      ⟨Sum.inl, Sum.inl_injective⟩ (D.replica 1 (C.rootCoefficients 1)).presentation.field.complexEmbedding) ∧
    Nonempty (CheckerboardEncoderControl (D.replica 1 (C.rootCoefficients 1)).residuePalette true
      (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1))
      (D.replica 1 (C.rootCoefficients 1)).presentation.field.complexEmbedding) ∧
    (∀ i j, (D.replica 1 (C.rootCoefficients 1)).presentation.block i j ^ period = 1) ∧
    (blockMatrix (D.replica 1 (C.rootCoefficients 1))).IsHadamard ∧
    ∀ m (w : Fin m → Bool),
      (ResidueBoundaryGadget.rays (D.replica 1 (C.rootCoefficients 1)).residuePalette w).Finite := by
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (C.rootCoefficients 1) even
  have hraw' := C.hasFiniteRawType_of_replica one_pos (C.replicaAtRoots 1) raw
  have roots := C.replicaAtRoots_conjugationRoots 1
  obtain ⟨pos, ⟨E⟩⟩ := exists_evenRouteEntrance (C.replicaAtRoots 1) hev' hraw' roots
  refine ⟨pos, ⟨E.DL.control⟩, ⟨E.DR.control⟩, (C.replicaAtRoots 1).entryPeriodic,
    (C.replicaAtRoots 1).local_isHadamard pos, fun m w => ?_⟩
  rw [← ResidueBoundaryGadget.phaseLoosened_rays_eq _ period w (C.replicaAtRoots 1).entryPeriodic]
  exact (C.replicaAtRoots 1).finite_markedRays_of_rawType hraw' w


section Printed

open SymPlGH.TwoSorted.FullDegree

/-- **The frame `D'` presents the weighted Hadamard matrix of `D` at the degrees modulo `period`**: its matrix is
that of `D` (on the one digit of each colour); every left (right) field of `D` of local grade `ρ` is a field of
`D'` at every degree `r` modulo `period` with `r ≡ ρ` modulo the local order; and every field of `D'` is a product
of fields of `D` whose local grades add up to its degree modulo the local order. -/
def CarriesWeights {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R) (period : ℕ)
    {P' : Presentation (q ^ 1) (q ^ 1)} {R' : ResiduePalette P'} (D' : FramedProductData P' R') : Prop :=
  (∀ x y, blockMatrix D' x y = blockMatrix D (digits q 1 x 0) (digits q 1 y 0)) ∧
  (∀ (m : Fin D.presentation.leftFields.length) (r : Fin period),
    r.val % (FramedCyclicPresentation.localPalette D period).leftOrder =
      (FramedCyclicPresentation.localPalette D period).left_grade m →
    ∃ μ : Fin D'.presentation.leftFields.length, D'.residuePalette.left_grade μ = r.val ∧
      ∀ x, D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
        D.presentation.field.complexEmbedding (D.presentation.leftFields.get m (digits q 1 x 0))) ∧
  (∀ (m : Fin D.presentation.rightFields.length) (r : Fin period),
    r.val % (FramedCyclicPresentation.localPalette D period).rightOrder =
      (FramedCyclicPresentation.localPalette D period).right_grade m →
    ∃ μ : Fin D'.presentation.rightFields.length, D'.residuePalette.right_grade μ = r.val ∧
      ∀ y, D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
        D.presentation.field.complexEmbedding (D.presentation.rightFields.get m (digits q 1 y 0))) ∧
  (∀ μ : Fin D'.presentation.leftFields.length, ∃ dw : List (Fin D.presentation.leftFields.length),
    (dw.map (FramedCyclicPresentation.localPalette D period).left_grade).sum %
        (FramedCyclicPresentation.localPalette D period).leftOrder =
      D'.residuePalette.left_grade μ % (FramedCyclicPresentation.localPalette D period).leftOrder ∧
    ∀ x, D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
      D.presentation.field.complexEmbedding (gradedProductTable D.presentation.leftFields dw (digits q 1 x 0))) ∧
  (∀ μ : Fin D'.presentation.rightFields.length, ∃ dw : List (Fin D.presentation.rightFields.length),
    (dw.map (FramedCyclicPresentation.localPalette D period).right_grade).sum %
        (FramedCyclicPresentation.localPalette D period).rightOrder =
      D'.residuePalette.right_grade μ % (FramedCyclicPresentation.localPalette D period).rightOrder ∧
    ∀ y, D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
      D.presentation.field.complexEmbedding (gradedProductTable D.presentation.rightFields dw (digits q 1 y 0)))

theorem complexEmbedding_rootCoefficients {period : ℕ} (C : FramedCyclicPresentation D period)
    (z : D.presentation.field.K) :
    (C.rootField 1).complexEmbedding (C.rootCoefficients 1 z) = D.presentation.field.complexEmbedding z := by
  change (C.rootField 1).complexEmbedding (C.rootLift 1 (C.embed z)) = _
  rw [complexEmbedding_of_intoQbar _ (C.rootLift_spec 1).1, complexEmbedding_of_intoQbar _ C.preserve]

theorem replica_leftField {period : ℕ} (C : FramedCyclicPresentation D period)
    (μ : Fin (D.replica 1 (C.rootCoefficients 1)).presentation.leftFields.length) (f : Fin q → D.presentation.field.K)
    (hf : (D.replica 1 (C.rootCoefficients 1)).presentation.leftFields.get μ =
      repTable 1 fun z => C.rootCoefficients 1 (f z)) (x : Fin (q ^ 1)) :
    (D.replica 1 (C.rootCoefficients 1)).presentation.field.complexEmbedding
        ((D.replica 1 (C.rootCoefficients 1)).presentation.leftFields.get μ x) =
      D.presentation.field.complexEmbedding (f (digits q 1 x 0)) := by
  rw [hf, repTable_apply, Fin.prod_univ_one]
  exact complexEmbedding_rootCoefficients C _

theorem replica_rightField {period : ℕ} (C : FramedCyclicPresentation D period)
    (μ : Fin (D.replica 1 (C.rootCoefficients 1)).presentation.rightFields.length) (f : Fin q → D.presentation.field.K)
    (hf : (D.replica 1 (C.rootCoefficients 1)).presentation.rightFields.get μ =
      repTable 1 fun z => C.rootCoefficients 1 (f z)) (y : Fin (q ^ 1)) :
    (D.replica 1 (C.rootCoefficients 1)).presentation.field.complexEmbedding
        ((D.replica 1 (C.rootCoefficients 1)).presentation.rightFields.get μ y) =
      D.presentation.field.complexEmbedding (f (digits q 1 y 0)) := by
  rw [hf, repTable_apply, Fin.prod_univ_one]
  exact complexEmbedding_rootCoefficients C _

/-- **The replica at roots of the frame at the full degrees carries the weights of the datum.** -/
theorem carriesWeights_fullDegree {period : ℕ} (C : FramedCyclicPresentation D period)
    (CE : FramedCyclicPresentation (fullDegreeFrame C) period) :
    CarriesWeights D period ((fullDegreeFrame C).replica 1 (CE.rootCoefficients 1)) := by
  refine ⟨fun x y => ?_, fun m r hr => ?_, fun m r hr => ?_, fun μ => ?_, fun μ => ?_⟩
  · rw [blockMatrix_replicaAtRoots CE x y]
    change (fullDegreeFrame C).presentation.field.complexEmbedding ((fullDegreeFrame C).presentation.block _ _) = _
    rw [fullDegreeFrame_block]
    rfl
  · obtain ⟨ν, hg, hf⟩ := fullDegreeFrame_leftLabel C m r hr
    have hs := (fullDegreeFrame C).replicaLeftLabel_spec 1 (CE.rootCoefficients 1) ν
    refine ⟨_, hs.1.trans hg, fun x => ?_⟩
    rw [replica_leftField CE _ _ hs.2, hf]
    rfl
  · obtain ⟨ν, hg, hf⟩ := fullDegreeFrame_rightLabel C m r hr
    have hs := (fullDegreeFrame C).replicaRightLabel_spec 1 (CE.rootCoefficients 1) ν
    refine ⟨_, hs.1.trans hg, fun y => ?_⟩
    rw [replica_rightField CE _ _ hs.2, hf]
    rfl
  · have hs := (fullDegreeFrame C).replicaLeftOrigin_spec 1 (CE.rootCoefficients 1) μ
    obtain ⟨dw, hdw, hf⟩ := fullDegreeFrame_leftWord C ((fullDegreeFrame C).replicaLeftOrigin 1 (CE.rootCoefficients 1) μ)
    refine ⟨dw, hdw.trans (by rw [hs.1]), fun x => ?_⟩
    rw [replica_leftField CE _ _ hs.2, hf]
    rfl
  · have hs := (fullDegreeFrame C).replicaRightOrigin_spec 1 (CE.rootCoefficients 1) μ
    obtain ⟨dw, hdw, hf⟩ := fullDegreeFrame_rightWord C ((fullDegreeFrame C).replicaRightOrigin 1 (CE.rootCoefficients 1) μ)
    refine ⟨dw, hdw.trans (by rw [hs.1]), fun y => ?_⟩
    rw [replica_rightField CE _ _ hs.2, hf]
    rfl

/-- **Lemma 14.19 (the wire types of the system and the entrance)**, under the printed hypothesis only: at an
even datum `W` of finite raw type, with entries of two-power order and period `2h`, there is a frame `D'` that
presents `W` at the degrees modulo `2h` (`CarriesWeights`: the same matrix, every weight at every permitted
degree, every field a product of weights), read in a field with a conjugation and the square roots, and at it
the square classes and the data of Lemmas 14.15, 14.17 and 14.18 for the weights of the two sides, framed on the
matrices of the colour wires: the wire system of the two strings `𝕎^{(1)} ℕ_L`, `𝕎^{(1)} ℕ_R`, the class wires,
the strings `𝕏_f` of the weights and the displacement wires of Step 4 with their duals holds the weights; it has
finitely many wire types; its class wires of half-degree `j` are the strings of `j` copies of `𝕎^{(1)} ℕ_R` and
of `𝕎^{(1)} ℕ_L`; `ℕ_L`, `ℕ_R` are the least algebras of the sides; and the displacement wires are those of
Step 4, each realisable, every realisable one of them up to its projection. -/
theorem lemma_14_19_printed {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (m : ℕ) (Q : SquareClasses (blockMatrix D') (Fin m))
        (I : SystemInputs (blockMatrix D') Q (halfL D' period) (halfR D' period)) (F : FrameInputs D' I)
        (_ : WeightInputs F (period / 2))
        (H : HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D' period) I.fR (halfR D' period)),
        Finite I.system.T ∧
        (∀ w, I.fL w = fun x => D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get w.1 x)) ∧
        (∀ w, I.fR w = fun y => D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get w.1 y)) ∧
        (∀ j, H.classL j = List.replicate j (Sum.inl false, false)) ∧
        (∀ j, H.classR j = List.replicate j (Sum.inl true, true)) ∧
        I.NL = StepsDecompositions.DisplacementWire.one I.AL ∧ I.NR = StepsDecompositions.DisplacementWire.one I.AR ∧
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire _ F.lc) G →
            ∀ Y ∈ StepsCommutant.comm {X | StepsChannel.psi G X = X}, ∃ cf, Y = comb I.AL cf) ∧
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire _ F.lcR) G →
            ∀ Y ∈ StepsCommutant.comm {X | StepsChannel.psi G X = X}, ∃ cf, Y = comb I.AR cf) ∧
        (∀ i, RealisableOnMatrices (controlWire _ F.lc) (sop (fun g => (I.DL i).W * I.AL.E g))) ∧
        (∀ M : DisplacementWire I.AL, RealisableOnMatrices (controlWire _ F.lc) (sop (fun g => M.W * I.AL.E g)) →
          ∃ i, StepsDisplacementFrame.dispProj (I.DL i) = StepsDisplacementFrame.dispProj M) ∧
        (∀ i, RealisableOnMatrices (controlWire _ F.lcR) (sop (fun g => (I.DR i).W * I.AR.E g))) ∧
        (∀ M : DisplacementWire I.AR, RealisableOnMatrices (controlWire _ F.lcR) (sop (fun g => M.W * I.AR.E g)) →
          ∃ i, StepsDisplacementFrame.dispProj (I.DR i) = StepsDisplacementFrame.dispProj M) := by
  obtain ⟨CE⟩ := exists_fullDegreeCyclic C
  have evE := isEvenDatum_fullDegreeFrame C even
  have rawE := hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, ⟨lc⟩, ⟨rc⟩, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have : Nonempty (Fin (q ^ 1)) := ⟨⟨0, pos⟩⟩
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  obtain ⟨m, Q, I, F, W, H, fin, hL, hR, hlc, hrc, hcL, hcR, hNL, hNR, leastL, leastR, hDL, cDL, hDR, cDR⟩ :=
    holdsWeights_datum_step4 hev' (dvd_refl period) (dvd_refl period) pos torsion had lc rc (fun s => finite _ _)
      (finite _ _) (finite _ _) (finite _ _) (finite _ _) (finite _ _)
  subst hlc hrc
  exact ⟨_, _, _, carriesWeights_fullDegree C CE,
    m, Q, I, F, W, H, fin, hL, hR, hcL, hcR, hNL, hNR, leastL, leastR, hDL, cDL, hDR, cDR⟩

end Printed

end SymPlGH.Paper.StepsSystemDatum

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsSystemHolds SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsRuns SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsSystemDatum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.13 (finite type provides a wire system with base vectors)**, under the printed hypothesis only:
at an even datum `W` of finite raw type, with entries of two-power order and period `2h`, there is a frame `D'`
that presents `W` at the degrees modulo `2h` (`CarriesWeights`: the same matrix `C`, every weight at every
permitted degree, every field a product of weights), read in a field with a conjugation and the square roots,
at which `C` has a wire system with base vectors that holds the weights and satisfies (B1)–(B6). Its wire types
are ranges of realisable projections (the frames); its class wires are the strings of `j` copies of
`𝕎^{(1)} ℕ_R`, respectively of the dual of `𝕎^{(1)} ℕ_L`, the range of the squares followed by a displacement
wire; it has finitely many wire types and finitely many displacement wires on each side; its boxes are the
realisable vectors on its strings and the zero vectors (`IsBox`), and its maps the realisable maps between its
strings that commute with the passages of both colours and the zero maps (`IsMap`). -/
theorem lemma_14_13_printed {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    haveI : Nonempty (Fin (q ^ 1)) := ⟨⟨0, by rw [pow_one]; exact C.q_pos⟩⟩
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (m : ℕ) (Q : SquareClasses (blockMatrix D') (Fin m))
        (I : SystemInputs (blockMatrix D') Q (halfL D' period) (halfR D' period)) (F : FrameInputs D' I)
        (_ : WeightInputs F (period / 2))
        (H : HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D' period) I.fR (halfR D' period)),
        (systemBase I).Laws (framing F) F.lc ∧
        (∀ w, I.fL w = fun x => D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get w.1 x)) ∧
        (∀ w, I.fR w = fun y => D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get w.1 y)) ∧
        (∀ j, H.classL j = List.replicate j (Sum.inl false, false)) ∧
        (∀ j, H.classR j = List.replicate j (Sum.inl true, true)) ∧
        I.system.type (Sum.inl false) = WireType.join (sqType Q 1) (dispTypeR I.NR (blockMatrix D') 1 (-1)) ∧
        I.system.type (Sum.inl true) = WireType.join (sqType Q 1) (dispType I.NL (blockMatrix D') (-1) 1) ∧
        (framing F).frame (Sum.inl false) = prodC F.FW F.FNR ∧ (framing F).frame (Sum.inl true) = prodC F.FW F.FNL ∧
        I.NL = StepsDecompositions.DisplacementWire.one I.AL ∧ I.NR = StepsDecompositions.DisplacementWire.one I.AR ∧
        Finite I.system.T ∧ Finite (systemBase I).KL ∧ Finite (systemBase I).KR := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, ⟨lc⟩, ⟨rc⟩, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have : Nonempty (Fin (q ^ 1)) := ⟨⟨0, pos⟩⟩
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  obtain ⟨m, Q, I, F, W, H, laws, -, -, hL, hR, hcL, hcR, t1, t2, f1, f2, hNL, hNR, fin, kL, kR⟩ :=
    lemma_14_13 hev' (dvd_refl period) (dvd_refl period) pos torsion had lc rc (fun s => finite _ _) (finite _ _)
      (finite _ _) (finite _ _) (finite _ _) (finite _ _)
  exact ⟨_, _, _, carriesWeights_fullDegree C CE,
    m, Q, I, F, W, H, laws, hL, hR, hcL, hcR, t1, t2, f1, f2, hNL, hNR, fin, kL, kR⟩

end SymPlGH.Paper.StepsSystemBV
