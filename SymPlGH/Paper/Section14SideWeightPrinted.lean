module

public import SymPlGH.Paper.Section14WireSystemPrinted
public import SymPlGH.Paper.Section14StepsSideAlgebraStatement
public import SymPlGH.Paper.Section14StepsWeightLemmaRealisable

/-!
# Lemmas 14.17 and 14.18 from finite type

Lemma 14.17 (`lemma_14_17`) and Lemma 14.18 (`lemma_14_18`) are proved at a frame whose framed orders divide the
period, with the encoder controls of the two colours, the torsion of the entries, the Hadamard law and the
finiteness of the lines at the boundaries they use as arguments. Here they are stated in the setting of
Section 14.6, an even datum of finite raw type, as printed. As for Lemmas 14.13 and 14.19, the datum is put at
its degrees modulo the period (`FullDegree.fullDegreeFrame`) and read in the replica of order one at roots, a
frame `D′` that carries the weights of the datum (`CarriesWeights`); `replicaAtRoots_inputs` supplies the
encoder controls of the colour wires, the torsion, the Hadamard law and the finiteness of the lines.

* `lemma_14_17_printed`: Lemma 14.17 for both sides at every even datum of finite raw type.
* `lemma_14_18_printed`: Lemma 14.18 for every nonzero weight of either side at its degree `2j` and all odd
  `a, b` with `a - b = 2j`, at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideAlgebraStatement

open Matrix SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsSystemDatum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.17 (Step 4: the algebra of a side, displacement wires and base vectors)**, in the printed
setting: at an even datum `W` of finite raw type there is a frame `D′` that presents `W` at the degrees modulo
the period (`CarriesWeights`), with the encoder controls of its two colour wires, at which the left side, with
the passage of the right colour formed with `C`, and the right side, with the passage of the left colour formed
with `Cᵀ`, satisfy (a) to (g); the diagonal is a listed readout on the dual of every displacement wire, of the
left side for the passages formed with the exponents `1, 1`, and of the right side for those formed with
`-1, -1` of `Cᵀ`. -/
theorem lemma_14_17_printed {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    haveI : Nonempty (Fin (q ^ 1)) := ⟨⟨0, by rw [pow_one]; exact C.q_pos⟩⟩
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (lc : CheckerboardEncoderControl D'.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
          D'.presentation.field.complexEmbedding)
        (rc : CheckerboardEncoderControl D'.residuePalette true (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1))
          D'.presentation.field.complexEmbedding),
      (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin (q ^ 1)) r d),
        Step4Side D' (controlWire D' lc) (controlWire D' rc) (blockMatrix D') 1 A ∧
        ∀ M : DisplacementWire A, IsDisplacementWire D' (controlWire D' lc) M →
          IsReadoutL (blockMatrix D') (dispType (StepsBaseVectorMap.dualWire M) (blockMatrix D') 1 1)
            (diagForm (StepsBaseVectorMap.dualWire M))) ∧
      (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin (q ^ 1)) r d),
        Step4Side D' (controlWire D' rc) (controlWire D' lc) (blockMatrix D')ᵀ (-1) A ∧
        ∀ M : DisplacementWire A, IsDisplacementWire D' (controlWire D' rc) M →
          IsReadoutR (blockMatrix D') (dispTypeR (StepsBaseVectorMap.dualWire M) (blockMatrix D') (-1) (-1))
            (diagForm (StepsBaseVectorMap.dualWire M))) := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, ⟨lc⟩, ⟨rc⟩, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have : Nonempty (Fin (q ^ 1)) := ⟨⟨0, pos⟩⟩
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  exact ⟨_, _, _, carriesWeights_fullDegree C CE, lc, rc,
    lemma_14_17 hev' (dvd_refl period) (dvd_refl period) pos torsion had lc rc (finite _ _) (finite _ _)
      (finite _ _) (finite _ _)⟩

end SymPlGH.Paper.StepsSideAlgebraStatement

namespace SymPlGH.Paper.StepsWeightLemmaRealisable

open Matrix SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight SymPlGH.Paper.StepsSystemDatum
open scoped ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **Lemma 14.18 (Step 5: every weight is read off a displacement wire)**, in the printed setting: at an even
datum `W` of finite raw type, with period `2h`, there is a frame `D′` that presents `W` at the degrees modulo
`2h` (`CarriesWeights`), with the encoder controls of its two colour wires, whose entries are roots of unity of
the period and whose matrix `C` and its entrywise odd powers are Hadamard matrices, such that the algebra of
each side exists and the following holds. Let `f` be a nonzero weight of the right side, at the degree `2j`
with `1 ≤ j ≤ h` (`j = halfR`), let `a, b` be odd with `a - b = 2j`, and let `𝒜` be the algebra of the left
side. There are a space `𝕐_f ∋ f` of vectors on the right colours, whose projection `P_Y` is realisable and
commutes with every `P^{(a,b)}_{zx}`; a displacement wire `𝕄̂_f` of the left side; and a realisable isometry
`J : 𝕐_f → 𝕄̂_f` with (14.Jleft), such that `J(P_Y e_y)` is matched at `y` for the passage of the right colour
through `𝕄̂_f` formed with the exponents `a, b`. The same holds for a nonzero weight of the left side at the
degree `2j`, with the sides exchanged and the exponents `a, b` of `Cᵀ` with `a - b = 2j` (those of `C` are
`-a, -b`). -/
theorem lemma_14_18_printed {period : ℕ} (C : FramedCyclicPresentation D period)
    (even : FramedCyclicPresentation.IsEvenDatum D period) (raw : C.HasFiniteRawType) :
    haveI : Nonempty (Fin (q ^ 1)) := ⟨⟨0, by rw [pow_one]; exact C.q_pos⟩⟩
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R'),
      CarriesWeights D period D' ∧
      ∃ (periodPositive : 0 < period) (torsion : ∀ i j, D'.presentation.block i j ^ period = 1)
        (had : (blockMatrix D').IsHadamard) (leftDivides : D'.residuePalette.leftOrder ∣ period)
        (rightDivides : D'.residuePalette.rightOrder ∣ period)
        (hadW : ∀ e : ℤ, Odd e → (pw (blockMatrix D') e).IsHadamard)
        (hadWT : ∀ e : ℤ, Odd e → (pw (blockMatrix D')ᵀ e).IsHadamard)
        (lc : CheckerboardEncoderControl D'.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
          D'.presentation.field.complexEmbedding)
        (rc : CheckerboardEncoderControl D'.residuePalette true (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1))
          D'.presentation.field.complexEmbedding),
      -- the algebras of the two sides exist
      (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin (q ^ 1)) r d),
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire D' lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf) ∧
        IsChannel D' (controlWire D' lc) A.E) ∧
      (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin (q ^ 1)) r d),
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire D' rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf) ∧
        IsChannel D' (controlWire D' rc) A.E) ∧
      -- a weight of the right side, read off a displacement wire of the left side
      (∀ (w : WeightR D') (a b : ℤ) (ha : Odd a) (hb : Odd b), a - b = 2 * (halfR D' period w : ℤ) →
        ∀ {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin (q ^ 1)) r d},
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire D' lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf) →
        IsChannel D' (controlWire D' lc) A.E →
        ∃ (PYm : Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin (q ^ 1)) ℂ)
          (proj : RealisableOnMatrices (controlWire D' lc) (dispProj N)),
          RealisableOnMatrices (controlWire D' lc) (sop (fun g => N.W * A.E g)) ∧
          (∀ yh y g, kap (blockMatrix D') a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
          PYmᴴ = PYm ∧ PYm * PYm = PYm ∧
          PYm *ᵥ (fun y => D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get w.1 y)) =
            (fun y => D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get w.1 y)) ∧
          RealisableC (StepsWeightChannel.chargedRight D' periodPositive torsion had leftDivides rightDivides lc
              (hadW a ha) (hadW b hb))
            (StepsWeightChannel.chargedRight D' periodPositive torsion had leftDivides rightDivides lc
              (hadW a ha) (hadW b hb)) PYm ∧
          (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D') a b z x =
            SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D') a b z x * PYm) ∧
          Jᴴ * J = PYm ∧ J * PYm = J ∧
          (∃ k : ℂ, k ≠ 0 ∧ RealisableC
            (StepsWeightChannel.chargedRight D' periodPositive torsion had leftDivides rightDivides lc
              (hadW a ha) (hadW b hb))
            (dispFrameC (controlWire D' lc) N proj) (k • J)) ∧
          (∀ z x, StepsDisplacement.pass N z x * J =
            J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D') a b z x * PYm)) ∧
          (∀ y, Matched (compression N (blockMatrix D') a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
          (∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) =
            c • (Vm (pw (blockMatrix D') a) (pw (blockMatrix D') b)
              (fun y => D'.presentation.field.complexEmbedding (D'.presentation.rightFields.get w.1 y)) y).map conj) ∧
          ∃ (s : ℕ) (U : Matrix (Fin (q ^ 1)) (Fin s) ℂ) (iso : Uᴴ * U = 1)
            (projU : RealisableC (StepsWeightChannel.chargedRight D' periodPositive torsion had leftDivides
              rightDivides lc (hadW a ha) (hadW b hb)) (StepsWeightChannel.chargedRight D' periodPositive torsion had
              leftDivides rightDivides lc (hadW a ha) (hadW b hb)) (U * Uᴴ)),
            U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
            ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannel.chargedRight D' periodPositive torsion had
              leftDivides rightDivides lc (hadW a ha) (hadW b hb)) U iso projU)
              (dispFrameC (controlWire D' lc) N proj) (k • (J * U))) ∧
      -- a weight of the left side, read off a displacement wire of the right side
      (∀ (w : WeightL D') (a b : ℤ) (ha : Odd a) (hb : Odd b), a - b = 2 * (halfL D' period w : ℤ) →
        ∀ {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin (q ^ 1)) r d},
        (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ),
          IsMatrixChannel D' (controlWire D' rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf) →
        IsChannel D' (controlWire D' rc) A.E →
        ∃ (PYm : Matrix (Fin (q ^ 1)) (Fin (q ^ 1)) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin (q ^ 1)) ℂ)
          (proj : RealisableOnMatrices (controlWire D' rc) (dispProj N)),
          RealisableOnMatrices (controlWire D' rc) (sop (fun g => N.W * A.E g)) ∧
          (∀ yh y g, kap (blockMatrix D')ᵀ a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
          PYmᴴ = PYm ∧ PYm * PYm = PYm ∧
          PYm *ᵥ (fun x => D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get w.1 x)) =
            (fun x => D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get w.1 x)) ∧
          RealisableC (StepsWeightChannelLeft.chargedLeft D' periodPositive torsion had leftDivides rightDivides lc
              (hadWT a ha) (hadWT b hb))
            (StepsWeightChannelLeft.chargedLeft D' periodPositive torsion had leftDivides rightDivides lc
              (hadWT a ha) (hadWT b hb)) PYm ∧
          (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D')ᵀ a b z x =
            SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D')ᵀ a b z x * PYm) ∧
          Jᴴ * J = PYm ∧ J * PYm = J ∧
          (∃ k : ℂ, k ≠ 0 ∧ RealisableC
            (StepsWeightChannelLeft.chargedLeft D' periodPositive torsion had leftDivides rightDivides lc
              (hadWT a ha) (hadWT b hb))
            (dispFrameC (controlWire D' rc) N proj) (k • J)) ∧
          (∀ z x, StepsDisplacement.pass N z x * J =
            J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab (blockMatrix D')ᵀ a b z x * PYm)) ∧
          (∀ x, Matched (compression N (blockMatrix D')ᵀ a b) (J *ᵥ (PYm *ᵥ Pi.single x 1)) x) ∧
          (∃ c : ℂ, c ≠ 0 ∧ ∀ x, elt N (fun g => J g x) =
            c • (Vm (pw (blockMatrix D')ᵀ a) (pw (blockMatrix D')ᵀ b)
              (fun x => D'.presentation.field.complexEmbedding (D'.presentation.leftFields.get w.1 x)) x).map conj) ∧
          ∃ (s : ℕ) (U : Matrix (Fin (q ^ 1)) (Fin s) ℂ) (iso : Uᴴ * U = 1)
            (projU : RealisableC (StepsWeightChannelLeft.chargedLeft D' periodPositive torsion had leftDivides
              rightDivides lc (hadWT a ha) (hadWT b hb)) (StepsWeightChannelLeft.chargedLeft D' periodPositive
              torsion had leftDivides rightDivides lc (hadWT a ha) (hadWT b hb)) (U * Uᴴ)),
            U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
            ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannelLeft.chargedLeft D' periodPositive torsion had
              leftDivides rightDivides lc (hadWT a ha) (hadWT b hb)) U iso projU)
              (dispFrameC (controlWire D' rc) N proj) (k • (J * U))) := by
  obtain ⟨CE⟩ := SymPlGH.TwoSorted.FullDegree.exists_fullDegreeCyclic C
  have evE := SymPlGH.TwoSorted.FullDegree.isEvenDatum_fullDegreeFrame C even
  have rawE := SymPlGH.TwoSorted.FullDegree.hasFiniteRawType_fullDegree C raw CE
  obtain ⟨pos, ⟨lc⟩, ⟨rc⟩, torsion, had, finite⟩ := replicaAtRoots_inputs CE evE rawE
  have : Nonempty (Fin (q ^ 1)) := ⟨⟨0, pos⟩⟩
  have hev' := FramedCyclicPresentation.isEvenDatum_replica one_pos (CE.rootCoefficients 1) evE
  set D' := (SymPlGH.TwoSorted.FullDegree.fullDegreeFrame C).replica 1 (CE.rootCoefficients 1)
  obtain ⟨wide, -⟩ := two_le_period_even hev' (dvd_refl period) (dvd_refl period)
  obtain ⟨k, hk⟩ := hev'.entryPower
  have pp : 0 < period := by omega
  have roots : ∀ x y, blockMatrix D' x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact odd_coprime_pow he
  have hadW : ∀ e : ℤ, Odd e → (pw (blockMatrix D') e).IsHadamard := fun e he =>
    pw_isHadamard had pp roots e (cop e he)
  have hadWT : ∀ e : ℤ, Odd e → (pw (blockMatrix D')ᵀ e).IsHadamard := fun e he => by
    rw [pw_transpose]; exact (hadW e he).transpose
  have L18 := lemma_14_18 D' pp torsion had lc rc pp (dvd_refl period) (dvd_refl period) (dvd_refl period) torsion
  obtain ⟨rL, dL, nzL, AL, ⟨EL, hEL, -, hsopL, -⟩, leastL⟩ :=
    exists_sideAlgebraM D' lc period pp torsion (finite _ _)
  obtain ⟨rR, dR, nzR, AR, ⟨ER, hER, -, hsopR, -⟩, leastR⟩ :=
    exists_sideAlgebraM D' rc period pp torsion (finite _ _)
  have fRne : ∀ w : WeightR D', (fun y => D'.presentation.field.complexEmbedding
      (D'.presentation.rightFields.get w.1 y)) ≠ 0 := fun w h =>
    w.2 (funext fun y => (map_eq_zero _).mp (congrFun h y))
  have fLne : ∀ w : WeightL D', (fun x => D'.presentation.field.complexEmbedding
      (D'.presentation.leftFields.get w.1 x)) ≠ 0 := fun w h =>
    w.2 (funext fun x => (map_eq_zero _).mp (congrFun h x))
  refine ⟨_, _, D', carriesWeights_fullDegree C CE, pp, torsion, had, dvd_refl period, dvd_refl period, hadW, hadWT,
    lc, rc, ⟨rL, dL, nzL, AL, fun L _ _ G hG => leastL G hG, isChannel_sideE D' lc (finite _ _) AL hEL hsopL⟩,
    ⟨rR, dR, nzR, AR, fun L _ _ G hG => leastR G hG, isChannel_sideE D' rc (finite _ _) AR hER hsopR⟩,
    fun w a b ha hb hab r d _ A hleast hE => ?_, fun w a b ha hb hab r d _ A hleast hE => ?_⟩
  · exact L18.1 (finite _ _) (finite _ _) (cop a ha) (cop b hb) (hadW a ha) (hadW b hb) (fRne w) [w.1]
      [lc.mirror.rightLabel w.1] (fun y => by rw [table_single]) (fun y => by rw [table_single]; exact lc.right w.1 y)
      (by rw [grade_halfR hev' (dvd_refl period) (dvd_refl period) w, hab])
      (by rw [grade_conj_halfR hev' (dvd_refl period) (dvd_refl period) lc.mirror w, ← hab]; congr 1; ring)
      hleast hE
  · exact L18.2 (finite _ _) (finite _ _) (cop a ha) (cop b hb) (hadWT a ha) (hadWT b hb) (fLne w) [w.1]
      [lc.mirror.leftLabel w.1] (fun x => by rw [table_single]) (fun x => by rw [table_single]; exact lc.left w.1 x)
      (by rw [grade_halfL hev' (dvd_refl period) (dvd_refl period) w, hab])
      (by rw [grade_conj_halfL hev' (dvd_refl period) (dvd_refl period) lc.mirror w, ← hab]; congr 1; ring)
      hleast hE

end SymPlGH.Paper.StepsWeightLemmaRealisable
