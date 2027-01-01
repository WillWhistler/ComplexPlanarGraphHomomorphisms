module

public import SymPlGH.Paper.Section14StepsRealisableAlgebra
public import SymPlGH.Paper.Section14StepsRealisableFamilies
public import SymPlGH.Paper.Section14StepsSideAlgebraConj
public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsCrossingSide
public import SymPlGH.Paper.Section14StepsWeightLemmaDatum

/-!
# The algebra of a side, given by its atoms, is a channel (Section 14.6, Lemma 14.17)

Let the minimal projections `E_g` of `𝒜` be the code atoms of a split model of multiplicity one of the least
realisable expectation `E` on the matrices of the colour wire of a side (the paragraph `The algebra of a side').
Then, for this same `𝒜`:

* `sop_sideE_of_atoms`: `E(Y) = ∑_g E_g Y E_g`;
* `leastM_of_atoms`: for every channel read on the matrices, the commutant of the fixed space of `Ψ = Φ^*Φ` lies
  in `𝒜`;
* `isChannel_sideE_of_atoms`: `Y ↦ ∑_g E_g Y E_g` is a channel;
* `isSideAlgebra_of_atoms`: `𝒜` is the algebra of the side in the form used by the normal form of a channel;
* `kap_mem_algWire_left`, `kap_mem_algWire_right` (Lemma 14.17 (f) at `𝕄 = 𝒜`): `κ^{(1,1)}` carries `𝒜` into
  itself, for either side;
* `weight_lemma_datum_side` (Lemma 14.18 at the datum) for the algebra of the left side.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsDisplacement
open scoped Kronecker ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **The expectation of the side is `∑_g E_g Y E_g`**, for minimal projections that are the code atoms of a split
model of multiplicity one of the realisable expectation `E`. -/
theorem sop_sideE_of_atoms {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) : sop A.E = E := by
  obtain ⟨Z, _, U, mass, mpos, hread⟩ := hE.kraus
  have herm : E.IsHermitian := hE.hermitian
  have fwd : normalizedGramChannel U mass *ᵥ SymPlGH.ChannelProjection.entries (1 : Matrix (Fin q) (Fin q) ℂ) =
      SymPlGH.ChannelProjection.entries 1 := by rw [← hread]; exact hE.identity
  have bwd : (normalizedGramChannel U mass)ᴴ *ᵥ SymPlGH.ChannelProjection.entries (1 : Matrix (Fin q) (Fin q) ℂ) =
      SymPlGH.ChannelProjection.entries 1 := by rw [← hread, herm.eq]; exact hE.identity
  have kz : ∀ X : Matrix (Fin q) (Fin q) ℂ, (∀ g, Commute X (A.E g)) → ∀ M : Matrix (Fin q) (Fin q) ℂ,
      (∀ Y : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Y =
        SymPlGH.ChannelProjection.entries Y → Commute Y M) → Commute X M := by
    intro X hX M hM
    obtain ⟨cf, hcf⟩ := Dm.coefficients_of_code_fixed one M
      ((Dm.commutantChannel_fixed_iff_commutes one M).mpr hM)
    rw [hcf]
    refine Commute.sum_right _ _ _ fun a _ => Commute.smul_right ?_ _
    obtain ⟨g, rfl⟩ := e.surjective a
    have := hX g; rw [hA] at this; exact this
  have fixE : ∀ X : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries X =
      SymPlGH.ChannelProjection.entries X ↔ ∀ g, Commute X (A.E g) := by
    intro X
    constructor
    · intro h g; rw [hA]; exact Dm.codeAtom_commutes_of_expectationFixed X h (e g)
    · intro h
      rw [hread]
      refine (normalizedGramChannel_fixed_iff_commutes_of_identities U mpos fwd bwd X).mpr fun z => ?_
      have hfix : ∀ Y : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Y =
          SymPlGH.ChannelProjection.entries Y →
          Commute Y (adjacentKraus U z) ∧ Commute Y (adjacentKraus U z)ᴴ := by
        intro Y hY
        rw [hread] at hY
        exact (normalizedGramChannel_fixed_iff_commutes_of_identities U mpos fwd bwd Y).mp hY z
      exact ⟨kz X h _ fun Y hY => (hfix Y hY).1, kz X h _ fun Y hY => (hfix Y hY).2⟩
  have Eh : ∀ g, (A.E g)ᴴ = A.E g := fun g => StepsCommutant.E_herm A g
  have fixS : ∀ X : Matrix (Fin q) (Fin q) ℂ, kraus A.E X = X ↔ ∀ g, Commute X (A.E g) := by
    intro X
    constructor
    · intro h g
      have h1 : A.E g * X = A.E g * X * A.E g := by
        conv_lhs => rw [← h]
        simp only [kraus, Eh, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc, A.orth]
        simp [ite_mul, Matrix.mul_assoc, A.orth]
      have h2 : X * A.E g = A.E g * X * A.E g := by
        conv_lhs => rw [← h]
        simp only [kraus, Eh, Matrix.sum_mul, Matrix.mul_assoc, A.orth]
        simp [mul_ite, ← Matrix.mul_assoc]
      exact (h2.trans h1.symm)
    · intro h
      simp only [kraus, Eh]
      simp only [(h _).eq.symm, Matrix.mul_assoc, A.orth, if_pos rfl]
      simp only [ite_true, ← Matrix.mul_sum, A.sum_one, Matrix.mul_one]
  symm
  apply eq_of_hermitianProjection_same_fixed E (sop A.E) herm
  · rw [Matrix.IsHermitian, ← sop_krausAdj]; simp only [Eh]
  · exact hE.idempotent
  · show sop A.E * sop A.E = sop A.E
    apply matrix_ext_vecE; intro X
    rw [← mulVec_mulVec, sop_mulVec, sop_mulVec]
    congr 1
    exact (fixS _).mpr fun g => by
      rw [Commute, SemiconjBy]
      simp only [kraus, Eh, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [A.orth g h, Matrix.mul_assoc (A.E h * X) (A.E h) (A.E g), A.orth h g]
      by_cases h1 : g = h
      · subst h1; simp [Matrix.mul_assoc]
      · simp [h1, Ne.symm h1]
  · intro v
    let X : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => v (i, j)
    have hv : v = vecE X := rfl
    rw [hv]
    change E *ᵥ SymPlGH.ChannelProjection.entries X = SymPlGH.ChannelProjection.entries X ↔ _
    rw [fixE, sop_mulVec]
    constructor
    · intro h; rw [(fixS X).mpr h]
    · intro h; exact (fixS X).mp (StepsChannel.vec_injective h)

/-- **The least property of the algebra of the side** for the channels read on the matrices: for minimal
projections that are the code atoms of a split model of multiplicity one of the least realisable expectation, every
matrix commuting with the fixed space of `Ψ = Φ^*Φ` lies in the span of the `E_g`. -/
theorem leastM_of_atoms [Nonempty (Fin q)] (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (least : ∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) :
    ∀ {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D c) G →
      ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf : Fin r → ℂ, Y = StepsCommutant.comb A cf := by
  intro L _ _ G hG Y hY
  have hΨ := supportedAnchoredExpectation_psiM D c entryPeriod positive periodic hG finite
  have hEΨ := (least _ hΨ).2
  have commutes : ∀ Z : Matrix (Fin q) (Fin q) ℂ, E *ᵥ SymPlGH.ChannelProjection.entries Z =
      SymPlGH.ChannelProjection.entries Z → Commute Z Y := by
    intro Z hZ
    have hfix : psi G Z = Z := by
      apply StepsChannel.vec_injective
      rw [← sopPsi_mulVec]
      change sopPsi G *ᵥ SymPlGH.ChannelProjection.entries Z = SymPlGH.ChannelProjection.entries Z
      rw [← hZ, mulVec_mulVec, hEΨ]
    exact hY Z hfix
  have fixed := (Dm.commutantChannel_fixed_iff_commutes one Y).mpr commutes
  obtain ⟨cf, hcf⟩ := Dm.coefficients_of_code_fixed one Y fixed
  refine ⟨fun g => cf (e g), ?_⟩
  rw [hcf, StepsCommutant.comb]
  simp only [hA]
  exact (Equiv.sum_comp e (fun a => cf a • Dm.codeAtom a)).symm

/-- **The expectation of the side is a channel**, for the algebra of the side given by its atoms. -/
theorem isChannel_sideE_of_atoms [Nonempty (Fin q)] (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ}
    [NeZero r] (A : SideAlgebra (Fin q) r d) {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) :
    IsChannel D (controlWire D c) A.E :=
  isChannel_sideE D c finite A hE (sop_sideE_of_atoms D c A hE Dm one e hA)

/-- **The algebra of the side given by its atoms is the algebra of the side** of the normal form of a channel:
the commutant of the fixed space of `Ψ` of every channel lies in `𝒜`, and `conj 𝒜 = 𝒜`. -/
theorem isSideAlgebra_of_atoms [Nonempty (Fin q)] (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E)
    (least : ∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) :
    SymPlGH.Paper.StepsChannelWire.IsSideAlgebra D (controlWire D c) A :=
  ⟨fun _ _ _ G hG => leastM_of_atoms D c entryPeriod positive periodic finite A least Dm one e hA G
      (hG.toMatrix entryPeriod positive periodic),
    StepsSideAlgebraConj.sideAlgebra_conj D c A hE least (sop_sideE_of_atoms D c A hE Dm one e hA)⟩

section Kap

open SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsOtherColour

local notation "emb" => D.presentation.field.complexEmbedding

/-- **Lemma 14.17 (f) at `𝕄 = 𝒜`, for the left side**: for the algebra `𝒜` of the left side, given by its atoms,
the maps `κ^{(1,1)}_{ŷy}` of the right colour carry `𝒜` into itself. -/
theorem kap_mem_algWire_left (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period : ℕ} (periodPositive : 0 < period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (finite : FiniteAt D (neutralChannelWord false)) {r d : ℕ} [NeZero r]
    (A : SideAlgebra (Fin q) r d) {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord false) 0
      (orderedProductChart (controlWire D lc).chart (controlWire D lc).chart) E)
    (least : ∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord false) 0
      (orderedProductChart (controlWire D lc).chart (controlWire D lc).chart) A' → E * A' = E ∧ A' * E = E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) (yh y : Fin q) (g : Fin r) :
    kap (blockMatrix D) 1 1 yh y (basis (StepsTransport.algWire A) g) ∈
      Submodule.span ℂ (Set.range (basis (StepsTransport.algWire A))) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have cop : (1 : ℤ).natAbs.Coprime period := by simp
  have hU := pw_isHadamard had periodPositive roots 1 cop
  exact StepsOtherPassageRealisable.kap_mem_left D positive lc rc periodPositive periodPositive dvd_rfl
    leftDivides rightDivides torsion torsion had finite cop cop hU hU
    (isSideAlgebra_of_atoms D lc period periodPositive torsion finite A hE least Dm one e hA)
    (StepsTransport.algWire A) (isChannel_sideE_of_atoms D lc finite A hE Dm one e hA)
    (fun X => by simp [StepsTransport.algWire]) yh y g

/-- **Lemma 14.17 (f) at `𝕄 = 𝒜`, for the right side**: for the algebra `𝒜` of the right side, given by its
atoms, the maps `κ^{(1,1)}_{x̂x}` of the left colour, formed with `Cᵀ`, carry `𝒜` into itself. -/
theorem kap_mem_algWire_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period : ℕ} (periodPositive : 0 < period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (finite : FiniteAt D (neutralChannelWord true)) {r d : ℕ} [NeZero r]
    (A : SideAlgebra (Fin q) r d) {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord true) 0
      (orderedProductChart (controlWire D rc).chart (controlWire D rc).chart) E)
    (least : ∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord true) 0
      (orderedProductChart (controlWire D rc).chart (controlWire D rc).chart) A' → E * A' = E ∧ A' * E = E)
    (Dm : SymPlGH.SplitExpectationModel (Fin q) E) (one : ∀ a, Dm.multiplicity a = 1)
    (e : Fin r ≃ Fin Dm.blockCount) (hA : ∀ g, A.E g = Dm.codeAtom (e g)) (yh y : Fin q) (g : Fin r) :
    kap (blockMatrix D)ᵀ 1 1 yh y (basis (StepsTransport.algWire A) g) ∈
      Submodule.span ℂ (Set.range (basis (StepsTransport.algWire A))) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots : ∀ x y, (blockMatrix D)ᵀ x y ^ period = 1 := fun x y => by
    simp only [transpose_apply, blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have cop : (1 : ℤ).natAbs.Coprime period := by simp
  have hU := pw_isHadamard had.transpose periodPositive roots 1 cop
  exact StepsOtherPassageRealisable.kap_mem_right D positive lc rc periodPositive periodPositive dvd_rfl
    leftDivides rightDivides torsion torsion had finite cop cop hU hU
    (isSideAlgebra_of_atoms D rc period periodPositive torsion finite A hE least Dm one e hA)
    (StepsTransport.algWire A) (isChannel_sideE_of_atoms D rc finite A hE Dm one e hA)
    (fun X => by simp [StepsTransport.algWire]) yh y g

end Kap

end SymPlGH.Paper.StepsFiveWire

namespace SymPlGH.Paper.StepsWeightLemmaDatum

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight
  SymPlGH.TwoSorted MarkedRectangularOperator
open scoped ComplexConjugate ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

/-- **Lemma 14.18 at the datum, for the algebra of the left side**: `weight_lemma_datum` for the algebra `𝒜` of the
left side, its minimal projections being the code atoms of a split model of multiplicity one of the least
realisable expectation on the matrices of the left colour wire. -/
theorem weight_lemma_datum_side (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) (had : (blockMatrix D).IsHadamard)
    (finite : FiniteAt D (controlWire D lc).matricesWord) (finiteN : FiniteAt D (neutralChannelWord false))
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
    (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hfm : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hside : ∃ E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ,
      SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord false) 0
        (orderedProductChart (controlWire D lc).chart (controlWire D lc).chart) E ∧
      (∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord false) 0
        (orderedProductChart (controlWire D lc).chart (controlWire D lc).chart) A' → E * A' = E ∧ A' * E = E) ∧
      ∃ Dm : SymPlGH.SplitExpectationModel (Fin q) E, (∀ a, Dm.multiplicity a = 1) ∧
        ∃ e : Fin r ≃ Fin Dm.blockCount, ∀ g, A.E g = Dm.codeAtom (e g)) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ),
      RealisableOnMatrices (controlWire D lc) (StepsDisplacementFrame.dispProj N) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw C a) (pw C b) f y).map conj := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨E, hE, least, Dm, one, e, hAE⟩ := hside
  exact weight_lemma_datum D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides torsion
    phaseTorsion had finite finiteN ha hb hA hB hf marks conjMarks hfm hf' grade grade'
    (fun L _ _ G hG => leastM_of_atoms D lc period periodPositive torsion finiteN A least Dm one e hAE G hG)
    (isChannel_sideE_of_atoms D lc finiteN A hE Dm one e hAE)
    (StepsSideAlgebraConj.sideAlgebra_conj D lc A hE least (sop_sideE_of_atoms D lc A hE Dm one e hAE))

end SymPlGH.Paper.StepsWeightLemmaDatum
