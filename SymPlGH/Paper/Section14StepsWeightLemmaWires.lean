module

public import SymPlGH.Paper.Section14StepsWeightLemmaDatum
public import SymPlGH.Paper.Section14StepsWeightChannelLeft
public import SymPlGH.Paper.Section14StepsDisplacementWiresStep4Right
public import SymPlGH.Paper.Section14StepsDisplacementWiresProj

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 14.18 at the datum, both sides (Section 14.6, Lemma 14.18)

The displacement wire `𝕄̂_f` of a weight is a wire of a channel on the matrices: the map of `W E_g` is that of
the conjugate channel of the weight composed with the expectation of the side. So the passage of the other colour
carries it into itself by Step 4, and its projection is realisable.

* `weight_lemma_wire` : Lemma 14.18 on the matrices of one colour wire, for a weight whose channel and conjugate
  channel are channels on the matrices.
* `weight_lemma_right` : for a weight of the right side, read off a displacement wire of the left side.
* `weight_lemma_left` : for a weight of the left side, formed with `Cᵀ`, read off a displacement wire of the right
  side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeightLemmaWires

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight SymPlGH.TwoSorted
open scoped ComplexConjugate ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

/-- **Lemma 14.18 on the matrices of a colour wire**: for a weight `f ≠ 0` whose family `V_y / √n_f` and
conjugate family are channels on the matrices, and the algebra `𝒜` of the side with its least property, there
are `P_Y`, a displacement wire `𝕄̂_f` of a channel on the matrices with its realisable projection and the passage
of the other colour formed with `a, b` carrying it into itself, and `J`, with the identities of Lemma 14.18. -/
theorem weight_lemma_wire {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)]
    {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (finite : FiniteAt D (controlWire D c).matricesWord) (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord side))
    {Cm : Matrix (Fin q) (Fin q) ℂ} {a b : ℤ} (hA : (pw Cm a).IsHadamard) (hB : (pw Cm b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0)
    (hMC : IsMatrixChannel D (controlWire D c) (weightFamily (pw Cm a) (pw Cm b) f))
    (hMC' : IsMatrixChannel D (controlWire D c)
      (weightFamily ((pw Cm a).map conj) ((pw Cm b).map conj) (fun y => conj (f y))))
    {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D c) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D c) A.E)
    (hkap : ∀ N : DisplacementWire A, RealisableOnMatrices (controlWire D c) (sop (fun g => N.W * A.E g)) →
      ∀ yh y g, kap Cm a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ),
      RealisableOnMatrices (controlWire D c) (sop (fun g => N.W * A.E g)) ∧
      (∀ yh y g, kap Cm a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
      RealisableOnMatrices (controlWire D c) (StepsDisplacementFrame.dispProj N) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab Cm a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab Cm a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab Cm a b z x * PYm)) ∧
      (∀ y, Matched (compression N Cm a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw Cm a) (pw Cm b) f y).map conj := by
  have hEM := IsChannel.toMatrix period periodPositive torsion hE
  obtain ⟨m, hm, hrank, Qt, _, _, part, hcard, hE0⟩ :=
    StepsFiveWire.channel_partsM D c period periodPositive torsion finiteN A _ hMC (hleast _ _ hMC)
  have cls : ∀ (N : DisplacementWire A) (Bs : Set (Matrix (Fin q) (Fin q) ℂ)),
      (∀ X, kraus (weightFamily ((pw Cm a).map conj) ((pw Cm b).map conj) (fun y => conj (f y))) X =
        ∑ k : Cls A Bs, N.W * Ep A Bs k * X * Ep A Bs k * N.Wᴴ) →
      RealisableOnMatrices (controlWire D c) (sop (fun g => N.W * A.E g)) := by
    intro N Bs hformN
    have e := StepsCommutant.kraus_compFamily_eq A _ Bs hformN
    rw [← sop_eq_of_kraus e]
    exact (hMC'.comp hEM).real
  obtain ⟨PYm, N, J, h1, h2, h3, h4, h5, h6, h7, -, h9, hformN⟩ := StepsWeightLemmaDatum.weight_lemma_of_normal hA hB
    A hf (hMC.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC)
    (hleast _ _ ((hMC.comp hEM).adj period periodPositive torsion)) m hm hrank part hcard hE0
    (hMC'.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC')
    (hleast _ _ ((hMC'.comp hEM).adj period periodPositive torsion))
    (fun N hformN => hkap N (cls N _ hformN))
  have hS := cls N _ hformN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨PYm, N, J, hS, hkap N hS, StepsDisplacementWiresProj.dispProj_of_sop D c N hS, h1, h2, h3, h4, h5, h6, h7,
    jn f (m : ℝ), ?_, h9⟩
  rw [jn, Complex.ofReal_ne_zero]
  exact inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hm' (nfR_pos f hf))).ne'

theorem map_conj_pwT (had : (blockMatrix D).IsHadamard) (a : ℤ) : (pw Cᵀ a).map conj = pw Cᵀ (-a) := by
  ext x y
  rw [Matrix.map_apply, pw_transpose, pw_transpose, Matrix.transpose_apply, Matrix.transpose_apply,
    StepsWeightRealisable.pw_neg D had a]
  rfl

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

include periodPositive torsion had in
/-- **Lemma 14.18 at the datum, right side** (Lemma 14.18): for a weight `f ≠ 0` of the right side, a product of
right fields at the degree `a - b` whose conjugate is a product of right fields, and the algebra `𝒜` of the left
side: the identities of Lemma 14.18 for a displacement wire `𝕄̂_f` of the left side, read off a channel on the
matrices, which the passage of the right colour formed with `a, b` carries into itself, with its realisable
projection. -/
theorem weight_lemma_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (finite : FiniteAt D (controlWire D lc).matricesWord)
    (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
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
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D lc) A.E) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ),
      RealisableOnMatrices (controlWire D lc) (sop (fun g => N.W * A.E g)) ∧
      (∀ yh y g, kap C a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
      RealisableOnMatrices (controlWire D lc) (StepsDisplacementFrame.dispProj N) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw C a) (pw C b) f y).map conj := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hMC := StepsWeightChannel.isMatrixChannel_weightFamily D periodPositive torsion had leftDivides rightDivides
    lc rc hA hB hf conjMarks hf' grade'
  have hfc : (fun y => conj (f y)) ≠ 0 := fun h => hf (funext fun y => by
    have := congrFun h y; simpa using this)
  have hAc : (pw C (-a)).IsHadamard := by
    rw [← StepsWeightLemmaDatum.map_conj_pw D had]; exact isHadamard_map_conj hA
  have hBc : (pw C (-b)).IsHadamard := by
    rw [← StepsWeightLemmaDatum.map_conj_pw D had]; exact isHadamard_map_conj hB
  have hMC' := StepsWeightChannel.isMatrixChannel_weightFamily D periodPositive torsion had leftDivides rightDivides
    lc rc hAc hBc hfc marks (fun y => by rw [hfm]; simp) (by rw [grade]; congr 1; ring)
  rw [← StepsWeightLemmaDatum.map_conj_pw D had, ← StepsWeightLemmaDatum.map_conj_pw D had] at hMC'
  refine weight_lemma_wire D lc periodPositive torsion finite finiteN hA hB hf hMC hMC' hleast hE
    fun N hN yh y g => ?_
  have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop D periodPositive torsion had positive lc rc
    phasePositive dvd leftDivides rightDivides phaseTorsion ha hb hA hB N hN
  exact StepsOtherPassageChannel.kap_mem_of_normal N hA hB
    (hK.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hK) yh y g

include periodPositive torsion had in
/-- **Lemma 14.18 at the datum, left side** (the mirror of Lemma 14.18): for a weight `f ≠ 0` of the left side,
a product of left fields at the degree `a - b` whose conjugate is a product of left fields, and the algebra `𝒜`
of the right side: the identities of Lemma 14.18 formed with `Cᵀ`, for a displacement wire `𝕄̂_f` of the right
side, read off a channel on the matrices, which the passage of the left colour formed with `a, b` carries into
itself, with its realisable projection. -/
theorem weight_lemma_left (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (finite : FiniteAt D (controlWire D rc).matricesWord)
    (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true))
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
    (hA : (pw Cᵀ a).IsHadamard) (hB : (pw Cᵀ b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (hfm : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))
    {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D rc) A.E) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ),
      RealisableOnMatrices (controlWire D rc) (sop (fun g => N.W * A.E g)) ∧
      (∀ yh y g, kap Cᵀ a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
      RealisableOnMatrices (controlWire D rc) (StepsDisplacementFrame.dispProj N) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm) ∧
      Jᴴ * J = PYm ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm)) ∧
      (∀ x, Matched (compression N Cᵀ a b) (J *ᵥ (PYm *ᵥ Pi.single x 1)) x) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x, elt N (fun g => J g x) = c • (Vm (pw Cᵀ a) (pw Cᵀ b) f x).map conj := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hMC := StepsWeightChannelLeft.isMatrixChannel_weightFamilyL D periodPositive torsion had leftDivides
    rightDivides lc rc hA hB hf conjMarks hf' grade'
  have hfc : (fun y => conj (f y)) ≠ 0 := fun h => hf (funext fun y => by
    have := congrFun h y; simpa using this)
  have hAc : (pw Cᵀ (-a)).IsHadamard := by rw [← map_conj_pwT D had]; exact isHadamard_map_conj hA
  have hBc : (pw Cᵀ (-b)).IsHadamard := by rw [← map_conj_pwT D had]; exact isHadamard_map_conj hB
  have hMC' := StepsWeightChannelLeft.isMatrixChannel_weightFamilyL D periodPositive torsion had leftDivides
    rightDivides lc rc hAc hBc hfc marks (fun y => by rw [hfm]; simp) (by rw [grade]; congr 1; ring)
  rw [← map_conj_pwT D had, ← map_conj_pwT D had] at hMC'
  refine weight_lemma_wire D rc periodPositive torsion finite finiteN hA hB hf hMC hMC' hleast hE
    fun N hN yh y g => ?_
  have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop_right D periodPositive torsion had positive
    lc rc phasePositive dvd leftDivides rightDivides phaseTorsion ha hb hA hB N hN
  exact StepsOtherPassageChannel.kap_mem_of_normal N hA hB
    (hK.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hK) yh y g

end SymPlGH.Paper.StepsWeightLemmaWires
