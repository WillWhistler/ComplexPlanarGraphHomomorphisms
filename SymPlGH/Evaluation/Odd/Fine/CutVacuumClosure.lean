module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumRange
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure
public import SymPlGH.Evaluation.Symmetric.FrobeniusClosureTrace

/-!
# The block facts of the vacuum of a cut from the traces of its fibre (Lemma 15.17)

Lemma 15.17 (the block units of squared norm `d_B`, the centre projection `Z`, the form
of the vacuum being the standard trace; the grades move the blocks; the cut of the lift by a block
unit; the super fibre `ω` and its positive bends).

The vacuum of a cut is a special dagger Frobenius algebra `V` of the symmetric family, written on the host by the
injective multiplicative reading `f ↦ R(f)` (`vacuumReading`), with the product `vacMul`, the unit `vacUnit`, and
its separability morphism read as `vacZ` (`reading_sepMor`). With equal closures of the strand cups
(`CupClosures`) its unit has the standard norm in a super fibre `ω` (`vacuum_unitNorm`), so:

* the two positive closures of the cup of `V` agree (`vacuum_closures`) and are `Tr ω(f)`
  (`UnitarySuperFibre.closure_eq_trace`); read on the host, the closures of `R(f)` by the cup
  `vacUnit vacMul^*` on its two legs are `Tr ω(f)` (`closure_reading`);
* the centre projection of `V` is idempotent and fixes the unit (`UnitarySuperFibre.sepMor_idem_unit`), and so is
  `vacZ` on the host (`vacZ_idem`, `vacUnit_vacZ`); a map of the host central for the product on both sides and
  natural for the self-passage commutes with `vacZ` (`comp_vacZ_comm`);
* for projections `Q_i` of the host commuting with `vacZ`, central for the product on both sides, with
  `η Q_i η^*` a nonzero real multiple of the identity, whose sum is the reading of an endomorphism `ℓ` of `V` with
  `Tr ω(Z ℓ) = |ι|`, the two block facts hold with the `d_B` of any range vacuum written with the maps of the host
  (`blockCut_of_count`, from `RangeCentre.blockCut_of_closures`), such as the one of `exists_vacuumRangeCentre`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- The cup of a range passage absorbs the range projection on the second leg. -/
private theorem cup_tensor_proj {H : C} (B : RangePassage D H) {Y : C} (g : H ⟶ H) (k : H ⊗ H ⟶ Y) :
    (B.unit ≫ D.adjoint B.mul) ≫ (g ⊗ₘ B.e) ≫ k = (B.unit ≫ D.adjoint B.mul) ≫ (g ▷ H) ≫ k := by
  simp only [MonoidalCategory.tensorHom_def', Category.assoc]
  rw [← Category.assoc (D.adjoint B.mul) (H ◁ B.e), B.adjoint_mul_whiskerLeft]

/-- The cup of a range passage absorbs the range projection on the first leg. -/
private theorem cup_proj_tensor {H : C} (B : RangePassage D H) {Y : C} (g : H ⟶ H) (k : H ⊗ H ⟶ Y) :
    (B.unit ≫ D.adjoint B.mul) ≫ (B.e ⊗ₘ g) ≫ k = (B.unit ≫ D.adjoint B.mul) ≫ (H ◁ g) ≫ k := by
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← Category.assoc (D.adjoint B.mul) (B.e ▷ H), B.adjoint_mul_whiskerRight]

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K) (rows : ∀ X : C, D.toComplexDagger.RowState X)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (ω : UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) Cr.vacDagger)

include ω in
/-- **The two positive closures of the cup of the vacuum agree** (Lemma 15.17): its unit has the standard norm in
the fibre. -/
theorem vacuum_closures (hclos : Cr.CupClosures)
    (f : (Cr.vacuumPassage rows fin).obj ⟶ (Cr.vacuumPassage rows fin).obj) :
    frobeniusCup Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫
        ((Cr.vacuumPassage rows fin).obj ◁ f) ≫
          Cr.vacDagger.adjoint (frobeniusCup Cr.vacDagger (Cr.vacuumPassage rows fin).mul
            (Cr.vacuumPassage rows fin).unit) =
      frobeniusCup Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫
        (f ▷ (Cr.vacuumPassage rows fin).obj) ≫
          Cr.vacDagger.adjoint (frobeniusCup Cr.vacDagger (Cr.vacuumPassage rows fin).mul
            (Cr.vacuumPassage rows fin).unit) :=
  ω.closure_of_unitNorm (Cr.vacuumPassage rows fin).mul_assoc (Cr.vacuumPassage rows fin).unit_mul
    (Cr.vacuumPassage rows fin).mul_unit (Cr.vacuumPassage rows fin).special (Cr.vacuumPassage rows fin).frobenius
    (Cr.vacuum_unitNorm rows fin ω hclos) f

/-- **The closures of the reading of an endomorphism of the vacuum are its trace in the fibre** (Lemma 15.17): on the
host, the closures of `R(f)` by the cup `vacUnit vacMul^*` on its two legs are `Tr ω(f)`. -/
theorem closure_reading (hclos : Cr.CupClosures)
    (f : (Cr.vacuumPassage rows fin).obj ⟶ (Cr.vacuumPassage rows fin).obj) :
    frobeniusClosure D K.vacMul K.vacUnit (Cr.vacuumReading rows fin f) = (ω.map f).trace • 𝟙 (𝟙_ C) ∧
      frobeniusClosureRight D K.vacMul K.vacUnit (Cr.vacuumReading rows fin f) =
        (ω.map f).trace • 𝟙 (𝟙_ C) := by
  have hT := ω.closure_eq_trace (Cr.vacuumPassage rows fin).unit_mul (Cr.vacuumPassage rows fin).mul_unit
    (Cr.vacuumPassage rows fin).frobenius (Cr.vacuum_closures rows fin ω hclos) f
  have hTR := (Cr.vacuum_closures rows fin ω hclos f).trans hT
  -- the closures of the vacuum read on the host
  have eL : ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) ≫
      (Cr.vacuumReading rows fin f ⊗ₘ K.vacE) ≫
        D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) =
      (ω.map f).trace • 𝟙 (𝟙_ C) := congrArg (fun g => rangeUnd (und g)) hT
  have eR : ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) ≫
      (K.vacE ⊗ₘ Cr.vacuumReading rows fin f) ≫
        D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) =
      (ω.map f).trace • 𝟙 (𝟙_ C) := congrArg (fun g => rangeUnd (und g)) hTR
  -- the cup of the host absorbs the vacuum projection
  have kL : ∀ F : K.hostObj ⟶ K.hostObj,
      ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) ≫
        (F ⊗ₘ K.vacE) ≫
          D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) =
        frobeniusClosure D K.vacMul K.vacUnit F := by
    intro F
    have h1 := cup_tensor_proj (Cr.vacuumRangePassage rows fin) F
      (D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul))
    rw [Cr.vacuumRangePassage_e rows fin] at h1
    rw [h1, Cr.vacuumRangePassage_unit rows fin, Cr.vacuumRangePassage_mul rows fin]
    rfl
  have kR : ∀ F : K.hostObj ⟶ K.hostObj,
      ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) ≫
        (K.vacE ⊗ₘ F) ≫
          D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul) =
        frobeniusClosureRight D K.vacMul K.vacUnit F := by
    intro F
    have h1 := cup_proj_tensor (Cr.vacuumRangePassage rows fin) F
      (D.adjoint ((Cr.vacuumRangePassage rows fin).unit ≫ D.adjoint (Cr.vacuumRangePassage rows fin).mul))
    rw [Cr.vacuumRangePassage_e rows fin] at h1
    rw [h1, Cr.vacuumRangePassage_unit rows fin, Cr.vacuumRangePassage_mul rows fin]
    rfl
  exact ⟨(kL _).symm.trans eL, (kR _).symm.trans eR⟩

include rows fin ω in
/-- **The centre projection of the host vacuum is idempotent** (Lemma 15.17). -/
theorem vacZ_idem (hclos : Cr.CupClosures) : Cr.vacZ ≫ Cr.vacZ = Cr.vacZ := by
  have h := (ω.sepMor_idem_unit (Cr.vacuumPassage rows fin).mul_assoc (Cr.vacuumPassage rows fin).unit_mul
    (Cr.vacuumPassage rows fin).mul_unit (Cr.vacuumPassage rows fin).special (Cr.vacuumPassage rows fin).frobenius
    (Cr.vacuum_unitNorm rows fin ω hclos)).1
  calc Cr.vacZ ≫ Cr.vacZ
      = Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
          (Cr.vacuumPassage rows fin).unit) ≫ Cr.vacuumReading rows fin (sepMor Cr.vacDagger
            (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit) := by
        rw [Cr.reading_sepMor]
    _ = Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
          (Cr.vacuumPassage rows fin).unit ≫ sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
            (Cr.vacuumPassage rows fin).unit) := (Cr.vacuumReading_comp rows fin _ _).symm
    _ = Cr.vacuumReading rows fin (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul
          (Cr.vacuumPassage rows fin).unit) := congrArg (Cr.vacuumReading rows fin) h
    _ = Cr.vacZ := Cr.reading_sepMor rows fin

include rows fin ω in
/-- **The centre projection of the host vacuum fixes its unit** (Lemma 15.17). -/
theorem vacUnit_vacZ (hclos : Cr.CupClosures) : K.vacUnit ≫ Cr.vacZ = K.vacUnit := by
  have h := (ω.sepMor_idem_unit (Cr.vacuumPassage rows fin).mul_assoc (Cr.vacuumPassage rows fin).unit_mul
    (Cr.vacuumPassage rows fin).mul_unit (Cr.vacuumPassage rows fin).special (Cr.vacuumPassage rows fin).frobenius
    (Cr.vacuum_unitNorm rows fin ω hclos)).2
  have h2 : (Cr.vacuumRangePassage rows fin).unit ≫ Cr.vacuumReading rows fin
      (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit) =
        (Cr.vacuumRangePassage rows fin).unit :=
    congrArg (fun g => rangeUnd (und g)) h
  rwa [Cr.reading_sepMor, Cr.vacuumRangePassage_unit] at h2

include rows fin ω in
/-- **The block facts of the vacuum of a cut from the count of its fibre** (Lemma 15.17): let `V` be a
range vacuum on the host with the product, unit and self-passage of the host, and `Q_i` projections of the host
commuting with `Z = vacZ`, central for the product on both sides, with `η Q_i η^*` a nonzero real multiple of the
identity for the unit `η` of the host. If `∑ Q_i` is the reading of an endomorphism `ℓ` of the vacuum with
`Tr ω(Z ℓ) = |ι|`, then `Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and `η Q_i η^* = d_B` for the dimension `d_B` of `V`. -/
theorem blockCut_of_count (V : RangeCentre D K.hostObj) (hVm : V.mul = K.vacMul) (hVu : V.unit = K.vacUnit)
    (hVs : V.self = Cr.vacSelf) (hclos : Cr.CupClosures)
    {ι : Type} [Fintype ι] (Q : ι → (K.hostObj ⟶ K.hostObj)) (hQQ : ∀ i, Q i ≫ Q i = Q i)
    (hQs : ∀ i, D.adjoint (Q i) = Q i) (hQZ : ∀ i, Q i ≫ Cr.vacZ = Cr.vacZ ≫ Q i)
    (hzl : ∀ i, (Q i ▷ K.hostObj) ≫ K.vacMul = K.vacMul ≫ Q i)
    (hzr : ∀ i, (K.hostObj ◁ Q i) ≫ K.vacMul = K.vacMul ≫ Q i)
    (b : ι → ℝ) (hb0 : ∀ i, b i ≠ 0)
    (hb : ∀ i, K.vacUnit ≫ Q i ≫ D.adjoint K.vacUnit = (b i : ℂ) • 𝟙 (𝟙_ C))
    (ℓ : (Cr.vacuumPassage rows fin).obj ⟶ (Cr.vacuumPassage rows fin).obj)
    (hℓ : Cr.vacuumReading rows fin ℓ = ∑ i, Q i)
    (hcount : (ω.map (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫
      ℓ)).trace = Fintype.card ι) (i : ι) :
    Q i ≫ Cr.vacZ ≫ Q i = ((V.dB : ℂ))⁻¹ • (D.adjoint (K.vacUnit ≫ Q i) ≫ K.vacUnit ≫ Q i) ∧
      K.vacUnit ≫ Q i ≫ D.adjoint K.vacUnit = (V.dB : ℂ) • 𝟙 (𝟙_ C) := by
  have hZ : sepMorW D V.mul V.unit V.self = Cr.vacZ := by
    rw [hVm, hVu, hVs]
    rfl
  obtain ⟨hcl, -⟩ := Cr.closure_reading rows fin ω hclos
    (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫ ℓ)
  have hRZ : Cr.vacuumReading rows fin
      (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫ ℓ) =
        Cr.vacZ ≫ ∑ i, Q i :=
    (Cr.vacuumReading_comp rows fin _ ℓ).trans
      (congrArg₂ (fun a b : K.hostObj ⟶ K.hostObj => a ≫ b) (Cr.reading_sepMor rows fin) hℓ)
  have hcard : ((ω.map (sepMor Cr.vacDagger (Cr.vacuumPassage rows fin).mul (Cr.vacuumPassage rows fin).unit ≫
      ℓ)).trace) • 𝟙 (𝟙_ C) = (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C) :=
    congrArg (fun a : ℂ => a • 𝟙 (𝟙_ C)) hcount
  have hcl' : frobeniusClosure D K.vacMul K.vacUnit (Cr.vacZ ≫ ∑ i, Q i) = (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C) :=
    (congrArg (frobeniusClosure D K.vacMul K.vacUnit) hRZ).symm.trans (hcl.trans hcard)
  have key := V.blockCut_of_closures rows (by rw [hZ]; exact Cr.vacZ_idem rows fin ω hclos)
    (by rw [hZ, hVu]; exact Cr.vacUnit_vacZ rows fin ω hclos) Q hQQ hQs
    (fun i => by rw [hZ]; exact hQZ i) (fun i => by rw [hVm]; exact hzl i) (fun i => by rw [hVm]; exact hzr i)
    b hb0 (fun i => by rw [hVu]; exact hb i) (by rw [hZ, hVm, hVu]; exact hcl') i
  rw [hZ, hVu] at key
  exact key

end VacuumCrossings

end SymPlGH.Evaluation.Odd.Fine
