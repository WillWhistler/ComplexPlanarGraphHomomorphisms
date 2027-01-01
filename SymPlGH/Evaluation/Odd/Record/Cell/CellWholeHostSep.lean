module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The separability map of the uncut host code of the cell (Lemma 15.17)

Lemma 15.17 (`m (1 ⊗ Z) m^* = d_B⁻¹`), Lemma 15.17 (the projection onto the centre is
self-adjoint), Lemma 15.16.

For the uncut host of the cell (`wholeHostCode`), with the unscaled product `μ₀` and unit `u₀` and the self-passage of
the host, the separability map is self-adjoint (`wholeHost_sepMorW_adjoint`) and its column is `(ā a)⁻² d_B⁻¹`
(`wholeHost_sepMorW_column`), `a` the scale of the product: the laws of the range vacuum of the host at the
projection `1` (`cellHostRange`), with the scales taken out of the separability map (`sepMorW_smul_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The separability map of the unscaled host -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

/-- **At the projection `1` the separability map formed with the projection is the separability map.** -/
theorem sepMorW_cut_id {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (d : MonoidalDagger C) {H : C} (m : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (E : H ⟶ H) (hE : E = 𝟙 H)
    (c : H ⊗ H ⟶ H ⊗ H) :
    (λ_ H).inv ≫ ((η ≫ d.adjoint m) ⊗ₘ E) ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ (((E ⊗ₘ E) ≫ c ≫ (E ⊗ₘ E)) ≫ m)) ≫ m =
      sepMorW d m η c := by
  subst hE
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rfl

/-- The scale `b ā a a` of a separability map is `ā a` when `a b = 1`. -/
theorem sepScale_eq_of_mul_eq_one {a b : ℂ} (hab : a * b = 1) :
    b * (starRingEnd ℂ) a * a * a = (starRingEnd ℂ) a * a := by
  linear_combination ((starRingEnd ℂ) a * a) * hab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}

namespace LiftCentres

variable (L : LiftCentres real ru X hru fix hut law V symm (𝟙 _))

include L in
/-- **The separability map of the host is the scaled separability map of the unscaled host**: the scale
`b ā a a`, `a`, `b` the scales of the product and the unit. -/
theorem liftHost_sepMorW (c : (liftHost real ru X hru fix hut law V symm).obj ⊗
      (liftHost real ru X hru fix hut law V symm).obj ⟶ (liftHost real ru X hru fix hut law V symm).obj ⊗
      (liftHost real ru X hru fix hut law V symm).obj) :
    sepMorW (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).mul
        (liftHost real ru X hru fix hut law V symm).unit c =
      ((RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) *
          (starRingEnd ℂ) (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
          (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
          (RangeClosure.k (V true).s * RangeClosure.k (V false).s)) •
        sepMorW (AWords.dagger d (lobj X)) (liftHostMul₀ real ru X hru fix hut law V symm)
          (liftHostUnit₀ real ru X hru fix hut law V symm) c := by
  rw [liftHost_mul_eq real ru X hru fix hut law V symm, liftHost_unit_eq real ru X hru fix hut law V symm]
  exact Chains.sepMorW_smul_smul _ _ _ _ _

include L in
/-- **The separability map of the unscaled host is self-adjoint** (Lemma 15.17): the scale `ā a` of the separability
map of the host is real and nonzero. -/
theorem sepMorW₀_adjoint
    (hab : (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
      (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) = 1) :
    (AWords.dagger d (lobj X)).adjoint (sepMorW (AWords.dagger d (lobj X))
        (liftHostMul₀ real ru X hru fix hut law V symm) (liftHostUnit₀ real ru X hru fix hut law V symm)
        (liftHost real ru X hru fix hut law V symm).self.map) =
      sepMorW (AWords.dagger d (lobj X)) (liftHostMul₀ real ru X hru fix hut law V symm)
        (liftHostUnit₀ real ru X hru fix hut law V symm) (liftHost real ru X hru fix hut law V symm).self.map := by
  set a := RangeClosure.k (V true).s * RangeClosure.k (V false).s
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hne : (starRingEnd ℂ) a * a ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr ha) ha
  have hr : (starRingEnd ℂ) ((starRingEnd ℂ) a * a) = (starRingEnd ℂ) a * a := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  have h := L.centre_adjoint_one
  rw [L.liftHost_sepMorW, map_smulₛₗ, sepScale_eq_of_mul_eq_one hab, hr] at h
  calc _ = ((starRingEnd ℂ) a * a)⁻¹ • (((starRingEnd ℂ) a * a) • (AWords.dagger d (lobj X)).adjoint
        (sepMorW (AWords.dagger d (lobj X)) (liftHostMul₀ real ru X hru fix hut law V symm)
          (liftHostUnit₀ real ru X hru fix hut law V symm) (liftHost real ru X hru fix hut law V symm).self.map)) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [h, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **The column of the separability map of the unscaled host** (Lemma 15.17): `(ā a)⁻² d_B⁻¹` times the
identity. -/
theorem sepMorW₀_column
    (hab : (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
      (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) = 1) :
    (AWords.dagger d (lobj X)).adjoint (liftHostMul₀ real ru X hru fix hut law V symm) ≫
        ((liftHost real ru X hru fix hut law V symm).obj ◁ sepMorW (AWords.dagger d (lobj X))
          (liftHostMul₀ real ru X hru fix hut law V symm) (liftHostUnit₀ real ru X hru fix hut law V symm)
          (liftHost real ru X hru fix hut law V symm).self.map) ≫ liftHostMul₀ real ru X hru fix hut law V symm =
      ((((starRingEnd ℂ) (RangeClosure.k (V true).s * RangeClosure.k (V false).s) *
          (RangeClosure.k (V true).s * RangeClosure.k (V false).s)) ^ 2)⁻¹ * ((L.dB : ℂ))⁻¹) • 𝟙 _ := by
  set a := RangeClosure.k (V true).s * RangeClosure.k (V false).s
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hne : ((starRingEnd ℂ) a * a) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero ((map_ne_zero _).mpr ha) ha)
  set Xc := (AWords.dagger d (lobj X)).adjoint (liftHostMul₀ real ru X hru fix hut law V symm) ≫
    ((liftHost real ru X hru fix hut law V symm).obj ◁ sepMorW (AWords.dagger d (lobj X))
      (liftHostMul₀ real ru X hru fix hut law V symm) (liftHostUnit₀ real ru X hru fix hut law V symm)
      (liftHost real ru X hru fix hut law V symm).self.map) ≫ liftHostMul₀ real ru X hru fix hut law V symm
  have h : (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).mul ≫
      ((liftHost real ru X hru fix hut law V symm).obj ◁ sepMorW (AWords.dagger d (lobj X))
        (liftHost real ru X hru fix hut law V symm).mul (liftHost real ru X hru fix hut law V symm).unit
        (liftHost real ru X hru fix hut law V symm).self.map) ≫ (liftHost real ru X hru fix hut law V symm).mul =
      (((L.dB : ℝ) : ℂ))⁻¹ • 𝟙 _ := L.wholeCentre.centre_column
  have hL : (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).mul ≫
      ((liftHost real ru X hru fix hut law V symm).obj ◁ sepMorW (AWords.dagger d (lobj X))
        (liftHost real ru X hru fix hut law V symm).mul (liftHost real ru X hru fix hut law V symm).unit
        (liftHost real ru X hru fix hut law V symm).self.map) ≫ (liftHost real ru X hru fix hut law V symm).mul =
      (((starRingEnd ℂ) a * a) ^ 2) • Xc := by
    rw [L.liftHost_sepMorW, sepScale_eq_of_mul_eq_one hab, liftHost_mul_eq real ru X hru fix hut law V symm]
    simp only [map_smulₛₗ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, Xc]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    ring
  rw [hL, Complex.ofReal_natCast] at h
  calc Xc = (((starRingEnd ℂ) a * a) ^ 2)⁻¹ • ((((starRingEnd ℂ) a * a) ^ 2) • Xc) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [h, smul_smul]

end LiftCentres

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.CentresOneY Notation.EActY Notation.Mul₀Y_3 Notation.Unit₀Y_3


open SymPlGH.Evaluation.Symmetric (sepMorW)

open scoped Notation.HRY Notation.AWdY

/-- The host scale is nonzero. -/
theorem hostScaleA_ne : hostScaleA Y ≠ 0 := left_ne_zero_of_mul_eq_one (hostScale_ab Y)

/-- The product of the range vacuum of the host is the scaled unscaled product. -/
theorem hostRange_mul_eq : (HRY).mul = hostScaleA Y • Mul₀Y :=
  Detectors.Alpha.liftHost_mul_eq (D := ExtY) (S := (ExtY).side) (side := id) (fun k => ((URealY) k).toReal)
    (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY) Y.symm

/-- The unit of the range vacuum of the host is the scaled unscaled unit. -/
theorem hostRange_unit_eq : (HRY).unit = hostScaleB Y • Unit₀Y :=
  Detectors.Alpha.liftHost_unit_eq (D := ExtY) (S := (ExtY).side) (side := id) (fun k => ((URealY) k).toReal)
    (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY) Y.symm

/-- **The separability map of the uncut host code is self-adjoint** (Lemma 15.17). -/
theorem wholeHost_sepMorW_adjoint :
    (AWdY).adjoint (sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) = sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self := by
  have h := Detectors.Alpha.LiftCentres.sepMorW₀_adjoint (CentresOneY) (hostScale_ab Y)
  exact h

/-- **The column of the separability map of the uncut host code** (Lemma 15.17): `(ā a)⁻² d_B⁻¹` times the identity. -/
theorem wholeHost_sepMorW_column :
    (AWdY).adjoint (Mul₀Y) ≫ ((HostY).obj ◁ sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) ≫ Mul₀Y =
      ((((starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y) ^ 2)⁻¹ * (((hostDB Y : ℕ) : ℂ))⁻¹) • 𝟙 _ := by
  have h := Detectors.Alpha.LiftCentres.sepMorW₀_column (CentresOneY) (hostScale_ab Y)
  exact h

/-- **At the projection `1` the separability map formed with the projection is the separability map.** -/
theorem wholeHost_sepCut_eq (S : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj ⊗ (HostY).obj) :
    (λ_ (HostY).obj).inv ≫ ((Unit₀Y ≫ (AWdY).adjoint (Mul₀Y)) ⊗ₘ (HRY).e) ≫ (α_ _ _ _).hom ≫
        ((HRY).e ⊗ₘ ((((HRY).e ⊗ₘ (HRY).e) ≫ S ≫ ((HRY).e ⊗ₘ (HRY).e)) ≫ Mul₀Y)) ≫ Mul₀Y =
      sepMorW (AWdY) (Mul₀Y) (Unit₀Y) S :=
  Detectors.Alpha.sepMorW_cut_id (AWdY) (Mul₀Y) (Unit₀Y) (HRY).e (wholeHostCode_e Y) S

end SymPlGH.Evaluation.Odd.Record.RNatCell
