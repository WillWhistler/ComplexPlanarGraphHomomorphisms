module

public import SymPlGH.Evaluation.Structural.OpenedCupTable
public import SymPlGH.Evaluation.Symmetric.GradeAssembly

/-!
# The code is neutral

See Section 17. The inclusion `T` of the code range into the pair is the bend
of the reader by the cup (`CodeBendReading`; the reader is the adjacent cap). The reader commutes
with the opened projectors, by the action of the code on the strand and the commutativity of its
product (`reader_proj_comm`), and a projector slides around the cup to its inverse label
(`cupTable_inverse`). So `T (1 ⊗ P̂_z) = T (P̂_(z⁻¹) ⊗ 1)` (`bend_slide`), and the total grade of
the pair fixes `T` in grade one and kills it in every other grade (`bend_totalGrade`). Hence the
code range is neutral (`codeRange_neutral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A reader that is an action of a commutative product commutes with the readings at a
point.** -/
theorem reader_comm_of_action {A V : C} (ρ : A ⊗ V ⟶ V) (μ : A ⊗ A ⟶ A) (c : ℂ)
    (hact : μ ▷ V ≫ ρ = c • ((α_ A A V).hom ≫ A ◁ ρ ≫ ρ)) (hcomm : (β_ A A).hom ≫ μ = μ)
    (q : 𝟙_ C ⟶ A) :
    c • (A ◁ ((λ_ V).inv ≫ q ▷ V ≫ ρ) ≫ ρ) = c • (ρ ≫ (λ_ V).inv ≫ q ▷ V ≫ ρ) := by
  have hq : (ρ_ A).inv ≫ A ◁ q ≫ μ = (λ_ A).inv ≫ q ▷ A ≫ μ := by
    conv_lhs => rw [← hcomm]
    rw [← Category.assoc (A ◁ q), BraidedCategory.braiding_naturality_right, Category.assoc,
      ← Category.assoc ((ρ_ A).inv), braiding_tensorUnit_right]
    simp only [Iso.inv_hom_id_assoc]
  have lhs : c • (A ◁ ((λ_ V).inv ≫ q ▷ V ≫ ρ) ≫ ρ) =
      ((ρ_ A).inv ≫ A ◁ q ≫ μ) ▷ V ≫ ρ := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hact,
      Linear.comp_smul, Linear.comp_smul]
    congr 1
    monoidal
  have rhs : c • (ρ ≫ (λ_ V).inv ≫ q ▷ V ≫ ρ) =
      ((λ_ A).inv ≫ q ▷ A ≫ μ) ▷ V ≫ ρ := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hact,
      Linear.comp_smul, Linear.comp_smul]
    congr 1
    calc ρ ≫ (λ_ V).inv ≫ q ▷ V ≫ ρ = (λ_ (A ⊗ V)).inv ≫ (𝟙_ C ◁ ρ ≫ q ▷ V) ≫ ρ := by
          rw [← Category.assoc ρ (λ_ V).inv, leftUnitor_inv_naturality]
          simp only [Category.assoc]
      _ = (λ_ (A ⊗ V)).inv ≫ (q ▷ (A ⊗ V) ≫ A ◁ ρ) ≫ ρ := by rw [whisker_exchange]
      _ = _ := by monoidal
  rw [lhs, rhs, hq]

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
/-- **The bend slides a projector around the cup**: if the cup moves `Q` on the right leg to `P`
on the left leg, and `P` commutes with the reader, then so does the bend of the reader. -/
theorem bend_slide {A V W B : C} (u : B ⟶ A ⊗ W) (ω : W ⟶ V ⊗ V) (ρ : A ⊗ V ⟶ V) (P Q : V ⟶ V)
    (hcup : ω ≫ (V ◁ Q) = ω ≫ (P ▷ V)) (hcomm : A ◁ P ≫ ρ = ρ ≫ P) :
    (u ≫ A ◁ ω ≫ (α_ A V V).inv ≫ ρ ▷ V) ≫ (V ◁ Q) =
      (u ≫ A ◁ ω ≫ (α_ A V V).inv ≫ ρ ▷ V) ≫ (P ▷ V) := by
  simp only [Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hcup, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hcomm, comp_whiskerRight]

variable {ι : Type*} [CommGroup ι] [Fintype ι] [DecidableEq ι]

omit [BraidedCategory C] [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- **A bend that slides every projector to its inverse label lies in total grade one.** -/
theorem bend_totalGrade {A V : C} (T : A ⟶ V ⊗ V) (P : ι → (V ⟶ V))
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)
    (hslide : ∀ z, T ≫ (V ◁ P z) = T ≫ (P z⁻¹ ▷ V)) (b : ι) :
    T ≫ ∑ c, (P c ⊗ₘ P (c⁻¹ * b)) = if b = 1 then T else 0 := by
  have hterm (c : ι) : T ≫ (P c ⊗ₘ P (c⁻¹ * b)) = if b = 1 then T ≫ (P c ▷ V) else 0 := by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, hslide, Category.assoc,
      ← comp_whiskerRight, hmul]
    by_cases hb : b = 1
    · subst hb
      simp
    · have hne : (c⁻¹ * b)⁻¹ ≠ c := by
        intro h
        apply hb
        have := congrArg (fun x => x * c⁻¹) h
        simpa using this
      rw [ite_eq_right hne, ite_eq_right hb, MonoidalPreadditive.zero_whiskerRight,
        Limits.comp_zero]
  rw [Preadditive.comp_sum]
  simp only [hterm]
  split_ifs with hb
  · rw [← Preadditive.comp_sum, ← CategoryTheory.sum_whiskerRight, hsum, id_whiskerRight,
      Category.comp_id]
  · simp

end Generic

namespace CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}

variable (Φ Kin) in
/-- **The inclusion of the code range is the bend of the reader by the cup** (Theorem 17.5:
the reader is the adjacent cap). -/
def CodeBendReading : Prop :=
  @Eq (codeRange Φ Kin ⟶ Φ.strandRange ⊗ Φ.strandRange) (toWord Φ (codeRange Φ Kin))
    ((ρ_ (codeRange Φ Kin)).inv ≫ (codeRange Φ Kin ◁ strandCup Φ) ≫
      (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫ (readerRange Φ Kin ▷ Φ.strandRange))

variable (Φ Kin) in
/-- The inclusion of the code range into the pair. -/
def codeInclRange : codeRange Φ Kin ⟶ Φ.strandRange ⊗ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨Structural.pair⟩) (Y := ⟨Structural.pair⟩) Kin.code Kin.code_mem, by
      change _ ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
      rw [tensorHom_id, id_whiskerRight]
      exact (congrArg (fun x => (codeRange Φ Kin).obj.p ≫ x) (Category.comp_id _)).trans
        (codeRange Φ Kin).obj.idem⟩

/-- The word map of the code range is the code inclusion. -/
theorem toWord_codeRange :
    @Eq (codeRange Φ Kin ⟶ Φ.strandRange ⊗ Φ.strandRange) (toWord Φ (codeRange Φ Kin))
      (codeInclRange Φ Kin) :=
  ObjectProperty.hom_ext _ (Idempotents.Karoubi.hom_ext _ _ rfl)

/-- A bend reading from the inclusion of the code range. -/
theorem codeBendReading_of
    (h : codeInclRange Φ Kin = (ρ_ (codeRange Φ Kin)).inv ≫ (codeRange Φ Kin ◁ strandCup Φ) ≫
      (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫ (readerRange Φ Kin ▷ Φ.strandRange)) :
    CodeBendReading Φ Kin :=
  toWord_codeRange.trans h

variable (Φ Kin) in
/-- **The product of the code is commutative** for the braiding of the ranges (Lemma 17.6). -/
def CodeCommReading : Prop :=
  (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫ mulRange Φ Kin = mulRange Φ Kin

/-- **The product of the code is commutative**: the self-passage fixes the product. -/
theorem codeCommReading_of : CodeCommReading Φ Kin := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp]
  have hb : Φ.rread (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom =
      Φ.passage.c Structural.pair Structural.pair * (Kin.code ⊗ₖ Kin.code) := by
    change Obj.read (((codeRange Φ Kin) ⊗ (codeRange Φ Kin)).obj.p ≫ _) = _
    rw [Obj.read_comp]
    rfl
  rw [hb]
  exact (Matrix.mul_assoc _ _ _).symm.trans Kin.self_mul

variable (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance cnInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance cnInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance cnInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance cnInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

set_option maxHeartbeats 1120000 in
/-- **The reader commutes with the opened projectors** on the component. -/
theorem projC_reader_comm (d : ℕ) (hk : ReaderActionKin (Kin := Kin) d)
    (hcomm : CodeCommReading Φ Kin) (z : K.Point) :
    ((toComponent χ).obj (codeRange Φ Kin) ◁ K.projC χ d z) ≫ K.inComponent χ (readerRange Φ Kin) =
      K.inComponent χ (readerRange Φ Kin) ≫ K.projC χ d z := by
  have h1 := congrArg (K.inComponent χ) hk
  rw [inComponent_map_comp, inComponent_smul, inComponent_map_comp, inComponent_map_comp,
    inComponent_whiskerRight, inComponent_whiskerLeft, inComponent_associator] at h1
  have h2 := congrArg (K.inComponent χ) hcomm
  rw [inComponent_map_comp] at h2
  rw [projC_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  refine reader_comm_of_action (A := (toComponent χ).obj (codeRange Φ Kin)) (V := K.strandC χ)
    (K.inComponent χ (readerRange Φ Kin)) (K.inComponent χ (mulRange Φ Kin)) _ ?_ ?_
    (K.codePointC χ z)
  · exact h1
  · exact h2

/-- The inclusion of the code range into the pair on the component. -/
def codeInclC : K.rc χ (codeRange Φ Kin) ⟶ K.rc χ Φ.strandRange ⊗ K.rc χ Φ.strandRange :=
  K.inC χ (toWord Φ (codeRange Φ Kin))

/-- Under the bend reading, the code inclusion on the component is a bend. -/
theorem codeInclC_bend (hbend : CodeBendReading Φ Kin) :
    K.codeInclC χ = K.inC χ (ρ_ (codeRange Φ Kin)).inv ≫
      K.rc χ (codeRange Φ Kin) ◁ K.inC χ (strandCup Φ) ≫
        K.inC χ (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫
          K.inC χ (readerRange Φ Kin) ▷ K.rc χ Φ.strandRange := by
  have e2 : K.inC χ ((ρ_ (codeRange Φ Kin)).inv ≫ (codeRange Φ Kin ◁ strandCup Φ) ≫
      (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫ (readerRange Φ Kin ▷ Φ.strandRange)) =
      K.inC χ (ρ_ (codeRange Φ Kin)).inv ≫ K.rc χ (codeRange Φ Kin) ◁ K.inC χ (strandCup Φ) ≫
        K.inC χ (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫
          K.inC χ (readerRange Φ Kin) ▷ K.rc χ Φ.strandRange := by
    rw [inC_comp, inC_comp, inC_comp, inC_whiskerLeft, inC_whiskerRight]
    rfl
  exact (congrArg (K.inC χ) hbend).trans e2

/-- **The inclusion of the code slides every projector to its inverse label.** -/
theorem codeInclC_slide [Group K.Point] (d : ℕ) (hk : ReaderActionKin (Kin := Kin) d)
    (hcomm : CodeCommReading Φ Kin) (hbend : CodeBendReading Φ Kin)
    (cupSlide : ∀ z, K.inC χ (strandCup Φ) ≫ (K.rc χ Φ.strandRange ◁ K.projC χ d z) =
      K.inC χ (strandCup Φ) ≫ (K.projC χ d z⁻¹ ▷ K.rc χ Φ.strandRange)) (z : K.Point) :
    K.codeInclC χ ≫ (K.rc χ Φ.strandRange ◁ K.projC χ d z) =
      K.codeInclC χ ≫ (K.projC χ d z⁻¹ ▷ K.rc χ Φ.strandRange) := by
  rw [K.codeInclC_bend χ hbend]
  exact bend_slide _ _ _ (K.projC χ d z⁻¹) (K.projC χ d z) (cupSlide z)
    (K.projC_reader_comm χ d hk hcomm z⁻¹)

/-- **The code range is neutral** (for Lemma 17.16): its total grade is the identity of the group. -/
theorem codeRange_neutral_of_slide [CommGroup K.Point] (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d) (hk : ReaderActionKin (Kin := Kin) d)
    (hcomm : CodeCommReading Φ Kin) (hbend : CodeBendReading Φ Kin)
    (cupSlide : ∀ z, K.inC χ (strandCup Φ) ≫ (K.rc χ Φ.strandRange ◁ K.projC χ d z) =
      K.inC χ (strandCup Φ) ≫ (K.projC χ d z⁻¹ ▷ K.rc χ Φ.strandRange)) :
    RangeNeutral (K := K) (χ := χ) (fun a => K.projC χ d a) (codeRange Φ Kin) := by
  apply rangeNeutral_of_idempotent
  intro b
  have hp : K.inComponent χ (fromWord Φ (codeRange Φ Kin)) ≫ K.inComponent χ (toWord Φ (codeRange Φ Kin)) =
      genQ K χ (A := (codeRange Φ Kin).obj.X.word) (B := (codeRange Φ Kin).obj.X.word)
        (codeRange Φ Kin).obj.p := by
    rw [OpenedGrades.inComponent_comp, fromWord_toWord]
    rfl
  have hW : totalGrade (eQ K χ) (fun a => K.projC χ d a) (codeRange Φ Kin).obj.X.word b =
      ∑ c, (K.projC χ d c ⊗ₘ K.projC χ d (c⁻¹ * b)) := by
    change 𝟙 _ ≫ (∑ c, K.projC χ d c ⊗ₘ K.projC χ d (c⁻¹ * b)) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hT := bend_totalGrade (K.codeInclC χ) (fun a => K.projC χ d a) (projC_mul K χ d hd hm)
      (projC_sum K χ d hd hu) (K.codeInclC_slide χ d hk hcomm hbend cupSlide) b
  rw [← hp, hW]
  calc (K.inComponent χ (fromWord Φ (codeRange Φ Kin)) ≫ K.codeInclC χ) ≫
        ∑ c, (K.projC χ d c ⊗ₘ K.projC χ d (c⁻¹ * b)) =
        K.inComponent χ (fromWord Φ (codeRange Φ Kin)) ≫ (K.codeInclC χ ≫
          ∑ c, (K.projC χ d c ⊗ₘ K.projC χ d (c⁻¹ * b))) := Category.assoc _ _ _
    _ = _ := by
        erw [hT]
        by_cases hb : b = 1
        · simp only [hb, ite_true]
          rfl
        · simp only [hb, ite_false]
          exact Limits.comp_zero

/-- **The code range is neutral** under the group law of the fusion table (Lemma 17.16), from
the cup table. -/
theorem codeRange_neutral [CommGroup K.Point] {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
    (L : CodeLibrary Φ Kin copy_mem) (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d) (closure : K.OpenedClosure χ d)
    (cupVacuum : CupVacuumReading (Kin := Kin))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))
    (vacuum : K.OpenedVacuum χ unit_mem d K.vac)
    (cupCopy : CupCopyReading (Φ := Φ) unit_mem copy_mem)
    (off : ∀ a b c, c ≠ a * b →
      K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0)
    (hvac : K.vac = 1) (hk : ReaderActionKin (Kin := Kin) d) (hbend : CodeBendReading Φ Kin) :
    RangeNeutral (K := K) (χ := χ) (fun a => K.projC χ d a) (codeRange Φ Kin) :=
  K.codeRange_neutral_of_slide χ d hd hm hu hk codeCommReading_of hbend (fun z => by
    have h := K.cupTable_inverse χ L hc d hd hm hu closure cupVacuum unit_mem vacuum cupCopy off
      hvac z⁻¹
    rw [inv_inv] at h
    exact h.symm)

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
