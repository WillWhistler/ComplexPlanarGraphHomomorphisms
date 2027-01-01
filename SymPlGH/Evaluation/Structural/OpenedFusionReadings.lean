module

public import SymPlGH.Evaluation.Structural.OpenedFusionTable
public import SymPlGH.Evaluation.Structural.PointInsertion

/-!
# Readings of the fusion table on the component

Theorem 17.5 and Lemma 17.15. The opened projectors are
`P̂_a = √d (q_a ⊗ 1) ρ` for the opened point `q_a : 1 → K` carried to the code range
(`projC_eq`), and the counit reads one at every opened point (`codePointC_counit`). The vacuum
projector is old (`projC_vac_eq`). So identities of maps of ranges with the code legs on one
side become identities on the component: the vacuum row (`vacuumRow_of`), the symmetry of the
vacuum projector under the cup (`cupVacuum_of`), the Frobenius identity of COPY (`frobenius_of`)
and the bent row (`bentRow_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

/-- The vacuum reading of the strand, `λ⁻¹ (e_0 ⊗ 1) ρ`. -/
def vacuumReader {F₁ : Decision.Spaces.Alphabet Unit} {Φ : Decision.Spaces.TypedFamily F₁}
    (Kin : Structural.CodeOpeningInput Φ.passage) : Φ.strandRange ⟶ Φ.strandRange :=
  (λ_ Φ.strandRange).inv ≫ (pointRange Φ Kin ▷ Φ.strandRange) ≫ readerRange Φ Kin

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance frInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance frInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance frInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance frInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- A range as an object of the component. -/
abbrev rc (X : Φ.Ranges) : K.Component χ :=
  (toComponent χ).obj ((inclusion (centralImage K.J) K.fib).obj X)

/-- A map of ranges as an arrow of the component between `rc` objects. -/
abbrev inC {X Y : Φ.Ranges} (f : X ⟶ Y) : K.rc χ X ⟶ K.rc χ Y :=
  (toComponent χ).map ((inclusion (centralImage K.J) K.fib).map f)

/-- The opened point `q_a : 1 → K` on the component, carried to the code range. -/
def codePointC (a : K.Point) : 𝟙_ (K.Component χ) ⟶ (toComponent χ).obj (codeRange Φ Kin) :=
  (toComponent χ).map ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from
    (centralImage K.J).obj K.code)) ≫ (inclusion (centralImage K.J) K.fib).map K.codeIso.hom)

set_option maxHeartbeats 800000 in
/-- **The opened projector through the code range**: `P̂_a = √d (q_a ⊗ 1) ρ`. -/
theorem projC_eq (d : ℕ) (a : K.Point) :
    K.projC χ d a = ((Real.sqrt d : ℝ) : ℂ) • ((λ_ (K.strandC χ)).inv ≫
      (K.codePointC χ a ▷ K.strandC χ) ≫ K.inComponent χ (readerRange Φ Kin)) := by
  have hr : (inclusion (centralImage K.J) K.fib).map K.reader =
      ((inclusion (centralImage K.J) K.fib).map K.codeIso.hom ▷ K.openedStrand) ≫
        (inclusion (centralImage K.J) K.fib).map (readerRange Φ Kin) := by
    rw [K.reader_real, Functor.map_comp]
    congr 1
    exact (rightWhisker_source (I := centralImage K.J) (F := K.fib) _ _).symm
  have ho : K.openedProjector d a = ((Real.sqrt d : ℝ) : ℂ) • ((λ_ K.openedStrand).inv ≫
      (((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ≫
        (inclusion (centralImage K.J) K.fib).map K.codeIso.hom) ▷ K.openedStrand) ≫
          (inclusion (centralImage K.J) K.fib).map (readerRange Φ Kin)) := by
    unfold openedProjector
    erw [hr]
    refine congrArg (((Real.sqrt d : ℝ) : ℂ) • ·) ?_
    refine congrArg ((λ_ K.openedStrand).inv ≫ ·) ?_
    erw [comp_whiskerRight, Category.assoc]
    rfl
  unfold projC
  rw [ho]
  erw [CategoryTheory.Functor.map_smul]
  refine congrArg (((Real.sqrt d : ℝ) : ℂ) • ·) ?_
  erw [Functor.map_comp, Functor.map_comp]
  rfl

/-- **The counit reads one at every opened point.** -/
theorem codePointC_counit (a : K.Point) :
    K.codePointC χ a ≫ K.inComponent χ (Φ.rangeDagger.adjoint (unitRange Φ Kin)) = 𝟙 _ := by
  have e : ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ≫
      (inclusion (centralImage K.J) K.fib).map
        (K.codeIso.hom ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin))) = 𝟙 (𝟙_ K.Opened₁) := by
    change CompactOpening.comp (of K.code (ρ_ _).hom (K.point a)) (source _) =
      source (𝟙 (𝟙_ Φ.Ranges))
    rw [comp_of_source, ← K.of_counit (𝟙_ Φ.Ranges) a]
    congr 1
    rw [← rightUnitor_naturality, unitors_equal]
  unfold codePointC inComponent
  erw [← Functor.map_comp, Category.assoc, ← Functor.map_comp, e]
  exact (toComponent χ).map_id _

/-- Passing to the component preserves scalar multiples. -/
theorem inComponent_smul {X Y : Φ.Ranges} (c : ℂ) (f : X ⟶ Y) :
    K.inComponent χ (c • f) = c • K.inComponent χ f := by
  unfold inComponent
  change (toComponent χ).map (source (c • f)) = _
  rw [source_smul]
  erw [CategoryTheory.Functor.map_smul]
  rfl

/-- The vacuum code point on the component is the point range. -/
theorem codePointC_vac : K.codePointC χ K.vac = K.inComponent χ (pointRange Φ Kin) := by
  unfold codePointC inComponent
  rw [openedPoint_vac]
  congr 1
  change CompactOpening.comp (source _) (source _) = source _
  rw [source_comp, ← K.point_real, Category.assoc]

/-- **The vacuum projector is old.** -/
theorem projC_vac_eq (d : ℕ) :
    K.projC χ d K.vac = K.inComponent χ (((Real.sqrt d : ℝ) : ℂ) • vacuumReader Kin) := by
  rw [projC_eq, codePointC_vac, inComponent_smul]
  congr 1
  unfold vacuumReader
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight]
  rfl

variable (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- **The vacuum row of the code range** (Theorem 17.5, `μ (P_a ⊗ P_0) μ* = P_a / s`, read with the
code leg on the left arm). -/
def VacuumRowReading (d s : ℕ) : Prop :=
  codeRange Φ Kin ◁ strandCopy Φ copy_mem ≫
      (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫ readerRange Φ Kin ▷ Φ.strandRange ≫
        Φ.strandRange ◁ (((Real.sqrt d : ℝ) : ℂ) • vacuumReader Kin) ≫
          Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) =
    ((s : ℂ))⁻¹ • readerRange Φ Kin

set_option maxHeartbeats 800000 in
/-- **The vacuum row on the component**: `Δ (P̂_a ⊗ P̂_0) Δ† = P̂_a / s`. -/
theorem vacuumRow_of (d s : ℕ) (hr : VacuumRowReading (Kin := Kin) copy_mem d s) (a : K.Point) :
    K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d K.vac) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = ((s : ℂ))⁻¹ • K.projC χ d a := by
  set g : Φ.strandRange ⊗ Φ.strandRange ⟶ Φ.strandRange :=
    Φ.strandRange ◁ (((Real.sqrt d : ℝ) : ℂ) • vacuumReader Kin) ≫
      Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) with hg
  have coef : (centralImage K.J).obj K.code ◁ strandCopy Φ copy_mem ≫
      (α_ ((centralImage K.J).obj K.code) Φ.strandRange Φ.strandRange).inv ≫
        K.reader ▷ Φ.strandRange ≫ g = ((s : ℂ))⁻¹ • K.reader := by
    rw [K.reader_real, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc]
    unfold VacuumRowReading at hr
    rw [hg, hr, Linear.comp_smul]
  have e : K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d K.vac) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) =
      (toComponent χ).map ((inclusion (centralImage K.J) K.fib).map (strandCopy Φ copy_mem) ≫
        (K.openedProjector d a ▷ (Φ.strandRange : K.Opened₁)) ≫
          (inclusion (centralImage K.J) K.fib).map g) := by
    rw [MonoidalCategory.tensorHom_def, projC_vac_eq, inComponent_adjoint, ← inComponent_whiskerLeft,
      Category.assoc, ← inComponent_map_comp]
    erw [Functor.map_comp, Functor.map_comp]
    rfl
  rw [e, sandwich_of, coef, of_smul_left, smul_smul, mul_comm, ← smul_smul, ← openedProjector_of]
  erw [CategoryTheory.Functor.map_smul]
  rfl

/-- **The vacuum projector is symmetric under the cup** (`P_0 = P_0^t`), on the code range. -/
def CupVacuumReading : Prop :=
  strandCup Φ ≫ (vacuumReader Kin ▷ Φ.strandRange) = strandCup Φ ≫ (Φ.strandRange ◁ vacuumReader Kin)

/-- Under the cup vacuum reading, the vacuum projector on the component slides across the strand
    cup from the right strand to the left. -/
theorem cupVacuum_of (d : ℕ) (hr : CupVacuumReading (Kin := Kin)) :
    K.inComponent χ (strandCup Φ) ≫ (K.projC χ d K.vac ▷ K.strandC χ) =
      K.inComponent χ (strandCup Φ) ≫ (K.strandC χ ◁ K.projC χ d K.vac) := by
  have hr2 : strandCup Φ ≫ ((((Real.sqrt d : ℝ) : ℂ) • vacuumReader Kin) ▷ Φ.strandRange) =
      strandCup Φ ≫ (Φ.strandRange ◁ (((Real.sqrt d : ℝ) : ℂ) • vacuumReader Kin)) := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Linear.comp_smul, hr]
  have h := congrArg (K.inComponent χ) hr2
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight,
    inComponent_whiskerLeft] at h
  rw [projC_vac_eq]
  exact h

/-- **The Frobenius identity of COPY with the native cap**, on the ranges. -/
def FrobeniusReading : Prop :=
  (strandCopy Φ copy_mem ▷ Φ.strandRange) ≫ (α_ _ _ _).hom ≫ (Φ.strandRange ◁ strandCap Φ) ≫
      (ρ_ _).hom = Φ.rangeDagger.adjoint (strandCopy Φ copy_mem)

/-- Under the Frobenius reading, the component copy followed by the strand cap on the component is
    the adjoint of the component copy. -/
theorem frobenius_of (hr : FrobeniusReading (Φ := Φ) copy_mem) :
    (K.copyC χ copy_mem ▷ K.strandC χ) ≫ (α_ _ _ _).hom ≫
      (K.strandC χ ◁ K.inComponent χ (strandCap Φ)) ≫ (ρ_ _).hom =
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem) := by
  have h := congrArg (K.inComponent χ) hr
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight,
    inComponent_whiskerLeft, ← inComponent_adjoint] at h
  exact h

/-- **The bent row of the code range** (Lemma 17.15, `μ (I ⊗ P_b^t) μ* = I / s`, the bent reader
on the right arm): COPY around the bent reader is a multiple of the counit on the right. -/
def BentRowReading (κ : ℂ) : Prop :=
  letI := strandPairing (Φ := Φ)
  (strandCopy Φ copy_mem ▷ codeRange Φ Kin) ≫ (α_ _ _ _).hom ≫
      Φ.strandRange ◁ bentReaderOf (readerRange Φ Kin) ≫ Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) =
    κ • (Φ.strandRange ◁ Φ.rangeDagger.adjoint (unitRange Φ Kin) ≫ (ρ_ _).hom)

attribute [local instance] strandPairingC

/-- Passing to the component commutes with forming the bent reader. -/
theorem inComponent_bentReader :
    K.inComponent χ (@bentReaderOf _ _ _ _ _ (strandPairing (Φ := Φ)) (readerRange Φ Kin)) =
      bentReaderOf (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin)) := by
  unfold bentReaderOf
  simp only [inComponent_map_comp, inComponent_whiskerLeft, inComponent_whiskerRight]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The bent row on the component**: `Δ (1 ⊗ mate(P̂_b)) Δ† = √d κ`. -/
theorem bentRow_of (d : ℕ) (κ : ℂ) (hr : BentRowReading (Kin := Kin) copy_mem κ) (b : K.Point) :
    K.copyC χ copy_mem ≫ (K.strandC χ ◁ pairMate (K.projC χ d b)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) =
        (((Real.sqrt d : ℝ) : ℂ) * κ) • 𝟙 _ := by
  have hm : pairMate (K.projC χ d b) = ((Real.sqrt d : ℝ) : ℂ) • pairMate ((λ_ (K.strandC χ)).inv ≫
      (K.codePointC χ b ▷ K.strandC χ) ≫ K.inComponent χ (readerRange Φ Kin)) := by
    rw [projC_eq]
    unfold pairMate
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  have hT : (K.copyC χ copy_mem ▷ (toComponent χ).obj (codeRange Φ Kin)) ≫ (α_ _ _ _).hom ≫
      (K.strandC χ ◁ bentReaderOf (V := K.strandC χ) (K.inComponent χ (readerRange Φ Kin))) ≫
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem) =
      κ • ((K.strandC χ ◁ K.inComponent χ (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫
        (ρ_ (K.strandC χ)).hom) := by
    have h := congrArg (K.inComponent χ) hr
    simp only [inComponent_map_comp, inComponent_whiskerLeft, inComponent_whiskerRight,
      inComponent_smul] at h
    erw [← inComponent_bentReader, inComponent_adjoint]
    exact h
  have hc : insertRight (K.codePointC χ b) (K.strandC χ) ≫
      (K.strandC χ ◁ K.inComponent χ (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫
        (ρ_ (K.strandC χ)).hom = 𝟙 _ := by
    unfold insertRight
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, K.codePointC_counit χ b,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  rw [hm, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    sandwich_pairMate_point, hT, Linear.comp_smul, hc, smul_smul]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
