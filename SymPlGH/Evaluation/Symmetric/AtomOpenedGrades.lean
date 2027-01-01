module

public import SymPlGH.Evaluation.Structural.AtomFusionOff
public import SymPlGH.Evaluation.Structural.AtomAbelian
public import SymPlGH.Evaluation.Structural.AtomCodeNeutral
public import SymPlGH.Evaluation.Structural.AtomCupCopy
public import SymPlGH.Evaluation.Structural.AtomMonodromy
public import SymPlGH.Evaluation.Structural.OpenedCupTable
public import SymPlGH.Evaluation.Structural.OpenedCodeNeutral
public import SymPlGH.Evaluation.Structural.OpenedSelfDual
public import SymPlGH.Evaluation.Structural.OpenedVacuum
public import SymPlGH.Evaluation.Symmetric.GradeAssembly
public import SymPlGH.Evaluation.Symmetric.CodeSectors

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened grades of a unit component of the code of the atoms

See Section 17. On a unit
component of the first opening of a realized code of the atoms, with as many points as atoms, the
opened projectors carry the opened grades:
* the fusion table of the atoms is a group law with the vacuum as identity, and it is abelian;
* the total grade of words is natural for the four generators: COPY and the unit by the fusion
  table, the four-cycle since it is the braiding of the component, and the code since the
  inclusion of the code range lies in total grade one (`atom_generators_gradeNatural`);
* with the closures `d`, the coisometries of strong fusion and the scalar double crossing they
  are opened grades (`atom_exists_openedGrades`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Tensor.Opening SymPlGH.CompactOpening
open scoped Matrix Kronecker

section Crossing

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- The self-crossing of the strand, as a generated map, is the braiding of the ranges. -/
theorem genMap_crossing :
    genMap (Φ := Φ) (A := .tensor (.letter ()) (.letter ())) (B := .tensor (.letter ()) (.letter ()))
      (Obj.ofMem (X := ⟨.tensor (.letter ()) (.letter ())⟩) (Y := ⟨.tensor (.letter ()) (.letter ())⟩)
        _ (Φ.passage.mem (.letter ()) (.letter ()))) = (β_ Φ.strandRange Φ.strandRange).hom := by
  apply TypedFamily.rread_injective
  change Obj.read (Obj.ofMem (X := ⟨.tensor (.letter ()) (.letter ())⟩)
    (Y := ⟨.tensor (.letter ()) (.letter ())⟩) _ (Φ.passage.mem (.letter ()) (.letter ()))) =
      Obj.read ((Φ.strandRange ⊗ Φ.strandRange).obj.p ≫ _)
  erw [Obj.read_comp]
  show _ = Φ.passage.c (.letter ()) (.letter ()) *
    ((1 : Matrix (Fin (F₁.dim ())) (Fin (F₁.dim ())) ℂ) ⊗ₖ (1 : Matrix (Fin (F₁.dim ())) (Fin (F₁.dim ())) ℂ))
  rw [Matrix.one_kronecker_one, Matrix.mul_one]
  rfl

end Crossing

section Generators

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance agInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance agInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance agInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance agInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

variable [CommGroup K.Point] (d : ℕ)

/-- The total grade of two strands is the pair grade. -/
theorem totalGrade_pair (a : K.Point) :
    totalGrade (eQ K χ) (fun b => K.projC χ d b) (.tensor (.letter ()) (.letter ())) a =
      K.pairGrade χ d a := by
  change 𝟙 _ ≫ (∑ b, K.projC χ d b ⊗ₘ K.projC χ d (b⁻¹ * a)) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- **The braiding of two strands preserves the total grade.** -/
theorem braiding_gradeNatural (a : K.Point) :
    (β_ (K.strandC χ) (K.strandC χ)).hom ≫ K.pairGrade χ d a =
      K.pairGrade χ d a ≫ (β_ (K.strandC χ) (K.strandC χ)).hom := by
  unfold pairGrade
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [BraidedCategory.braiding_naturality]
  refine (Fintype.sum_equiv (Equiv.mulLeft a⁻¹ |>.trans (Equiv.inv K.Point)) _ _ fun b => ?_).symm
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.inv_apply, mul_inv_rev, inv_inv]
  congr 3; simp [mul_comm]

omit [CommGroup K.Point] in
/-- The inclusion of a range into its word has the projection as adjoint. -/
theorem toWord_adjoint (R : Φ.Ranges) : Φ.rangeDagger.adjoint (toWord Φ R) = fromWord Φ R :=
  ObjectProperty.hom_ext _ (Idempotents.Karoubi.hom_ext _ _ R.property)

variable (hc : CapReading (Φ := Φ) (Kin := Kin))

include hc in
/-- The pair grade is self-adjoint. -/
theorem pairGrade_adjoint (a : K.Point) :
    (K.componentDagger χ).adjoint (K.pairGrade χ d a) = K.pairGrade χ d a := by
  unfold pairGrade
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MonoidalCategory.tensorHom_def, (K.componentDagger χ).adjoint_comp,
    (K.componentDagger χ).adjoint_whiskerLeft, (K.componentDagger χ).adjoint_whiskerRight,
    projC_adjoint χ hc, projC_adjoint χ hc, ← whisker_exchange]

/-- The projection of the pair onto the code range, on the component. -/
def codeOutC : K.rc χ Φ.strandRange ⊗ K.rc χ Φ.strandRange ⟶ K.rc χ (codeRange Φ Kin) :=
  K.inC χ (fromWord Φ (codeRange Φ Kin))

omit [CommGroup K.Point] in
/-- The adjoint of the code inclusion on the component is the code outclusion. -/
theorem codeInclC_adjoint : (K.componentDagger χ).adjoint (K.codeInclC χ) = K.codeOutC χ := by
  unfold codeInclC codeOutC
  erw [inComponent_adjoint, toWord_adjoint]
  rfl

/-- The pair grade on the pair of strand ranges. -/
abbrev pairGradeR (a : K.Point) : K.rc χ Φ.strandRange ⊗ K.rc χ Φ.strandRange ⟶
    K.rc χ Φ.strandRange ⊗ K.rc χ Φ.strandRange :=
  K.pairGrade χ d a

include hc in
/-- **The code projection preserves the total grade** once its inclusion lies in total grade one. -/
theorem codeProj_gradeNatural
    (hT : ∀ b, K.codeInclC χ ≫ K.pairGradeR χ d b = if b = 1 then K.codeInclC χ else 0) (a : K.Point) :
    (K.codeOutC χ ≫ K.codeInclC χ) ≫ K.pairGradeR χ d a =
      K.pairGradeR χ d a ≫ (K.codeOutC χ ≫ K.codeInclC χ) := by
  have hW : (K.componentDagger χ).adjoint (K.pairGradeR χ d a) = K.pairGradeR χ d a :=
    pairGrade_adjoint K χ d hc a
  have hF : K.pairGradeR χ d a ≫ K.codeOutC χ = if a = 1 then K.codeOutC χ else 0 := by
    have e := congrArg (K.componentDagger χ).adjoint (hT a)
    rw [(K.componentDagger χ).adjoint_comp, hW, codeInclC_adjoint] at e
    rw [e]
    split_ifs
    · exact K.codeInclC_adjoint χ
    · exact map_zero _
  rw [Category.assoc, hT a, ← Category.assoc, hF]
  split_ifs <;> simp

end Generators

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Tensor.Opening SymPlGH.CompactOpening
open scoped Matrix Kronecker

section Atoms

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}
    {braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four)}
    {braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ())}
    {rays : CodeTransportRays D C} {coef : EndRailCoefficients D C}
    {transpose : ∀ a, (C.P a)ᵀ ∈ C.code} {ft : Frames.DiagonalFiniteType (codeSelfR D C)}
    (K : CodeOpeningData (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft))

/-- The monoidal structure on `K.Opened₁`. -/
local instance aoInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance aoInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance aoInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance aoInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

variable [CommGroup K.Point] (d : ℕ)
  (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
    (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
  (unit_mem : (fun (_ : Fin ((codeAlphabet D (codePK C)).dim ())) (_ : Unit) => (1 : ℂ)) ∈
    (codeAlphabet D (codePK C)).homSpan .empty (.letter ()))

/-- **Every generator of the code alphabet preserves the total grade** (for Lemma 17.16): COPY and
the unit by the fusion table, the four-cycle as the braiding of the component, and the code as
the projection onto a range of total grade one. -/
theorem atom_generators_gradeNatural (hc : CapReading (Φ := atomFamily D C braidRight braidLeft rays)
      (Kin := atomKin D C braidRight braidLeft rays coef transpose ft))
    (ncopy : K.NaturalCopy χ copy_mem d) (nunit : K.NaturalUnit χ unit_mem d)
    (hT : ∀ b, K.codeInclC χ ≫ K.pairGradeR χ d b = if b = 1 then K.codeInclC χ else 0) :
    ∀ {X Y : Word Unit} (g : (codeAlphabet D (codePK C)).Gen X Y),
      GradeNatural (K.eQ χ) (fun a => K.projC χ d a)
        (K.genQ χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) ((codeAlphabet D (codePK C)).read g)
          ((codeAlphabet D (codePK C)).read_mem (.gen g))))
  | _, _, .inl .copy => fun a => by
    change K.copyC χ copy_mem ≫ totalGrade (K.eQ χ) (fun b => K.projC χ d b)
      (.tensor (.letter ()) (.letter ())) a = K.projC χ d a ≫ K.copyC χ copy_mem
    rw [totalGrade_pair]
    exact (ncopy a).symm
  | _, _, .inl .unit => fun a => by
    change K.inComponent χ (strandUnit (atomFamily D C braidRight braidLeft rays) unit_mem) ≫
      K.projC χ d a = (if a = 1 then 𝟙 _ else 0) ≫
        K.inComponent χ (strandUnit (atomFamily D C braidRight braidLeft rays) unit_mem)
    rw [nunit a]
    split_ifs <;> simp
  | _, _, .inl .four => fun a => by
    have e : K.genQ χ (Obj.ofMem (X := ⟨.tensor (.letter ()) (.letter ())⟩)
        (Y := ⟨.tensor (.letter ()) (.letter ())⟩)
        ((codeAlphabet D (codePK C)).read (Sum.inl StructuralGen.four))
        ((codeAlphabet D (codePK C)).read_mem (.gen (Sum.inl StructuralGen.four)))) =
        (β_ (K.strandC χ) (K.strandC χ)).hom :=
      congrArg (K.inComponent χ) genMap_crossing
    change _ ≫ totalGrade (K.eQ χ) (fun b => K.projC χ d b) (.tensor (.letter ()) (.letter ())) a =
      totalGrade (K.eQ χ) (fun b => K.projC χ d b) (.tensor (.letter ()) (.letter ())) a ≫ _
    rw [totalGrade_pair, e]
    exact braiding_gradeNatural K χ d a
  | _, _, .inr .code => fun a => by
    have e : K.genQ χ (Obj.ofMem (X := ⟨Structural.pair⟩) (Y := ⟨Structural.pair⟩)
        ((codeAlphabet D (codePK C)).read (Sum.inr CodeGen.code))
        ((codeAlphabet D (codePK C)).read_mem (.gen (Sum.inr CodeGen.code)))) =
        K.codeOutC χ ≫ K.codeInclC χ := by
      have h1 := OpenedGrades.inComponent_comp (K := K) (χ := χ)
        (fromWord (atomFamily D C braidRight braidLeft rays)
          (codeRange (atomFamily D C braidRight braidLeft rays)
            (atomKin D C braidRight braidLeft rays coef transpose ft)))
        (toWord (atomFamily D C braidRight braidLeft rays)
          (codeRange (atomFamily D C braidRight braidLeft rays)
            (atomKin D C braidRight braidLeft rays coef transpose ft)))
      rw [fromWord_toWord] at h1
      exact h1.symm
    change _ ≫ totalGrade (K.eQ χ) (fun b => K.projC χ d b) (.tensor (.letter ()) (.letter ())) a =
      totalGrade (K.eQ χ) (fun b => K.projC χ d b) (.tensor (.letter ()) (.letter ())) a ≫ _
    rw [totalGrade_pair, e]
    exact codeProj_gradeNatural K χ d hc hT a

end Atoms

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Tensor.Opening SymPlGH.CompactOpening
open scoped Matrix Kronecker

section Realized

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}
    {braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four)}
    {braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ())}
    {rays : CodeTransportRays D C} {coef : EndRailCoefficients D C}
    {transpose : ∀ a, (C.P a)ᵀ ∈ C.code} {ft : Frames.DiagonalFiniteType (codeSelfR D C)}
    {k : ℕ} {x₀ : Fin k}
    (R : CodeRealization (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft) k x₀)

/-- The monoidal structure on `R.toData.Opened₁`. -/
local instance arInst1 : MonoidalCategory R.toData.Opened₁ := R.toData.openedMonoidal
/-- The tensor product on `R.toData.Opened₁` is additive in each variable. -/
local instance arInst2 : MonoidalPreadditive R.toData.Opened₁ :=
  monoidal_opened_preadditive R.toData.J R.toData.fib
/-- The tensor product on `R.toData.Opened₁` is `ℂ`-linear in each variable. -/
local instance arInst3 : MonoidalLinear ℂ R.toData.Opened₁ := monoidal_opened_linear R.toData.J R.toData.fib
/-- The braiding on `R.toData.Opened₁`. -/
local instance arInst4 : BraidedCategory R.toData.Opened₁ := R.toData.openedBraided

variable (χ : R.toData.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

set_option maxHeartbeats 2000000 in
/-- **The opened grades of a unit component of a realized code of the atoms** (Theorem 17.5): with as many
points as atoms, the flat readings of the atoms, the
finite raw type of the code alphabet and the two-rail coefficients of `R²` in the code, the
opened projectors carry opened grades on every unit component, labelled by all the points. -/
theorem atom_exists_openedGrades_label
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin ((codeAlphabet D (codePK C)).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (codeAlphabet D (codePK C)).homSpan .empty (.letter ()))
    (h : C.FlatInput)
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      ((codeAlphabet D (codePK C)).read' (X := X) (Y := Y))).Finite)
    (hcard : Fintype.card R.toData.Point = C.s)
    (one : ∀ u v, CodeAtoms.railOne (fourCycle D * fourCycle D) u v ∈ C.code)
    (two : ∀ x y, CodeAtoms.railTwo (fourCycle D * fourCycle D) x y ∈ C.code) :
    ∃ G : R.toData.OpenedGrades χ, Function.Surjective G.label := by
  have hd := C.d_pos
  have hm := readerAction_of (R.toData) C.d hd (atom_readerActionKin D C braidRight braidLeft rays coef transpose ft)
  have hu := unitReading_of (R.toData) C.d (atom_unitReadingKin D C braidRight braidLeft rays coef transpose ft)
  have hc := atom_capReading D C braidRight braidLeft rays coef transpose ft
  have closure := openedClosure_of (R.toData) χ C.d ((Real.sqrt C.d : ℝ) : ℂ) (sqrt_mul_sqrt C.d)
    (atom_closureReading D C braidRight braidLeft rays coef transpose ft)
  have hsd : ((Real.sqrt C.d : ℝ) : ℂ) ≠ 0 := sqrt_d_ne_zero C
  have hs : ((C.s : ℕ) : ℂ) = (Fintype.card R.toData.Point : ℂ) := by rw [hcard]
  have exposed := exposedRow_of (R.toData) χ copy_mem C.d (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹)
    ((Fintype.card R.toData.Point : ℂ))⁻¹ (by rw [← mul_assoc, mul_inv_cancel₀ hsd, one_mul, hs])
    (atom_exposedReading D C braidRight braidLeft rays coef transpose ft h copy_mem)
  obtain ⟨out, off, rU, nz, gram⟩ := atom_exists_off copy_mem (R.toData) χ h frt hcard
  have inputs : R.toData.OpenedFusionInputs χ copy_mem C.d out R.toData.vac :=
    { projections := projC_mul (R.toData) χ C.d hd hm
      nonzero := fun a z => nz a R.toData.vac (by rw [rU a, z, Limits.zero_comp])
      resolution := projC_sum (R.toData) χ C.d hd hu
      coassoc := copyC_coassoc (R.toData) χ copy_mem
      row := fun a => row_of_exposed χ hc copy_mem C.d hd hm hu _ exposed a
      off := off
      rightUnit := rU }
  obtain ⟨G, ⟨hvac1, -, hS⟩, hmul⟩ := R.toData.openedFusionGroup χ copy_mem C.d out R.toData.vac inputs
  have L := atomCodeLibrary D C braidRight braidLeft rays coef transpose ft copy_mem frt
  have cupVacuum := atom_cupVacuumReading D C braidRight braidLeft rays coef transpose ft h
  have abelian := R.toData.openedAbelian_of χ (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft
      copy_mem frt) (R.toData.pointCopy χ) hc C.d hd hm hu closure cupVacuum
    (atom_unit_mem D C braidRight braidLeft rays coef transpose ft copy_mem frt) out rU
    (fun b => by
      let _ := G
      rw [← hmul, ← hvac1, one_mul])
    gram
  let _ := G
  have hcomm : ∀ a b : R.toData.Point, a * b = b * a := fun a b => by
    rw [hmul, hmul]
    exact abelian a b
  let _ : CommGroup R.toData.Point := { G with mul_comm := hcomm }
  have hvac : R.toData.vac = 1 := hvac1.symm
  have off' : ∀ a b c, c ≠ a * b →
      R.toData.projC χ C.d c ≫ (R.toData.copyC χ copy_mem ≫ (R.toData.projC χ C.d a ⊗ₘ R.toData.projC χ C.d b)) = 0 :=
    fun a b c hc' => off a b c (by rw [← hmul]; exact hc')
  have hk := atom_readerActionKin D C braidRight braidLeft rays coef transpose ft
  have vacuum := R.toData.openedVacuum χ unit_mem C.d hd
    (atom_vacuumReading D C braidRight braidLeft rays coef transpose ft unit_mem)
  have cupCopy := atom_cupCopyReading D C braidRight braidLeft rays copy_mem unit_mem
  have ncopy := naturalCopy_of (R.toData) χ copy_mem C.d hd hu off'
  have nunit := naturalUnit_of (R.toData) χ unit_mem C.d hd hm (hvac ▸ vacuum)
  have cupSlide : ∀ z, R.toData.inC χ (strandCup _) ≫ (R.toData.rc χ _ ◁ R.toData.projC χ C.d z) =
      R.toData.inC χ (strandCup _) ≫ (R.toData.projC χ C.d z⁻¹ ▷ R.toData.rc χ _) := fun z => by
    have e := R.toData.cupTable_inverse χ (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft
      copy_mem frt) hc C.d hd hm hu closure cupVacuum unit_mem vacuum cupCopy off' hvac z⁻¹
    rw [inv_inv] at e
    exact e.symm
  have hT : ∀ b, R.toData.codeInclC χ ≫ R.toData.pairGradeR χ C.d b =
      if b = 1 then R.toData.codeInclC χ else 0 := fun b =>
    bend_totalGrade (R.toData.codeInclC χ) (fun a => R.toData.projC χ C.d a) (projC_mul (R.toData) χ C.d hd hm)
      (projC_sum (R.toData) χ C.d hd hu) (R.toData.codeInclC_slide χ C.d hk codeCommReading_of
        (atom_codeBendReading D C braidRight braidLeft rays coef transpose ft) cupSlide) b
  have hP : ∀ a, (R.toData.componentDagger χ).adjoint (R.toData.projC χ C.d a) = R.toData.projC χ C.d a :=
    fun a => projC_adjoint χ hc C.d a
  have hgen : ∀ {X Y : Word Unit} (g : (codeAlphabet D (codePK C)).Gen X Y),
      GradeNatural (R.toData.eQ χ) (fun a => R.toData.projC χ C.d a)
        (R.toData.genQ χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) ((codeAlphabet D (codePK C)).read g)
          ((codeAlphabet D (codePK C)).read_mem (.gen g)))) :=
    fun g => atom_generators_gradeNatural (R.toData) χ C.d copy_mem unit_mem hc ncopy nunit hT g
  have hidem : ∀ a, R.toData.projC χ C.d a ≫ R.toData.projC χ C.d a = R.toData.projC χ C.d a := fun a => by
    rw [projC_mul (R.toData) χ C.d hd hm]; simp
  have horth : ∀ a b, a ≠ b → R.toData.projC χ C.d a ≫ R.toData.projC χ C.d b = 0 := fun a b hab => by
    rw [projC_mul (R.toData) χ C.d hd hm]; simp [hab]
  have hcode := R.toData.codeRange_neutral χ (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft
    copy_mem frt) hc C.d hd hm hu closure cupVacuum unit_mem vacuum cupCopy off' hvac hk
    (atom_codeBendReading D C braidRight braidLeft rays coef transpose ft)
  have hneutral := fun A b => R.sector_neutral (χ := χ) (fun a => R.toData.projC χ C.d a) hP hgen hcode A b
  obtain ⟨z, mono⟩ := R.toData.atom_exists_openedMonodromy copy_mem unit_mem χ h frt off' hvac one two
  have hcard0 : (Fintype.card R.toData.Point : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨R.toData.vac⟩).ne'
  have coisometry : ∀ a b, (Fintype.card R.toData.Point : ℂ) • ((R.toData.componentDagger χ).adjoint
      ((R.toData.projC χ C.d a ⊗ₘ R.toData.projC χ C.d b) ≫ (R.toData.componentDagger χ).adjoint
        (R.toData.inComponent χ (strandCopy _ copy_mem))) ≫
      ((R.toData.projC χ C.d a ⊗ₘ R.toData.projC χ C.d b) ≫ (R.toData.componentDagger χ).adjoint
        (R.toData.inComponent χ (strandCopy _ copy_mem)))) = R.toData.projC χ C.d (a * b) := fun a b => by
    have e := hS a b
    have hm' : (R.toData.projC χ C.d a ⊗ₘ R.toData.projC χ C.d b) ≫ (R.toData.componentDagger χ).adjoint
        (R.toData.inComponent χ (strandCopy _ copy_mem)) =
        (R.toData.componentDagger χ).adjoint (R.toData.copyC χ copy_mem ≫ (R.toData.projC χ C.d a ⊗ₘ R.toData.projC χ C.d b)) := by
      rw [(R.toData.componentDagger χ).adjoint_comp, ComplexDagger.DaggerKaroubi.adjoint_tensor, hP, hP]
    rw [hm', (R.toData.componentDagger χ).adjoint_adjoint, e, smul_smul, mul_inv_cancel₀ hcard0, one_smul]
  exact ⟨openedGradesOfInputs (Γ := R.toData.Point) (fun a => R.toData.projC χ C.d a) hP hgen hidem horth
    (projC_sum (R.toData) χ C.d hd hu) hneutral C.d hd id Function.injective_id (fun _ => rfl) copy_mem
    unit_mem (hvac ▸ vacuum) coisometry closure z mono, fun a => ⟨a, rfl⟩⟩

end Realized

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
