module

public import SymPlGH.Evaluation.Odd.Chains.PassageCorner
public import SymPlGH.Evaluation.Odd.Chains.WireModule

/-!
# The corner passage and the structure of the probe (Lemma 15.16)

See Lemma 15.16 (the S-host is natural for its composition, unit and adjoint, and the probe `D := P_p`
carries its special dagger Frobenius structure). For a corner
`k : D → D'` of the probe on which `k` is multiplicative for a product of `D'` and carries the unit
to the projection of a unit of `D'`, the corner passage `c_E` keeps the product and unit squares
of `c` on the probe side (`PassageCorner.dmul`, `PassageCorner.dunit`); these are the inputs
`c_Dmul`, `c_Dunit` of `FrobeniusProbe`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace FrobeniusRetract

/-- **A Frobenius retract from an isometry onto a central corner** carrying a given product and
unit: `s` is multiplicative and `η s^*` is the unit. -/
def ofCentral (Z : FrobeniusAlgebra d) {E : C} (s : E ⟶ Z.obj) (mul : E ⊗ E ⟶ E) (unit : 𝟙_ C ⟶ E)
    (sr : s ≫ d.adjoint s = 𝟙 E)
    (cl : ((d.adjoint s ≫ s) ▷ Z.obj) ≫ Z.mul = Z.mul ≫ (d.adjoint s ≫ s))
    (cr : (Z.obj ◁ (d.adjoint s ≫ s)) ≫ Z.mul = Z.mul ≫ (d.adjoint s ≫ s))
    (smul : (s ▷ E) ≫ (Z.obj ◁ s) ≫ Z.mul = mul ≫ s) (hunit : Z.unit ≫ d.adjoint s = unit) :
    FrobeniusRetract Z :=
  let S : CentralSplit Z := ⟨E, s, sr, cl, cr⟩
  have hm : S.mul = mul := by
    change (s ▷ E) ≫ (Z.obj ◁ s) ≫ Z.mul ≫ d.adjoint s = mul
    rw [reassoc_of% smul, sr, Category.comp_id]
  { E := E
    s := s
    mul := mul
    unit := unit
    sr := sr
    hmul := hm ▸ S.retract.hmul
    hcomul := hm ▸ S.retract.hcomul
    hunit := hunit }

/-- The multiplication of the retract built from a central section is the given multiplication
    `mul`. -/
@[simp] theorem ofCentral_mul (Z : FrobeniusAlgebra d) {E : C} (s : E ⟶ Z.obj) (mul : E ⊗ E ⟶ E)
    (unit : 𝟙_ C ⟶ E) (sr cl cr smul hunit) :
    (ofCentral (d := d) Z s mul unit sr cl cr smul hunit).mul = mul := rfl

end FrobeniusRetract

namespace PassageCorner

variable {Z : FrobeniusAlgebra d} {R : FrobeniusRetract Z} {D' : C} {c : Passage d Z.obj D'}
  (P : PassageCorner R c)

/-- The doubled passage `α⁻¹ (c_E ⊗ 1) α (1 ⊗ c_E) α⁻¹` read through `v`. -/
theorem key3_d : (α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫ (P.D ◁ P.map) ≫
    (α_ P.D P.D R.E).inv ≫ (((P.k ▷ P.D) ≫ (D' ◁ P.k)) ▷ R.E) ≫ ((D' ⊗ D') ◁ R.s) =
    (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ ((P.k ▷ P.D) ≫ (D' ◁ P.k))) ≫ (α_ Z.obj D' D').inv ≫
      (c.map ▷ D') ≫ (α_ D' Z.obj D').hom ≫ (D' ◁ c.map) ≫ (α_ D' D' Z.obj).inv := by
  have uc := P.u_c
  unfold u v at uc
  have e1 : (P.D ◁ P.map) ≫ (P.k ▷ (P.D ⊗ R.E)) = (P.k ▷ (R.E ⊗ P.D)) ≫ (D' ◁ P.map) :=
    MonoidalCategory.whisker_exchange _ _
  have e2 : (c.map ▷ P.D) ≫ ((D' ⊗ Z.obj) ◁ P.k) = ((Z.obj ⊗ D') ◁ P.k) ≫ (c.map ▷ D') :=
    (MonoidalCategory.whisker_exchange _ _).symm
  calc (α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫ (P.D ◁ P.map) ≫
        (α_ P.D P.D R.E).inv ≫ (((P.k ▷ P.D) ≫ (D' ◁ P.k)) ▷ R.E) ≫ ((D' ⊗ D') ◁ R.s)
      = (α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫
          ((P.D ◁ P.map) ≫ (P.k ▷ (P.D ⊗ R.E))) ≫ (D' ◁ ((P.k ▷ R.E) ≫ (D' ◁ R.s))) ≫
          (α_ D' D' Z.obj).inv := by monoidal
    _ = (α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫
          (P.k ▷ (R.E ⊗ P.D)) ≫ (D' ◁ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map)) ≫
          (α_ D' D' Z.obj).inv := by
        rw [e1, uc]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ R.E P.D P.D).inv ≫ ((P.map ≫ (P.k ▷ R.E) ≫ (D' ◁ R.s)) ▷ P.D) ≫
          (α_ D' Z.obj P.D).hom ≫ (D' ◁ ((Z.obj ◁ P.k) ≫ c.map)) ≫
          (α_ D' D' Z.obj).inv := by monoidal
    _ = (α_ R.E P.D P.D).inv ≫ ((((R.s ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map) ▷ P.D) ≫
          (α_ D' Z.obj P.D).hom ≫ (D' ◁ ((Z.obj ◁ P.k) ≫ c.map)) ≫
          (α_ D' D' Z.obj).inv := by rw [← uc]
    _ = (α_ R.E P.D P.D).inv ≫ ((((R.s ▷ P.D) ≫ (Z.obj ◁ P.k))) ▷ P.D) ≫
          ((c.map ▷ P.D) ≫ ((D' ⊗ Z.obj) ◁ P.k)) ≫ (α_ D' Z.obj D').hom ≫ (D' ◁ c.map) ≫
          (α_ D' D' Z.obj).inv := by monoidal
    _ = _ := by rw [e2]; monoidal

/-- **The corner passage is natural for a product on the corner of the probe** for which `k` is
multiplicative, given the product square of `c` for a product of `D'`. -/
theorem dmul (mD' : D' ⊗ D' ⟶ D') (mulD : P.D ⊗ P.D ⟶ P.D)
    (hsm : (P.k ▷ P.D) ≫ (D' ◁ P.k) ≫ mD' = mulD ≫ P.k)
    (hD : (Z.obj ◁ mD') ≫ c.map = (α_ Z.obj D' D').inv ≫ (c.map ▷ D') ≫
      (α_ D' Z.obj D').hom ≫ (D' ◁ c.map) ≫ (α_ D' D' Z.obj).inv ≫ (mD' ▷ Z.obj)) :
    (R.E ◁ mulD) ≫ P.map = (α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫
      (P.D ◁ P.map) ≫ (α_ P.D P.D R.E).inv ≫ (mulD ▷ R.E) := by
  apply P.cancel_v
  calc ((R.E ◁ mulD) ≫ P.map) ≫ P.v
      = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ ((P.k ▷ P.D) ≫ (D' ◁ P.k))) ≫ (Z.obj ◁ mD') ≫
          c.map := by
        rw [Category.assoc, ← P.u_c]
        unfold u
        simp only [Category.assoc]
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← hsm]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((α_ R.E P.D P.D).inv ≫ (P.map ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫ (P.D ◁ P.map) ≫
          (α_ P.D P.D R.E).inv ≫ (((P.k ▷ P.D) ≫ (D' ◁ P.k)) ▷ R.E) ≫ ((D' ⊗ D') ◁ R.s)) ≫
          (mD' ▷ Z.obj) := by
        rw [hD, P.key3_d]; simp only [Category.assoc]
    _ = _ := by
        unfold v
        simp only [Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc mulD, ← hsm]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.whisker_exchange]

/-- **The corner passage passes a unit of the corner of the probe** whose image under `k` is the
projection of a unit of `D'` that `c` passes. -/
theorem dunit (uD' : 𝟙_ C ⟶ D') (unitD : 𝟙_ C ⟶ P.D)
    (hu : unitD ≫ P.k = uD' ≫ (d.adjoint P.k ≫ P.k))
    (hU : (ρ_ Z.obj).inv ≫ (Z.obj ◁ uD') ≫ c.map = (λ_ Z.obj).inv ≫ (uD' ▷ Z.obj)) :
    (ρ_ R.E).inv ≫ (R.E ◁ unitD) ≫ P.map = (λ_ R.E).inv ≫ (unitD ▷ R.E) := by
  apply P.cancel_v
  calc ((ρ_ R.E).inv ≫ (R.E ◁ unitD) ≫ P.map) ≫ P.v
      = R.s ≫ ((ρ_ Z.obj).inv ≫ (Z.obj ◁ uD') ≫ c.map) ≫ ((d.adjoint P.k ≫ P.k) ▷ Z.obj) := by
        rw [Category.assoc, Category.assoc, ← P.u_c]
        unfold u
        simp only [Category.assoc]
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, P.commD,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = R.s ≫ (λ_ Z.obj).inv ≫ ((uD' ≫ (d.adjoint P.k ≫ P.k)) ▷ Z.obj) := by
        rw [hU]; simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    _ = _ := by
        unfold v
        rw [← hu]
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
        rw [← MonoidalCategory.comp_whiskerRight_assoc unitD P.k R.E,
          ← MonoidalCategory.whisker_exchange, ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.comp_whiskerRight]

end PassageCorner

/-- **The data of the S-host as a corner** (Lemma 15.16): the cut endomorphism
algebra `E = M Mᵛ` sits isometrically and multiplicatively in a Frobenius algebra `Z` at a central
projection, the probe `D` sits isometrically and multiplicatively in `D'`, and a unitary passage `c`
of `Z` through `D'` with its product and unit squares on both sides commutes with both
projections. -/
structure HostCorner (A : EndAlgebra d) where
  Z : FrobeniusAlgebra d
  s : A.M ⊗ A.Md ⟶ Z.obj
  sr : s ≫ d.adjoint s = 𝟙 _
  cl : ((d.adjoint s ≫ s) ▷ Z.obj) ≫ Z.mul = Z.mul ≫ (d.adjoint s ≫ s)
  cr : (Z.obj ◁ (d.adjoint s ≫ s)) ≫ Z.mul = Z.mul ≫ (d.adjoint s ≫ s)
  smul : (s ▷ (A.M ⊗ A.Md)) ≫ (Z.obj ◁ s) ≫ Z.mul = A.mul ≫ s
  sunit : Z.unit ≫ d.adjoint s = A.unit
  D' : C
  c : Passage d Z.obj D'
  c_mul : c.MulNatural Z
  c_unit : c.UnitFlip Z
  DF : FrobeniusAlgebra d
  k : DF.obj ⟶ D'
  kiso : k ≫ d.adjoint k = 𝟙 _
  commZ : ((d.adjoint s ≫ s) ▷ D') ≫ c.map = c.map ≫ (D' ◁ (d.adjoint s ≫ s))
  commD : (Z.obj ◁ (d.adjoint k ≫ k)) ≫ c.map = c.map ≫ ((d.adjoint k ≫ k) ▷ Z.obj)
  mD' : D' ⊗ D' ⟶ D'
  uD' : 𝟙_ C ⟶ D'
  kmul : (k ▷ DF.obj) ≫ (D' ◁ k) ≫ mD' = DF.mul ≫ k
  kunit : DF.unit ≫ k = uD' ≫ (d.adjoint k ≫ k)
  c_Dmul : (Z.obj ◁ mD') ≫ c.map = (α_ Z.obj D' D').inv ≫ (c.map ▷ D') ≫
    (α_ D' Z.obj D').hom ≫ (D' ◁ c.map) ≫ (α_ D' D' Z.obj).inv ≫ (mD' ▷ Z.obj)
  c_Dunit : (ρ_ Z.obj).inv ≫ (Z.obj ◁ uD') ≫ c.map = (λ_ Z.obj).inv ≫ (uD' ▷ Z.obj)

namespace HostCorner

variable {A : EndAlgebra d} (H : HostCorner A)

/-- The cut endomorphism algebra as a retract of `Z`. -/
def retract : FrobeniusRetract H.Z :=
  FrobeniusRetract.ofCentral H.Z H.s A.mul A.unit H.sr H.cl H.cr H.smul H.sunit

/-- The corner of the passage. -/
def corner : PassageCorner H.retract H.c where
  D := H.DF.obj
  k := H.k
  kiso := H.kiso
  commZ := H.commZ
  commD := H.commD

/-- **The S-host** `c_p`: the corner of `c` at `E = M Mᵛ` and at the probe. -/
def host : Passage d (A.M ⊗ A.Md) H.DF.obj := H.corner.passage

/-- The S-host passage is natural for the multiplication of the endomorphism algebra. -/
theorem host_mul (hl : A.Laws) : H.host.MulNatural (A.toFrobenius hl) :=
  H.corner.mulNatural H.c_mul

/-- The S-host passage respects the unit of the endomorphism algebra. -/
theorem host_unit (hl : A.Laws) : H.host.UnitFlip (A.toFrobenius hl) :=
  H.corner.unitFlip H.c_unit

/-- The S-host passage is natural for the comultiplication of the endomorphism algebra. -/
theorem host_comul (hl : A.Laws) : ComulNatural (A.toFrobenius hl) H.host :=
  H.corner.comul_natural H.c_mul

/-- The S-host passage is natural for the multiplication of the probe. -/
theorem host_Dmul : ((A.M ⊗ A.Md) ◁ H.DF.mul) ≫ H.host.map =
    (α_ (A.M ⊗ A.Md) H.DF.obj H.DF.obj).inv ≫ (H.host.map ▷ H.DF.obj) ≫
      (α_ H.DF.obj (A.M ⊗ A.Md) H.DF.obj).hom ≫ (H.DF.obj ◁ H.host.map) ≫
      (α_ H.DF.obj H.DF.obj (A.M ⊗ A.Md)).inv ≫ (H.DF.mul ▷ (A.M ⊗ A.Md)) :=
  H.corner.dmul H.mD' H.DF.mul H.kmul H.c_Dmul

/-- The S-host passage respects the unit of the probe. -/
theorem host_Dunit : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ H.DF.unit) ≫ H.host.map =
    (λ_ (A.M ⊗ A.Md)).inv ≫ (H.DF.unit ▷ (A.M ⊗ A.Md)) :=
  H.corner.dunit H.uD' H.DF.unit H.kunit H.c_Dunit

/-- **The descended probe at the S-host** (Lemma 15.16): the corner passage with its five squares,
and a splitting `ι` of the balancing projection of `Mᵛ ⊗_E (D M)`. -/
def toProbe (hl : A.Laws) (hs : A.Snake) (P : C) (ι : P ⟶ A.Md ⊗ (H.DF.obj ⊗ A.M))
    (iso : ι ≫ d.adjoint ι = 𝟙 P)
    (range : d.adjoint ι ≫ ι = EndAlgebra.balancing ((A.wireModule hl hs).transport H.host
      (H.host_mul hl) (H.host_unit hl) (H.host_comul hl))) :
    A.FrobeniusProbe hl hs where
  DF := H.DF
  c := H.host
  c_mul := H.host_mul hl
  c_unit := H.host_unit hl
  c_comul := H.host_comul hl
  c_Dmul := H.host_Dmul
  c_Dunit := H.host_Dunit
  P := P
  ι := ι
  iso := iso
  range := range

end HostCorner

end SymPlGH.Evaluation.Odd.Chains
