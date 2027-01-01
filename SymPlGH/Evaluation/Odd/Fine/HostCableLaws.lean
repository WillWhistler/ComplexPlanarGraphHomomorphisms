module

public import SymPlGH.Evaluation.Odd.Fine.HostCable
public import SymPlGH.Evaluation.Odd.Fine.FineNatural
public import SymPlGH.Evaluation.Odd.Fine.PairsPassDensity
public import SymPlGH.Decision.Spaces.Pair.StrandDetectors

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passing slot of the fine cable: units and products (Lemma 15.16)

Lemma 15.16 (`τ` is natural for the COPY of `D_L` and of `D_R`, with both unit
flips; `c_(S,Z)(η_S ⊗ z) = z ⊗ η_S`: the unit of the passing strand passes literally; each passage is an actual
unitary natural for the COPY of both strands, flipping both units, and no relation `R R = I` is used),
Theorem 13.32 (the curl).

The naturality `unit_nat`, `mul_nat` of the opened passages is in the slot of the strand passed
through. The native exchanges carry the same laws in the slot of the passing strand
(`ProbeExchangeUnits.first`, `NativeProbeExchange.copyLeft`); opened, they give:

* `DetectorPassage.UnitFlip X e T`: a point `e` of a detector passes `T` literally,
  `λ⁻¹ (e ▷ T) c_T = ρ⁻¹ (T ◁ e)`; it holds on the unit and is closed under tensor products
  (`UnitFlip.tensor`), and the cable of two detectors (`DetectorPassage.cable`) passes the tensor of two
  such points literally (`UnitFlip.cable`); the cable of the host is that cable
  (`hostCableWord_eq_cablePass`).
* `FineCodeData.exch_unitFlip`, `unitFlip_strand`, `unitFlip_hostWord`: every fine exchange flips the
  unit of the passing strand; the unit of an opened strand passes every opened strand and the host
  literally.
* `FineCodeData.hostCable_unit`: **the unit of the fine host passes the host literally** through its
  cable, `λ⁻¹ (e_H ▷ H) c_H = ρ⁻¹ (H ◁ e_H)`.
* `FineCodeData.exch_copyNatural_left`, `mulFlip_strand`: every fine exchange, and every opened
  exchange, is natural for the product of the passing strand, the product passing as the cable of its
  two inputs.
* `unit_rightTensorCurl`, `FineCodeData.hostCurl_unit`: a unit passing a crossing literally is fixed by
  its curl through the Frobenius cup; so **the curl of the fine host fixes the unit**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A point of a detector passes `T` literally**: `λ⁻¹ (e ▷ T) c_T = ρ⁻¹ (T ◁ e)`. -/
def DetectorPassage.UnitFlip (X : DetectorPassage d) (e : 𝟙_ C ⟶ X.obj) (T : C) : Prop :=
  (λ_ T).inv ≫ (e ▷ T) ≫ X.pass T = (ρ_ T).inv ≫ (T ◁ e)

/-- A point passing two objects literally passes their tensor product literally. -/
theorem DetectorPassage.UnitFlip.tensor {X : DetectorPassage d} {e : 𝟙_ C ⟶ X.obj} {T T' : C}
    (h : X.UnitFlip e T) (h' : X.UnitFlip e T') : X.UnitFlip e (T ⊗ T') := by
  unfold DetectorPassage.UnitFlip at *
  rw [X.tensor]
  calc (λ_ (T ⊗ T')).inv ≫ (e ▷ (T ⊗ T')) ≫ (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫
        (T ◁ X.pass T') ≫ (α_ _ _ _).inv
      = (((λ_ T).inv ≫ (e ▷ T) ≫ X.pass T) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫
          (α_ _ _ _).inv := by monoidal
    _ = (((ρ_ T).inv ≫ (T ◁ e)) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫ (α_ _ _ _).inv := by
        rw [h]
    _ = (T ◁ ((λ_ T').inv ≫ (e ▷ T') ≫ X.pass T')) ≫ (α_ _ _ _).inv := by monoidal
    _ = (T ◁ ((ρ_ T').inv ≫ (T' ◁ e))) ≫ (α_ _ _ _).inv := by rw [h']
    _ = (ρ_ (T ⊗ T')).inv ≫ ((T ⊗ T') ◁ e) := by monoidal

/-- Every point of a detector passes the unit literally. -/
theorem DetectorPassage.unitFlip_unit (X : DetectorPassage d) (e : 𝟙_ C ⟶ X.obj) :
    X.UnitFlip e (𝟙_ C) := by
  unfold DetectorPassage.UnitFlip
  rw [X.unit]
  monoidal

/-- **The cable of two detectors passes the tensor of two literally passing points literally.** -/
theorem DetectorPassage.UnitFlip.cable {X₁ X₂ : DetectorPassage d} {e₁ : 𝟙_ C ⟶ X₁.obj}
    {e₂ : 𝟙_ C ⟶ X₂.obj} {T : C} (h₁ : X₁.UnitFlip e₁ T) (h₂ : X₂.UnitFlip e₂ T) :
    (DetectorPassage.cable X₁ X₂).UnitFlip ((λ_ (𝟙_ C)).inv ≫ (e₁ ⊗ₘ e₂)) T := by
  unfold DetectorPassage.UnitFlip at h₁ h₂ ⊢
  change (λ_ T).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (e₁ ⊗ₘ e₂)) ▷ T) ≫
      ((α_ X₁.obj X₂.obj T).hom ≫ (X₁.obj ◁ X₂.pass T) ≫ (α_ X₁.obj T X₂.obj).inv ≫
        (X₁.pass T ▷ X₂.obj) ≫ (α_ T X₁.obj X₂.obj).hom) =
    (ρ_ T).inv ≫ (T ◁ ((λ_ (𝟙_ C)).inv ≫ (e₁ ⊗ₘ e₂)))
  have ex : (X₁.obj ◁ (T ◁ e₂)) ≫ (α_ X₁.obj T X₂.obj).inv ≫ (X₁.pass T ▷ X₂.obj) =
      (α_ X₁.obj T (𝟙_ C)).inv ≫ (X₁.pass T ▷ 𝟙_ C) ≫ ((T ⊗ X₁.obj) ◁ e₂) := by
    rw [← whisker_exchange, ← Category.assoc, ← Category.assoc]
    congr 1
    simp
  calc (λ_ T).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (e₁ ⊗ₘ e₂)) ▷ T) ≫
        ((α_ X₁.obj X₂.obj T).hom ≫ (X₁.obj ◁ X₂.pass T) ≫ (α_ X₁.obj T X₂.obj).inv ≫
          (X₁.pass T ▷ X₂.obj) ≫ (α_ T X₁.obj X₂.obj).hom)
      = (λ_ T).inv ≫ (e₁ ▷ T) ≫ (X₁.obj ◁ ((λ_ T).inv ≫ (e₂ ▷ T) ≫ X₂.pass T)) ≫
          (α_ X₁.obj T X₂.obj).inv ≫ (X₁.pass T ▷ X₂.obj) ≫ (α_ T X₁.obj X₂.obj).hom := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = (λ_ T).inv ≫ (e₁ ▷ T) ≫ (X₁.obj ◁ (ρ_ T).inv) ≫ ((X₁.obj ◁ (T ◁ e₂)) ≫
          (α_ X₁.obj T X₂.obj).inv ≫ (X₁.pass T ▷ X₂.obj)) ≫ (α_ T X₁.obj X₂.obj).hom := by
        rw [h₂]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((λ_ T).inv ≫ (e₁ ▷ T) ≫ X₁.pass T) ≫ (ρ_ (T ⊗ X₁.obj)).inv ≫ ((T ⊗ X₁.obj) ◁ e₂) ≫
          (α_ T X₁.obj X₂.obj).hom := by
        rw [ex]
        monoidal
    _ = ((ρ_ T).inv ≫ (T ◁ e₁)) ≫ (ρ_ (T ⊗ X₁.obj)).inv ≫ ((T ⊗ X₁.obj) ◁ e₂) ≫
          (α_ T X₁.obj X₂.obj).hom := by rw [h₁]
    _ = (ρ_ T).inv ≫ (T ◁ ((λ_ (𝟙_ C)).inv ≫ (e₁ ⊗ₘ e₂))) := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Fine

section Curl

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Curl

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **Every fine exchange flips the unit of the passing strand** (Lemma 15.16): `s` passing `t`
carries `1_s ⊗ e_b` to `e_b ⊗ 1_s`. -/
theorem exch_unitFlip (s t : Bool) :
    d.exch s t * ((onesCol (FineProbeLabel S T s) ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T t))ᴴ) =
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ onesCol (FineProbeLabel S T s)) *
        (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T t))ᴴ := by
  have hM : (onesCol (FineProbeLabel S T s) ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T t))ᴴ =
      Matrix.of fun (q : FineProbeLabel S T s × FineProbeLabel S T t) z => if q.2 = z then (1 : ℂ) else 0 := by
    ext ⟨y, w⟩ z
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
      CodeFamily.Carrier.leftUnitorMat, eq_comm]
    split_ifs <;> simp
  have hN : ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ onesCol (FineProbeLabel S T s)) *
      (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T t))ᴴ =
      Matrix.of fun (q : FineProbeLabel S T t × FineProbeLabel S T s) z => if q.1 = z then (1 : ℂ) else 0 := by
    ext ⟨z', c⟩ z
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
      CodeFamily.Carrier.rightUnitorMat, eq_comm]
    split_ifs <;> simp
  rw [hM, hN]
  ext ⟨y, w⟩ z
  have hs := (d.F.exchange s t).units.first y w z
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hs

/-- **Every fine exchange is natural for the COPY of the passing strand** (Lemma 15.16): the
product of `s` passes `t` as the cable of its two inputs. -/
theorem exch_copyNatural_left (s t : Bool) :
    d.exch s t * ((coordinateCopy (C := FineProbeLabel S T s))ᴴ ⊗ₖ
        (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ
          (coordinateCopy (C := FineProbeLabel S T s))ᴴ) *
        (CodeFamily.Carrier.assocMat (FineProbeLabel S T t) (FineProbeLabel S T s) (FineProbeLabel S T s))ᴴ *
        (d.exch s t ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ)) *
        CodeFamily.Carrier.assocMat (FineProbeLabel S T s) (FineProbeLabel S T t) (FineProbeLabel S T s) *
        ((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ d.exch s t) *
        (CodeFamily.Carrier.assocMat (FineProbeLabel S T s) (FineProbeLabel S T s) (FineProbeLabel S T t))ᴴ := by
  have h := (d.F.exchange s t).copyLeft
  unfold MatrixPassNatural at h
  rw [← cableMat_eq_successive] at h
  simp only [cableMat, Matrix.mul_assoc] at h ⊢
  exact h

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The unit of an opened strand passes every opened strand literally.** -/
theorem unitFlip_strand (p' p : Bool) :
    ((d.codeExchange R hV hp pass).detector p').UnitFlip (d.codeAlgebra R hV hp pass p').unit
      (d.strandLine R hV hp pass p) := by
  unfold DetectorPassage.UnitFlip
  rw [d.codeUnit_eq R hV hp pass p']
  exact tensorOpened_unitFlip (d.passes_unitC R hV) (d.strand_hom_unit p') (d.exch_hom p' p) (pass p')
    (pass p) (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p')
    (passesCarrier_tensor R hV hp _ _ (d.passes_unitC R hV) (pass p))
    (passesCarrier_tensor R hV hp _ _ (pass p) (d.passes_unitC R hV)) (d.exch_unitFlip p' p)

/-- **Every opened exchange is natural for the product of the passing strand**: the product passes as
the cable of its two inputs. -/
theorem mulFlip_strand (p' p : Bool) :
    ((d.codeAlgebra R hV hp pass p').mul ▷ d.strandLine R hV hp pass p) ≫ d.openedExch R hV hp pass p' p =
      (α_ _ _ _).hom ≫ (d.strandLine R hV hp pass p' ◁ d.openedExch R hV hp pass p' p) ≫ (α_ _ _ _).inv ≫
        (d.openedExch R hV hp pass p' p ▷ d.strandLine R hV hp pass p') ≫ (α_ _ _ _).hom ≫
        (d.strandLine R hV hp pass p ◁ (d.codeAlgebra R hV hp pass p').mul) := by
  rw [d.codeMul_eq R hV hp pass p']
  exact tensorOpened_mulNatural (d.strand_hom_copy p') (d.exch_hom p' p) (pass p') (pass p)
    (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p')
    (passesCarrier_tensor R hV hp _ _ (pass p') (pass p'))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass p' p))
    (passesCarrier_tensor R hV hp _ _ (passesCarrier_tensor R hV hp _ _ (pass p') (pass p')) (pass p))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass p p'))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p' p) (pass p'))
    (passesCarrier_tensor R hV hp _ _ (pass p) (passesCarrier_tensor R hV hp _ _ (pass p') (pass p')))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p p') (pass p'))
    (d.exch_copyNatural_left p' p)

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
