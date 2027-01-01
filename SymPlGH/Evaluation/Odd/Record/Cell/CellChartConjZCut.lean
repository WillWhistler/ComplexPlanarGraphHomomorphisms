module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjZ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Conjugated cut anchors: the anchor rule at a cut position for the slot-conjugate class (Section 15)

Lemma 15.16 (the anchor rule on the block of each position), Lemma 15.16 (the realized unit,
cut by a position, as the anchor), Lemma 15.17.

At the cell of a support pair, for an actual map `h : A → B` of words with anchors `g₀ h = h₀` whose target anchor
has an actual map back `r₀` of composite `c • ε`, `ε` an actual idempotent closed arrow absorbed by `h` on the right:

* `comp_ract_eq_iff`: a map absorbs the right action of a closed arrow exactly when it absorbs its whiskering;
* `conj_absorb`: **the absorption of `ε` by `h` is carried to every pair of slot conjugates** of `h` and `ε`;
* `conjAncZ_of_retract`: the conjugated anchors with their cut retractions `hα ρ = zα` and the absorption of `zα` by
  the conjugates of `h`, the hypothesis of `conjLift_of_conjAnchorZ`;
* `conjLift_of_conjAnchorZ`: **the realization of `h` and its slot-conjugate class are natural for the lifts**;
* `conjLift_of_cutAnchorZ`: the same for a map of words with cut anchors (`CutState`), realized at the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section RactWhisker

variable {K : Type*} [Category K] [MonoidalCategory K]

/-- **A map absorbs the right action of a closed arrow `z` exactly when its right whiskering by the unit absorbs the
whiskering of `z`.** -/
theorem rightWhisker_unit_eq {X Y : K} (f : X ⟶ Y) : f ▷ 𝟙_ K = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv := by
  rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **A map absorbs the right action of a closed arrow `z` exactly when its right whiskering by the unit absorbs the
whiskering of `z`.** -/
theorem comp_ract_eq_iff {X Y : K} (f : X ⟶ Y) (z : 𝟙_ K ⟶ 𝟙_ K) :
    (f ▷ 𝟙_ K) ≫ (Y ◁ z) = f ▷ 𝟙_ K ↔ f ≫ ract z Y = f := by
  rw [rightWhisker_unit_eq f]
  constructor
  · intro h
    have e := congrArg (fun t => (ρ_ X).inv ≫ t ≫ (ρ_ Y).hom) h
    simpa only [ract, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e
  · intro h
    calc ((ρ_ X).hom ≫ f ≫ (ρ_ Y).inv) ≫ (Y ◁ z) = (ρ_ X).hom ≫ (f ≫ ract z Y) ≫ (ρ_ Y).inv := by
          simp only [ract, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv := by rw [h]

/-- An endomorphism conjugated by two coherences of an object with itself is the endomorphism. -/
theorem eqToHom_conj_self {X : K} (p q : X = X) (g : X ⟶ X) : eqToHom p ≫ g ≫ eqToHom q = g := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **A map conjugated by two maps absorbs a closed arrow after whiskering** when the map absorbs it. -/
theorem whisker_absorb_of_conj {X X' Y Y' : K} (a : X' ⟶ X) (f : X ⟶ Y) (b : Y ⟶ Y') {z z' : 𝟙_ K ⟶ 𝟙_ K}
    (hz : z' = z) (h : f ≫ ract z Y = f) : ((a ≫ f ≫ b) ▷ 𝟙_ K) ≫ (Y' ◁ z') = (a ≫ f ≫ b) ▷ 𝟙_ K := by
  subst hz
  refine (comp_ract_eq_iff _ _).2 ?_
  rw [Category.assoc, Category.assoc, ← ract_natural, ← Category.assoc f, h]

end RactWhisker

section RealizeAbsorb

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Detectors.Alpha.Realized D L)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Cancelling two isomorphisms around a composite. -/
theorem iso_conj_cancel {P Q R S : C} (a : P ≅ Q) (b : S ≅ R) (x : Q ⟶ R) (y : R ⟶ R)
    (h : (a.hom ≫ x ≫ b.inv) ≫ (b.hom ≫ y ≫ b.inv) = a.hom ≫ x ≫ b.inv) : x ≫ y = x := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [cancel_epi, ← Category.assoc, cancel_mono] at h
  exact h

/-- **The realization of a map whose whiskering by the empty word absorbs a closed arrow absorbs the realization of
the arrow**, for a target word realized by a unitary. -/
theorem realize_ract_of_whisker {U V : FreeMonoidalCategory L} (hV : A.rproj V = 𝟙 _)
    (hu : A.rproj FreeMonoidalCategory.unit = 𝟙 _) (f : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj V)
    (z : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit)
    (h : (f ▷ Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit) ≫ (Detectors.Alpha.aread A.obj V ◁ z) =
      f ▷ Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit) :
    A.realize f ≫ ract (A.realize z) (D.wordObj (A.rword V)) = A.realize f := by
  have e1 := realize_whiskerRight_of_rproj A (U := U) (W := V) hu f
  have e2 := realize_whiskerLeft_of_rproj A (U := FreeMonoidalCategory.unit) (W := FreeMonoidalCategory.unit) hV z
  have e0 := Detectors.Alpha.Realized.realize_comp A (U := U.tensor FreeMonoidalCategory.unit)
    (V := V.tensor FreeMonoidalCategory.unit) (W := V.tensor FreeMonoidalCategory.unit)
    (f ▷ Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit) (Detectors.Alpha.aread A.obj V ◁ z)
  have e := e0.symm.trans (congrArg (A.realize (U := U.tensor FreeMonoidalCategory.unit)
    (V := V.tensor FreeMonoidalCategory.unit)) h)
  rw [e1, e2] at e
  exact (comp_ract_eq_iff _ _).1 (iso_conj_cancel _ _ _ _ e)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A map followed by `c⁻¹` times a map of composite `c • e` is `e` (`c ≠ 0`). -/
theorem comp_inv_smul {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z} {c : ℂ} (hc : c ≠ 0)
    (h : f ≫ g = c • e) : f ≫ (c⁻¹ • g) = e := by
  rw [Linear.comp_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A realized map followed by a realized map with composite a multiple of a map. -/
theorem realize_comp_smul {U₀ U : FreeMonoidalCategory L}
    {g : Detectors.Alpha.aread A.obj U₀ ⟶ Detectors.Alpha.aread A.obj U}
    {r : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj U₀}
    {e : Detectors.Alpha.aread A.obj U₀ ⟶ Detectors.Alpha.aread A.obj U₀} {c : ℂ} (h : g ≫ r = c • e) :
    A.realize g ≫ A.realize r = c • A.realize e := by
  rw [← Detectors.Alpha.Realized.realize_comp, h, realize_smul_alpha]

end RealizeAbsorb

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY

/-! ### Slot conjugation of whiskerings and absorption -/

/-- The conjugation by a member of the slot-conjugate class commutes with the opened transport of a left
whiskering. -/
theorem kronConj_whiskerLeftTr_class {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    (Z : Detectors.Alpha.AWords (LObjY)) {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    kronConj α (whiskerLeftTr Y Z X) = whiskerLeftTr Y Z (kronConj α X) := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · rw [kronConj_by_one, kronConj_by_one]
  · exact kronConj_whiskerLeftTr Y g Z X
  · rw [← kronConj_kronConj, ← kronConj_kronConj, kronConj_whiskerLeftTr Y g₁, kronConj_whiskerLeftTr Y g₀]

/-- The conjugation by a member of the slot-conjugate class commutes with the opened transport of a right
whiskering. -/
theorem kronConj_whiskerRightTr_class {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    (Z : Detectors.Alpha.AWords (LObjY)) {U W : Detectors.Alpha.AWords (LObjY)}
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ) :
    kronConj α (whiskerRightTr Y Z X) = whiskerRightTr Y Z (kronConj α X) := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · rw [kronConj_by_one, kronConj_by_one]
  · exact kronConj_whiskerRightTr Y g Z X
  · rw [← kronConj_kronConj, ← kronConj_kronConj, kronConj_whiskerRightTr Y g₁, kronConj_whiskerRightTr Y g₀]

/-- The Kronecker conjugation is homogeneous. -/
theorem kronConj_smul' {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (c : ℂ) (G : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ) :
    kronConj α (c • G) = c • kronConj α G := by
  simp only [kronConj, Matrix.mul_smul, Matrix.smul_mul]

variable {Y}

set_option maxHeartbeats 1800000 in
/-- **The absorption of a closed arrow by a map is carried to the slot conjugates** (Lemma 15.16): if the right
whiskering of `h` by the empty word absorbs `ε` on the right, then that of every map with the conjugated transport of
`h` absorbs every map with the conjugated transport of `ε`. -/
theorem conj_absorb {A B : (onePairRead Y).𝒜} {h : A ⟶ B}
    {ε : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []}
    (hab : (h.hom ▷ ((onePairRead Y).wire []).obj) ≫ (B.obj ◁ ε.hom) = h.hom ▷ ((onePairRead Y).wire []).obj)
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α) {ψ : A ⟶ B}
    (tψ : OpenedTr Y ψ.hom (kronConj α ((CTY) h.hom)))
    {εα : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []}
    (tε : OpenedTr Y εα.hom (kronConj α ((CTY) ε.hom))) :
    (ψ.hom ▷ ((onePairRead Y).wire []).obj) ≫ (B.obj ◁ εα.hom) = ψ.hom ▷ ((onePairRead Y).wire []).obj := by
  have hZ : cellWireWords Y ((onePairRead Y).wire []).obj := ((onePairRead Y).wire []).property
  have hB : cellWireWords Y B.obj := B.property
  have t1 := OpenedTr.whiskerRight Y hZ (openedTr_self Y h.hom)
  have t2 := OpenedTr.whiskerLeft Y hB (openedTr_self Y ε.hom)
  have t12 := OpenedTr.comp Y t1 t2
  have t12' := OpenedTr.congr Y hab t12
  have u := OpenedTr.unique Y t12' t1
  have s1 := OpenedTr.whiskerRight Y hZ tψ
  have s2 := OpenedTr.whiskerLeft Y hB tε
  have s := OpenedTr.comp Y s1 s2
  have k1 := cellTransport_of_openedTr Y s
  have k2 := cellTransport_of_openedTr Y s1
  have cL := kronConj_whiskerLeftTr_class Y hα B.obj ((CTY) ε.hom)
  have cR := kronConj_whiskerRightTr_class Y hα ((onePairRead Y).wire []).obj ((CTY) h.hom)
  have cM := kronConj_mul hα.unitary (whiskerRightTr Y ((onePairRead Y).wire []).obj ((CTY) h.hom))
    (whiskerLeftTr Y B.obj ((CTY) ε.hom))
  rw [← cL, ← cR, ← cM, u] at k1
  exact (CTinjY) (k1.trans (cR.trans k2.symm))

/-- **The realization of a map whose whiskering absorbs a closed arrow absorbs its realization on the right.** -/
theorem realize_ract_of_absorb {A B : (onePairRead Y).𝒜} {f : A ⟶ B}
    {ε : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []}
    (hab : (f.hom ▷ ((onePairRead Y).wire []).obj) ≫ (B.obj ◁ ε.hom) = f.hom ▷ ((onePairRead Y).wire []).obj) :
    (AlphY).realize f.hom.hom ≫ ract ((AlphY).realize ε.hom.hom) _ = (AlphY).realize f.hom.hom := by
  exact realize_ract_of_whisker (AlphY) (rproj_wire Y B.property) (rproj_unit Y) f.hom.hom ε.hom.hom
    (congrArg InducedCategory.Hom.hom hab)

/-- **The realization at the pair of a map absorbing a closed arrow absorbs the realization of the arrow.** -/
theorem realizeWire_absorb {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {ε : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))}
    (habs : (AlphY).realize g.hom ≫ ract ((AlphY).realize ε.hom) _ = (AlphY).realize g.hom) :
    ((Y.realizeWire g).hom ▷ ((onePairRead Y).wire []).obj) ≫
        (((onePairRead Y).wire ((AlphY).rword W)).obj ◁ (Y.realizeWire ε).hom) =
      (Y.realizeWire g).hom ▷ ((onePairRead Y).wire []).obj := by
  have hE : (Y.realizeWire ε).hom.hom = (AlphY).realize ε.hom :=
    eqToHom_conj_self (Y.wire_aread ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))
      (Y.wire_aread ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))).symm ((AlphY).realize ε.hom)
  exact InducedCategory.hom_ext (whisker_absorb_of_conj (eqToHom (Y.wire_aread ((AlphY).rword U)))
    ((AlphY).realize g.hom) (eqToHom (Y.wire_aread ((AlphY).rword W)).symm) hE habs)

/-! ### Conjugated anchors with cut retractions -/

set_option maxHeartbeats 1400000 in
/-- **A map with the conjugated transport of a state with an actual map back of composite `c • ε` retracts onto the
realization of the conjugate of `ε`** (`c ≠ 0`). -/
theorem conj_retractZ {B : (onePairRead Y).𝒜} {h₀ : (onePairRead Y).wire [] ⟶ B}
    {r₀ : B ⟶ (onePairRead Y).wire []} (hr : (onePairRead Y).act r₀) {c : ℂ} (hc : c ≠ 0)
    {ε : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []} (eb : h₀.hom ≫ r₀.hom = c • ε.hom)
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    {hα' : (onePairRead Y).wire [] ⟶ B} (th : OpenedTr Y hα'.hom (kronConj α ((CTY) h₀.hom)))
    {εα : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []}
    (tε : OpenedTr Y εα.hom (kronConj α ((CTY) ε.hom))) :
    ∃ ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _,
      (AlphY).realize hα'.hom.hom ≫ ρ = (AlphY).realize εα.hom.hom := by
  have hmem : kronConj α (cmpFM Y r₀) ∈ (CompY).mem ((CBaseY) B.obj) ((CBaseY) ((onePairRead Y).wire []).obj) := by
    rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
    · exact (kronConj_by_one (cmpFM Y r₀)).symm ▸ (openedTr_of_act Y hr).2
    · exact cmpFM_conj_mem Y hr g
    · exact kronConj_kronConj (Y.O.res.α g₀) (Y.O.res.α g₁) (cmpFM Y r₀) ▸ cmpFM_conj₂_mem Y hr g₀ g₁
  obtain ⟨ρα, tρ, -⟩ := exists_openedTr_of_mem₂ Y hmem
  have hcε : (CTY) (c • εα.hom) = kronConj α ((CTY) (c • ε.hom)) := by
    rw [cellTransport_smul, cellTransport_smul, cellTransport_of_openedTr Y tε, kronConj_smul' Y]
  have e' : hα'.hom ≫ ρα.hom = c • εα.hom :=
    conj_anchor_eq₂ (𝒞 := Detectors.Alpha.AWords (LObjY)) (fun A => Fine.wordTy (YB) ((CBaseY) A))
      (fun f => (CTY) f) (fun h => (CTinjY) h) (fun f g => (CTcompY) f g) hα.unitary eb
      ((cellTransport_of_openedTr Y tρ).trans
        (congrArg (kronConj α) (cellTransport_of_openedTr Y (openedTr_of_act Y hr).1).symm))
      (cellTransport_of_openedTr Y th) hcε
  have e2' : hα'.hom.hom ≫ ρα.hom.hom = c • εα.hom.hom := congrArg InducedCategory.Hom.hom e'
  have e2 : (AlphY).realize hα'.hom.hom ≫ (AlphY).realize ρα.hom.hom = c • (AlphY).realize εα.hom.hom :=
    realize_comp_smul (AlphY) e2'
  exact ⟨c⁻¹ • (AlphY).realize ρα.hom.hom, comp_inv_smul hc e2⟩

set_option maxHeartbeats 4300000 in
/-- **The conjugated anchors with cut retractions** (Section 15): from anchors `g₀ h = h₀` carrying their
conjugates, an actual map back `r₀` with `h₀ r₀ = c • ε` (`c ≠ 0`, `ε` an actual idempotent closed arrow) and the
absorption of `ε` by `h`, for every conjugation `α` of the class: conjugated anchors natural for the lifts, a scalar
`z` (the realized conjugate of `ε`) onto which the conjugated target anchor retracts, and the absorption of `z` by
every map with the conjugated transport of `h`. -/
theorem conjAncZ_of_retract {A B : (onePairRead Y).𝒜} {h : A ⟶ B} (hh : (onePairRead Y).act h)
    {g₀ : (onePairRead Y).wire [] ⟶ A} {h₀ : (onePairRead Y).wire [] ⟶ B} (ng : ConjNat Y g₀) (nh : ConjNat Y h₀)
    {r₀ : B ⟶ (onePairRead Y).wire []} (hr : (onePairRead Y).act r₀) {c : ℂ} (hc : c ≠ 0)
    {ε : (onePairRead Y).wire [] ⟶ (onePairRead Y).wire []} (hε : (onePairRead Y).act ε) (hεi : ε ≫ ε = ε)
    (eb : h₀.hom ≫ r₀.hom = c • ε.hom)
    (hab : (h.hom ▷ ((onePairRead Y).wire []).obj) ≫ (B.obj ◁ ε.hom) = h.hom ▷ ((onePairRead Y).wire []).obj) :
    ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α →
      ∃ (gα : (onePairRead Y).wire [] ⟶ A) (hα : (onePairRead Y).wire [] ⟶ B) (z : 𝟙_ _ ⟶ 𝟙_ _)
        (ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _),
        OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom)) ∧ OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom)) ∧
        (AlphY).realize hα.hom.hom ≫ ρ = z ∧
        ∀ ψ : A ⟶ B, OpenedTr Y ψ.hom (kronConj α (cmpFM Y h)) →
          (AlphY).realize ψ.hom.hom ≫ ract z _ = (AlphY).realize ψ.hom.hom := by
  intro α hα
  obtain ⟨gα, tg, ngα⟩ := ng α hα
  obtain ⟨hα', th, nhα⟩ := nh α hα
  obtain ⟨εα, tε, -⟩ := ConjNat.of_idem hε hεi α hα
  obtain ⟨ρ, hρ⟩ := conj_retractZ hr hc eb hα th tε
  have hct : (CTY) h.hom = cmpFM Y h := cellTransport_of_openedTr Y (openedTr_of_act Y hh).1
  exact ⟨gα, hα', (AlphY).realize εα.hom.hom, ρ, tg, th, ngα, nhα, hρ, fun ψ tψ =>
    realize_ract_of_absorb (conj_absorb hab hα (openedTr_of_eq Y tψ (congrArg (kronConj α) hct.symm)) tε)⟩

/-- **The slot-conjugate class of an actual map is carried by the lifts of the cell, from conjugated anchors with cut
retractions** (Lemma 15.16 at the position of the cut, Lemmas 15.16 and 15.17): `conjLift_of_conjAnchor` with the
conjugated target anchors retracting onto closed arrows absorbed by the conjugates of the map. -/
theorem conjLift_of_conjAnchorZ {A B : (onePairRead Y).𝒜} {h : A ⟶ B} (hh : (onePairRead Y).act h)
    (g₀ : (onePairRead Y).wire [] ⟶ A) (h₀ : (onePairRead Y).wire [] ⟶ B) (e : g₀ ≫ h = h₀)
    (anc : ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α →
      ∃ (gα : (onePairRead Y).wire [] ⟶ A) (hα : (onePairRead Y).wire [] ⟶ B) (z : 𝟙_ _ ⟶ 𝟙_ _)
        (ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _),
        OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom)) ∧ OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom)) ∧
        (AlphY).realize hα.hom.hom ≫ ρ = z ∧
        ∀ ψ : A ⟶ B, OpenedTr Y ψ.hom (kronConj α (cmpFM Y h)) →
          (AlphY).realize ψ.hom.hom ≫ ract z _ = (AlphY).realize ψ.hom.hom) :
    ConjLiftForm (Y := Y) h := by
  have key : ∀ (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ), SlotConjClass Y α → ∀ (ψ : A ⟶ B) (Xψ : Matrix
      (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) B.obj)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) A.obj)) ℂ),
      Xψ = kronConj α (cmpFM Y h) → OpenedTr Y ψ.hom Xψ → (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
    intro α hα ψ Xψ hX tψ fψ
    subst hX
    obtain ⟨gα, hα', z, ρ, tg, th, ng, nh, hρ, hz⟩ := anc α hα
    exact conjClass_natural_of_conjAnchorZ Y hh e hα.unitary tg th ng nh hρ tψ fψ (hz ψ tψ)
  exact ⟨key 1 (Or.inl rfl) h _ (kronConj_by_one _).symm (openedTr_of_act Y hh).1 (realize_wholeBank_of_act Y hh),
    fun g₁ ψ tψ fψ => key _ (Or.inr (Or.inl ⟨g₁, rfl⟩)) ψ _ rfl tψ fψ,
    fun g₀' g₁ ψ tψ fψ => key _ (Or.inr (Or.inr ⟨g₀', g₁, rfl⟩)) ψ _ (kronConj_kronConj _ _ _) tψ fψ⟩

/-! ### Cut anchors at the pair -/

section CutAnchor

variable {A B : Detectors.Alpha.AWords (LObjY)} {h : A ⟶ B} (hh : h.hom ∈ (EActY).actual)
  {g₀ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ A} {h₀ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ B}
  (e : g₀ ≫ h = h₀) (hg₀ : CutState (Y := Y) g₀) (hh₀ : CutState (Y := Y) h₀)
  {r₀ : B ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))} (hr : r₀.hom ∈ (EActY).actual) {c : ℂ} (hc : c ≠ 0)
  {ε : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))} (hε : ε.hom ∈ (EActY).actual)
  (hεi : ε ≫ ε = ε) (hback : h₀ ≫ r₀ = c • ε)
  (habs : (AlphY).realize h.hom ≫ ract ((AlphY).realize ε.hom) _ = (AlphY).realize h.hom)

include hh e hg₀ hh₀ hr hc hε hεi hback habs

/-- **B2 at a cut anchor at a position** (Lemma 15.16 at the position of the cut): an actual map carrying a
cut state to a cut state with an actual map back of composite `c • ε`, `ε` an actual idempotent closed arrow absorbed
by the realization of the map, has its realization and slot-conjugate class natural for the lifts of the cell. -/
theorem conjLift_of_cutAnchorZ : ConjLiftForm (Y := Y) (Y.realizeWire h) := by
  have hb : (Y.realizeWire h₀).hom ≫ (Y.realizeWire r₀).hom = c • (Y.realizeWire ε).hom :=
    (congrArg (fun φ => φ.hom) (realizeWire_comp Y h₀ r₀)).symm.trans
      ((congrArg (fun t => (Y.realizeWire t).hom) hback).trans (realizeWire_smul c ε))
  have hεi' : Y.realizeWire ε ≫ Y.realizeWire ε = Y.realizeWire ε :=
    (realizeWire_comp Y ε ε).symm.trans (congrArg Y.realizeWire hεi)
  exact conjLift_of_conjAnchorZ (realizeWire_act' hh) (Y.realizeWire g₀) (Y.realizeWire h₀)
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire e))
    (conjAncZ_of_retract (realizeWire_act' hh) hg₀.conj_nat hh₀.conj_nat (realizeWire_act' hr) hc
      (realizeWire_act' hε) hεi' hb (realizeWire_absorb habs))

end CutAnchor

end RNatCell

end SymPlGH.Evaluation.Odd.Record
