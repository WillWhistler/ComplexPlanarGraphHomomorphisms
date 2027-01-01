module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitConj
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the unit, the product and the passages of a code of the cell from its unit (Section 15)

See Section 15.

At the cell of a support pair:

* `CutState`: a state of words whose realization is a state passed literally by the lifts with a fixed transport,
  followed by an actual idempotent; closed under multiples and products (`CutState.smul`, `CutState.tensor`); the
  unscaled unit of the host, the seed tensors and the states of the wire letters factor;
* `conj_retract`, `conjAnc_of_retract`: the conjugated anchors from anchors carrying their conjugates and an actual
  map back from the target anchor;
* `conjLift_codeUnit`, `conjLift_codeMul`, `conjLift_codePass`: **B2 at the unit, the product and the passages** of a
  code whose unit factors and has Gram `c • 1`, in the form of the slot-conjugate class carried by the lifts
  (`ConjLiftForm`); at the uncut host code and the code of the centre (`conjLift_whole*`, `conjLift_centre*`).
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

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}
  {D : ChainData d act}

/-- If `f ≫ g = c • 𝟙` with `c ≠ 0`, then `c⁻¹ • g` is a retraction of `f`. -/
theorem smul_retract {A B : 𝒞} {f : A ⟶ B} {g : B ⟶ A} {c : ℂ} (hc : c ≠ 0) (h : f ≫ g = c • 𝟙 A) :
    f ≫ (c⁻¹ • g) = 𝟙 A := by
  rw [Linear.comp_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Identifications of objects commute with scalar multiples. -/
theorem smul_conj_eqToHom {A A' B B' : 𝒞} (a : A = A') (b : B' = B) (c : ℂ) (f : A' ⟶ B') :
    eqToHom a ≫ (c • f) ≫ eqToHom b = c • (eqToHom a ≫ f ≫ eqToHom b) := by
  rw [Linear.smul_comp, Linear.comp_smul]

/-- A realized state followed by a realized map back of composite `c • 1`. -/
theorem realize_back_smul {L : Type} (A : Detectors.Alpha.Realized D L) {U₀ U : FreeMonoidalCategory L}
    (hU₀ : A.rproj U₀ = 𝟙 _) {g : Detectors.Alpha.aread A.obj U₀ ⟶ Detectors.Alpha.aread A.obj U}
    {r : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj U₀} {c : ℂ} (h : g ≫ r = c • 𝟙 _) :
    A.realize g ≫ A.realize r = c • 𝟙 _ := by
  rw [← Detectors.Alpha.Realized.realize_comp, h, realize_smul_alpha, Detectors.Alpha.Realized.realize_id, hU₀]

end Generic

namespace RNatCell

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)






















variable {Y}

/-! ### States that factor as a fixed natural state followed by an actual idempotent -/

/-- **A state of words whose realization is a state passed literally by the lifts with a fixed transport, followed by
an actual idempotent.** -/
def CutState {U : Detectors.Alpha.AWords (LObjY)} (g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U) : Prop :=
  ∃ (φ : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj ((AlphY).rword U))
    (E : (ExtCY).wordObj ((AlphY).rword U) ⟶ (ExtCY).wordObj ((AlphY).rword U)),
    (AlphY).realize g.hom = φ ≫ E ∧ TFix Y ((TEY) φ) ∧
      (∀ y : Bool ⊕ Bool, ((Y.codeLifts y).wordPassage ((AlphY).rword U)).Transparent φ) ∧
      E ∈ (EActY).actual ∧ E ≫ E = E

/-- **A state that factors carries its slot conjugates in the reading at the pair.** -/
theorem CutState.conj_nat {U : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (hg : CutState g) : ConjNat Y (Y.realizeWire g) := by
  obtain ⟨φ, E, h, hfix, htr, hE, hidem⟩ := hg
  exact conjNat_realizeWire_state g h hfix
    (fun y => wordNatural_of_transparent (Y.codeLifts y).letterPassage _ (htr y)) hE hidem

/-- **The product state of two states that factor factors.** -/
theorem CutState.tensor {U U' : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    {g' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (hg : CutState g) (hg' : CutState g') :
    CutState ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (g ⊗ₘ g')) := by
  obtain ⟨φ, E, h, hfix, htr, hE, hidem⟩ := hg
  obtain ⟨φ', E', h', hfix', htr', hE', hidem'⟩ := hg'
  have hr : (AlphY).realize ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (g ⊗ₘ g')).hom =
      ((λ_ _).inv ≫ (φ ⊗ₘ φ') ≫ ((ExtCY).appendIso _ _).inv) ≫
        (((ExtCY).appendIso _ _).hom ≫ (E ⊗ₘ E') ≫ ((ExtCY).appendIso _ _).inv) :=
    ((realize_tensor_states (AlphY) g.hom g'.hom).trans
      (congrArg₂ (fun a b => (λ_ _).inv ≫ (a ⊗ₘ b) ≫ ((ExtCY).appendIso _ _).inv) h h')).trans
      (tensor_states_cut _ _ _ _ _)
  exact ⟨_, _, hr, tfix_comp (tfix_leftUnitor_inv (extCoiso_empty _)) (tfix_comp (tfix_tensorHom hfix hfix')
      (tfix_appendIso_inv _ _)), fun y => transparent_append (Y.codeLifts y).letterPassage (htr y) (htr' y),
    conj_tensor₂_actual _ ((ExtCY).appendIso_hom_actual _ _) ((ExtCY).appendIso_inv_actual _ _) hE hE',
    conj_tensor₂_idem _ hidem hidem'⟩

/-- **The unscaled unit of the host factors** (for Lemma 15.17): the tensor of the uncut powers of the realized units
followed by the tensor of the cuts of their letters. -/
theorem cutState_hostUnit₀ : CutState (Y := Y) (Unit₀Y) := by
  have hpos := cellUnitReal_pos Y
  exact ⟨_, _, realize_liftHostUnit₀ (UReal) (fun k => ((UReal) k).retract) (LiftsY)
      (fun k => ((UReal) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY) Y.symm,
    tfix_comp (tfix_leftUnitor_inv (extCoiso_empty _)) (tfix_comp (tfix_tensorHom (tfix_unitPowCut true _)
      (tfix_unitPowCut false _)) (tfix_appendIso_inv _ _)),
    fun y => transparent_append (Y.codeLifts y).letterPassage
      (unitPowCut_transparent (UReal) (ChainData.FamilyLaws.mate (D := ExtCY) (S := (ExtCY).side) _)
        (Y.codeLifts y) true _)
      (unitPowCut_transparent (UReal) (ChainData.FamilyLaws.mate (D := ExtCY) (S := (ExtCY).side) _)
        (Y.codeLifts y) false _),
    conj_tensor₂_actual ((ExtCY).appendIso _ _) ((ExtCY).appendIso_hom_actual _ _)
      ((ExtCY).appendIso_inv_actual _ _) (powCut_actual (UReal) (fun b => (hpos b).1) true _)
      (powCut_actual (UReal) (fun b => (hpos b).1) false _),
    conj_tensor₂_idem ((ExtCY).appendIso _ _) (powCut_idem (UReal) (fun b => (hpos b).2) true _)
      (powCut_idem (UReal) (fun b => (hpos b).2) false _)⟩


/-- The unit of the probe of side `b` as a state of its letter. -/
abbrev probeLetterUnit (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk ((ExtCY).side b).probe.unit

/-- **The unit of a probe as a state of its letter factors** (Section 15): its realization is the uncut nested cup
followed by the cut of the letters `W` by the position of the probe. -/
theorem cutState_probeUnit (b : Bool) : CutState (Y := Y) (probeLetterUnit (Y := Y) b) := by
  have hpos := cellUnitReal_pos Y b
  have hr : (AlphY).realize (probeLetterUnit (Y := Y) b).hom =
      (((UReal) b).κ • (ExtCY).nestedCup (𝟙 _)) ≫ (ExtCY).cutPair ((UReal) b).pos :=
    ((congrArg (· ≫ _) ((EDagY).adjoint_id _)).trans (Category.id_comp _)).trans
      (((UReal) b).unit_eq.trans ((congrArg (((UReal) b).κ • ·) ((ExtCY).nestedCup_eq_cut _)).trans
        (Linear.smul_comp _ _ _ _ _ _).symm))
  exact ⟨_, _, hr, tfix_smul' tfix_nestedCup_one _, fun y => Passage.transparent_smul _
      (ChainData.nestedCup_one_lift_transparent (ChainData.FamilyLaws.mate (D := ExtCY) (S := (ExtCY).side) _)
        (Y.codeLifts y)),
    (ExtCY).cutPair_actual hpos.1, (ExtCY).cutPair_idem hpos.2⟩

/-- A multiple of a state that factors factors. -/
theorem CutState.smul {U : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (hg : CutState g) (c : ℂ) : CutState (c • g) := by
  obtain ⟨φ, E, h, hfix, htr, hE, hidem⟩ := hg
  exact ⟨c • φ, E, (realize_smul_alpha (AlphY) c g.hom).trans ((congrArg (c • ·) h).trans
      (Linear.smul_comp _ _ _ _ _ _).symm), tfix_smul' hfix c, fun y => Passage.transparent_smul _ (htr y), hE,
    hidem⟩

/-- The state of a wire letter as a state of its one-letter word over the alphabet of the cell. -/
abbrev wireLetterState (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ wireLetterWord Y b :=
  InducedCategory.homMk (wireState (ExtCY) b)

/-- The left inverse of the state of a wire letter. -/
abbrev wireLetterRetr (b : Bool) : wireLetterWord Y b ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk (wireRetr (ExtCY) b)

/-- The retraction of the wire letter is actual. -/
theorem wireLetterRetr_actual (b : Bool) : (wireLetterRetr (Y := Y) b).hom ∈ (EActY).actual := by
  cases b
  · exact (EActY).adjoint_mem (ExtCY).seed_actual
  · exact (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ (ExtCY).seed_actual) (ExtCY).cap_actual)

/-- **The state of a wire letter factors**, with the identity as idempotent. -/
theorem cutState_wireLetter (b : Bool) : CutState (Y := Y) (wireLetterState (Y := Y) b) := by
  obtain ⟨ha, G, hG⟩ := cellRead_wireState Y b
  have hr : (AlphY).realize (wireLetterState (Y := Y) b).hom =
      (wireState (ExtCY) b ≫ (ρ_ ((ExtCY).letter b)).inv) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (congrArg (· ≫ _) ((EDagY).adjoint_id _)).trans (Category.id_comp _)
  exact ⟨_, _, hr, tfix_comp (tfix_of_read ha hG) (tfix_rightUnitor_inv ((crLetterY) b)),
    fun y => (Y.codeLifts y).lift_transparent (wireState_cable_transparent (S := (ExtCY).side) _ b),
    (EActY).id_mem _, Category.id_comp _⟩

/-! ### Left inverses of conjugated anchors -/

set_option maxHeartbeats 580000 in
/-- **A map with the conjugated transport of a state with an actual map back of composite `c • 1` has a left
inverse** (`c ≠ 0`): the conjugate of the actual map back, a member of the whole bank. -/
theorem conj_retract {B : (RY).𝒜} {h₀ : (RY).wire [] ⟶ B} {r₀ : B ⟶ (RY).wire []} (hr : (RY).act r₀) {c : ℂ}
    (hc : c ≠ 0) (e : h₀.hom ≫ r₀.hom = c • 𝟙 _) {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    {hα' : (RY).wire [] ⟶ B} (th : OpenedTr Y hα'.hom (kronConj α ((CTY) h₀.hom))) :
    ∃ ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _, (AlphY).realize hα'.hom.hom ≫ ρ = 𝟙 _ := by
  have hmem : kronConj α (cmpFM Y r₀) ∈ (CompY).mem ((CBaseY) B.obj) ((CBaseY) ((RY).wire []).obj) := by
    rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
    · exact (kronConj_by_one (cmpFM Y r₀)).symm ▸ (openedTr_of_act Y hr).2
    · exact cmpFM_conj_mem Y hr g
    · exact kronConj_kronConj (Y.O.res.α g₀) (Y.O.res.α g₁) (cmpFM Y r₀) ▸ cmpFM_conj₂_mem Y hr g₀ g₁
  obtain ⟨ρα, tρ, -⟩ := exists_openedTr_of_mem₂ Y hmem
  have hfix : (CTY) (c • 𝟙 ((RY).wire []).obj) = kronConj α ((CTY) (c • 𝟙 ((RY).wire []).obj)) := by
    rw [cellTransport_smul, cellTransport_id_nil]
    exact ((TFix.one.smul c).conj_class hα).symm
  have e' : hα'.hom ≫ ρα.hom = c • 𝟙 _ :=
    conj_anchor_eq₂ (𝒞 := Detectors.Alpha.AWords (LObjY)) (fun A => Fine.wordTy (YB) ((CBaseY) A))
      (fun f => (CTY) f) (fun h => (CTinjY) h) (fun f g => (CTcompY) f g) hα.unitary e
      ((cellTransport_of_openedTr Y tρ).trans
        (congrArg (kronConj α) (cellTransport_of_openedTr Y (openedTr_of_act Y hr).1).symm))
      (cellTransport_of_openedTr Y th) hfix
  have e2 : hα'.hom.hom ≫ ρα.hom.hom = c • 𝟙 _ := congrArg InducedCategory.Hom.hom e'
  exact ⟨c⁻¹ • (AlphY).realize ρα.hom.hom, smul_retract hc
    (realize_back_smul (AlphY) (rproj_wire Y ((RY).wire []).property) e2)⟩

set_option maxHeartbeats 2200000 in
/-- **The conjugated anchors from anchors that carry their conjugates and an actual map back from the target
anchor of composite `c • 1`** (`c ≠ 0`): the hypothesis `anc` of `conjLift_of_conjAnchor`. -/
theorem conjAnc_of_retract {A B : (RY).𝒜} {g₀ : (RY).wire [] ⟶ A} {h₀ : (RY).wire [] ⟶ B}
    (ng : ConjNat Y g₀) (nh : ConjNat Y h₀) {r₀ : B ⟶ (RY).wire []} (hr : (RY).act r₀) {c : ℂ} (hc : c ≠ 0)
    (e : h₀.hom ≫ r₀.hom = c • 𝟙 _) :
    ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α →
      ∃ (gα : (RY).wire [] ⟶ A) (hα : (RY).wire [] ⟶ B) (ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _),
        OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom)) ∧ OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom)) ∧
        (AlphY).realize hα.hom.hom ≫ ρ = 𝟙 _ := by
  intro α hα
  obtain ⟨gα, tg, ngα⟩ := ng α hα
  obtain ⟨hα', th, nhα⟩ := nh α hα
  obtain ⟨ρ, hρ⟩ := conj_retract hr hc e hα th
  exact ⟨gα, hα', ρ, tg, th, ngα, nhα, hρ⟩

/-! ### The realization at the pair: identities and multiples -/

set_option maxHeartbeats 730000 in
/-- The realization at the pair of the identity of the empty word is the identity. -/
theorem realizeWire_id_nil : (Y.realizeWire (𝟙 (𝟙_ (Detectors.Alpha.AWords (LObjY))))).hom = 𝟙 _ := by
  apply InducedCategory.hom_ext
  change eqToHom _ ≫ (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) FreeMonoidalCategory.unit)) ≫ eqToHom _ = 𝟙 _
  rw [show (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) FreeMonoidalCategory.unit)) = 𝟙 _ from
    (Detectors.Alpha.Realized.realize_id (AlphY) _).trans (rproj_unit Y), Category.id_comp, eqToHom_trans,
    eqToHom_refl]

/-- The realization at the pair takes multiples to multiples. -/
theorem realizeWire_smul {U W : Detectors.Alpha.AWords (LObjY)} (c : ℂ) (g : U ⟶ W) :
    (Y.realizeWire (c • g)).hom = c • (Y.realizeWire g).hom := by
  apply InducedCategory.hom_ext
  exact (congrArg (fun t => eqToHom (Y.wire_aread _) ≫ t ≫ eqToHom (Y.wire_aread _).symm)
    (realize_smul_alpha (AlphY) c g.hom)).trans (smul_conj_eqToHom _ _ _ _)

/-- A state followed back by a map of composite `c • 1`, realized at the pair. -/
theorem realizeWire_back {U : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    {r : U ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))} {c : ℂ} (h : g ≫ r = c • 𝟙 _) :
    (Y.realizeWire g).hom ≫ (Y.realizeWire r).hom = c • 𝟙 _ := by
  exact (congrArg (fun φ => φ.hom) (realizeWire_comp Y g r)).symm.trans
    ((congrArg (fun t => (Y.realizeWire t).hom) h).trans ((realizeWire_smul c _).trans
      (congrArg (c • ·) realizeWire_id_nil)))

/-! ### B2 at the unit, the product and the passages of a code -/

/-- The form of the conclusion: the realization of `h` and of the maps with its conjugated transports are natural
for the lifts of the cell. -/
abbrev ConjLiftForm {A B : (RY).𝒜} (h : A ⟶ B) : Prop :=
  (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize h.hom.hom)) ∧
    (∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : A ⟶ B,
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) → (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) ∧
    ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : A ⟶ B,
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
          ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)

section Code

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  (K : CellWordCode Y U e mu u) (hcut : CutState (Y := Y) u) {c : ℂ} (hc : c ≠ 0)
  (hgram : u.hom ≫ (EDagY).adjoint u.hom = c • 𝟙 _)

include K hcut hc hgram

/-- **B2 at the unit of a code** (Section 15): the anchors `𝟙 → u`. -/
theorem conjLift_codeUnit : ConjLiftForm (Y := Y) (Y.realizeWire u) :=
  conjLift_of_conjAnchor Y (realizeWire_act' K.hu) (𝟙 _) (Y.realizeWire u) (Category.id_comp _)
    (conjAnc_of_retract (conjNat_id_nil Y) hcut.conj_nat (realizeWire_act' ((EActY).adjoint_mem K.hu)) hc
      (realizeWire_back (InducedCategory.hom_ext hgram)))

/-- **B2 at the product of a code** (Lemma 15.16): the anchors `u ⊗ u → u`. -/
theorem conjLift_codeMul : ConjLiftForm (Y := Y) (Y.realizeWire mu) :=
  conjLift_of_conjAnchor Y (realizeWire_act' K.hmu) (Y.realizeWire ((λ_ _).inv ≫ (u ⊗ₘ u))) (Y.realizeWire u)
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire (unit_mul_anchor K.unit_proj K.unit_mul)))
    (conjAnc_of_retract (hcut.tensor hcut).conj_nat hcut.conj_nat (realizeWire_act' ((EActY).adjoint_mem K.hu)) hc
      (realizeWire_back (InducedCategory.hom_ext hgram)))

variable {Pi : Detectors.Alpha.aread (LObjY) U ⟶ Detectors.Alpha.aread (LObjY) U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **B2 at the passage of a code through a letter** (Lemma 15.16): the anchors `u ⊗ σ → σ ⊗ u`. -/
theorem conjLift_codePass (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (cellPassMap Y Pp b)) := by
  have hanc : ((λ_ _).inv ≫ (u ⊗ₘ wireLetterState (Y := Y) b)) ≫ cellPassMap Y Pp b =
      (λ_ _).inv ≫ (wireLetterState (Y := Y) b ⊗ₘ u) :=
    InducedCategory.hom_ext (pass_anchor (A := Detectors.Alpha.aread (LObjY) U) (e := e.hom) (u := u.hom)
      (p := (Pp.pass b).map) (congrArg InducedCategory.Hom.hom K.unit_proj) (Pp.natUnit b) (wireState (ExtCY) b))
  have hback : ((λ_ _).inv ≫ (wireLetterState (Y := Y) b ⊗ₘ u)) ≫
      ((wireLetterRetr (Y := Y) b ⊗ₘ (AWY).adjoint u) ≫ (λ_ _).hom) = c • 𝟙 _ :=
    InducedCategory.hom_ext (tensor_states_back (wireState_retr b) hgram)
  have hract : (RY).act (Y.realizeWire ((wireLetterRetr (Y := Y) b ⊗ₘ (AWY).adjoint u) ≫ (λ_ _).hom)) :=
    realizeWire_act' ((EActY).comp_mem (actual_tensorHom_mem (EActY) (wireLetterRetr_actual b)
      ((EActY).adjoint_mem K.hu)) ((EActY).leftUnitor_mem _))
  exact conjLift_of_conjAnchor Y (realizeWire_act' (cellPassMap_actual Y K Pp b)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire hanc))
    (conjAnc_of_retract (hcut.tensor (cutState_wireLetter b)).conj_nat ((cutState_wireLetter b).tensor hcut).conj_nat
      hract hc (realizeWire_back hback))

end Code

/-! ### At the uncut host code -/

/-- The Gram scalar of the host unit is nonzero. -/
theorem hostUnit₀_gram_ne :
    ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (cellVacSupport_pos Y.M true).ne')
    (Nat.cast_ne_zero.mpr (cellVacSupport_pos Y.M false).ne')

/-- The Gram of the host unit is the product of the vacuum supports times the identity. -/
theorem hostUnit₀_gram : (Unit₀Y).hom ≫ (EDagY).adjoint (Unit₀Y).hom =
    ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ)) • 𝟙 _ :=
  cellHostUnit₀_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

variable (Y) in
/-- **B2 at the unit of the uncut host code.** -/
theorem conjLift_wholeUnit : ConjLiftForm (Y := Y) (Y.realizeWire (Unit₀Y)) :=
  conjLift_codeUnit (wholeHostCode Y) cutState_hostUnit₀ hostUnit₀_gram_ne hostUnit₀_gram

variable (Y) in
/-- **B2 at the product of the uncut host code.** -/
theorem conjLift_wholeMul : ConjLiftForm (Y := Y) (Y.realizeWire (Mul₀Y)) :=
  conjLift_codeMul (wholeHostCode Y) cutState_hostUnit₀ hostUnit₀_gram_ne hostUnit₀_gram


/-! ### At the code of the centre -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
