module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftFibre
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostFaithful
public import SymPlGH.Evaluation.Odd.Record.FamLiftTuples
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.AmbientUnits
public import SymPlGH.Evaluation.Odd.Detectors.CentralReduction
public import SymPlGH.Decision.Spaces.Pair.UnitParity
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftStateGram

/-!
# The super fibre of the total-zero lifts at a simple-unit corner of the cell (Lemma 15.16)

Lemma 15.16 (on every simple component of the endomorphisms of the unit, the symmetric
family of Lemma 15.16 has a simple unit and positive conjugates, and its dimensions are ordinary
dimensions. Theorem 13.32
gives a faithful symmetric *-functor omega into super Hilbert spaces), Section 15 (the state of
a lift flips through the passages of the lift), Lemma 43.6 (the pair criterion), Section 44.

* `Pair.cmpW_unit_ne_zero`: a point of a range with squared norm a nonzero multiple of the identity compresses to a
  nonzero point of every corner with a nonzero unit;
* `ChainData.ProbeSide.unitPow_norm`, `liftState_norm`: the tensor of units of `Pⁿ`, and the state of a lift fixing
  it, have squared norm `cⁿ` times the identity when the unit of the probe has squared norm `c`;
* `liftState_natural`, `liftTcUnit`, `liftRangeUnit`: the state of a lift is natural for every detector, a point of
  its detector range in the self-adjoint ranges of `Tc`; `liftRangeUnit_central`: **it is central** (Section 15);
  `liftRangeUnit_norm`: its squared norm is `cⁿ` times the identity;
* `liftCornerUnit`, `liftCornerUnit_central`, `liftCornerUnit_ne_zero`: its compression to a simple-unit corner is a
  nonzero central point of the compressed range;
* `exists_liftOmega`: **the unitary super fibre of the ranges of central words in the compressed lift ranges** at a
  simple unit of `Tc` (Lemma 15.16 and Theorem 13.32);
* at the cell: `RNatCell.exists_jLiftOmega`, `RNatCell.jLiftOmega`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Compressed points of nonzero norm -/

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Words

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]

/-- **A point of squared norm a nonzero multiple of the identity compresses to a nonzero point** of every corner
with a nonzero unit. -/
theorem cmpW_unit_ne_zero {Λ : Type} {D : Λ → TargetRanges d} {b : Λ} (f : 𝟙_ (TargetRanges d) ⟶ D b) {c : ℂ}
    (hc : c ≠ 0) (hf : f ≫ (DaggerKaroubi.monoidalDagger d).adjoint f = c • 𝟙 _)
    (hne : 𝟙 (𝟙_ (Corner d o)) ≠ 0) : cmpW o (D := D) (U := .empty) (W := .letter b) f ≠ 0 := by
  intro h
  apply hne
  let dK := DaggerKaroubi.monoidalDagger d
  have h1 : unitι o ≫ f ≫ dK.adjoint (cmpι o (D b)) = 0 := by
    have e := congrArg (fun g => g.hom) h
    exact e.trans rfl
  have e1 : unitι o ≫ cproj o (𝟙_ (TargetRanges d)) = unitι o := by
    rw [cproj_unit, ← unitι_proj, ← Category.assoc, unitι_iso, Category.id_comp]
  have h2 : c • 𝟙 (𝟙_ (Corner d o)).obj = 0 :=
    calc c • 𝟙 (𝟙_ (Corner d o)).obj = c • (unitι o ≫ dK.adjoint (unitι o)) := by rw [unitι_iso]
      _ = unitι o ≫ cproj o (𝟙_ (TargetRanges d)) ≫ (f ≫ dK.adjoint f) ≫ dK.adjoint (unitι o) := by
          rw [hf, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul, ← Category.assoc,
            e1]
      _ = (unitι o ≫ f ≫ dK.adjoint (cmpι o (D b))) ≫ cmpι o (D b) ≫ dK.adjoint f ≫ dK.adjoint (unitι o) := by
          rw [Category.assoc f, ← Category.assoc (cproj o _) f, cproj_natural f, Category.assoc,
            ← cmpι_proj (D b)]
          simp only [Category.assoc]
          rfl
      _ = 0 := by rw [h1, Limits.zero_comp]
  have h3 : 𝟙 (𝟙_ (Corner d o)).obj = 0 := (smul_eq_zero.mp h2).resolve_left hc
  exact ObjectProperty.hom_ext _ h3

end SymPlGH.Decision.Spaces.Pair

/-! ### The central units of the lift ranges -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Words SymPlGH.Evaluation.Symmetric
  SymPlGH.IdempotentCompletion SymPlGH.Decision.Compile.Bal
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The unit of the ambient category has a unique coordinate. -/
local instance uniqueUnitO {L : Type} {f : L → C} : Unique (𝟙_ (AAmbient f)).ι := inferInstanceAs (Unique Unit)

/-- **The tensor of units of `Pⁿ` has squared norm `cⁿ` times the identity** when the unit of the probe has squared
norm `c`. -/
alias _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide.unitPow_norm := SymPlGH.Evaluation.Odd.Detectors.Alpha.ProbeSide.unitPow_gram

/-- **A map from the unit to a one-summand object of the ambient has the squared norm of its block.** -/
theorem ambUnit_norm {L : Type} {f : L → C} {w : AWords f} (η : 𝟙_ (AWords f) ⟶ w) {c : ℂ}
    (h : η.hom ≫ d.adjoint η.hom = c • 𝟙 (𝟙_ C)) :
    ambUnit η ≫ (aAmbientDagger d f).adjoint (ambUnit η) = c • 𝟙 _ := by
  apply Mat_.hom_ext
  intro i j
  obtain rfl : j = i := Subsingleton.elim _ _
  unfold ambUnit
  rw [route_comp]
  change η ≫ (AWords.dagger d f).adjoint
      (route (X := 𝟙_ (AAmbient f)) (Y := (Mat_.embedding (AWords f)).obj w) _ (fun _ => η) _ _) =
    c • (𝟙 (𝟙_ (AAmbient f)) : Mat_.Hom _ _) _ _
  rw [route_apply, Mat_.id_apply_self]
  apply InducedCategory.hom_ext
  change η.hom ≫ d.adjoint η.hom = c • 𝟙 _
  exact h

section Lifts

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

include fix in
/-- **The state of a lift has squared norm `cⁿ` times the identity** when the unit of its probe has squared norm
`c`: the lift fixes the tensor of units. -/
theorem liftState_norm (x : Ξ) {c : ℂ}
    (hc : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c • 𝟙 (𝟙_ C)) :
    ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫
        d.adjoint ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) = (c ^ (X x).n) • 𝟙 (𝟙_ C) := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (d.adjoint (X x).incl)]
  change (S (side x)).unitPow (X x).n ≫ (X x).proj ≫ _ = _
  rw [← Category.assoc, fix x, (S (side x)).unitPow_norm hc]

/-- **The state of a lift is natural for every detector** (Lemma 15.16 with the unit anchor). -/
theorem liftState_natural (x y : Ξ) :
    (liftXs real ru X hru fix hut law y).Natural (ambUnit (liftStateW X x)) := by
  unfold ambUnit
  exact aNatural_route _ _ _ fun _ =>
    (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit) (V := .of (Sum.inr (Sum.inr x)))
      ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) (Category.id_comp _)
      (DetectorFamily.realize_actual (act.comp_mem
        (ChainData.ProbeSide.unitPow_actual _ (ChainData.FamilyLaws.unit_actual (side x)) _)
        (act.adjoint_mem (X x).incl_actual))) y

open scoped Notation.XsL Record.Notation.GsL Notation.RL

/-- **The state of a lift as an arrow of `Tc`.** -/
def liftTcUnit (x : Ξ) : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ (RL).tcObjOf x :=
  ObjectProperty.homMk ⟨ambUnit (liftStateW X x), fun y => liftState_natural real ru X hru fix hut law x y⟩

/-- **The state of a lift on its detector range**, an arrow of the self-adjoint ranges of `Tc`. -/
def liftRangeUnit (x : Ξ) : 𝟙_ (DaggerKaroubi (tcDagger (XsL) (GsL)).toComplexDagger) ⟶ (RL).letter x :=
  ObjectProperty.homMk ⟨liftTcUnit real ru X hru fix hut law symm x ≫ (RL).tcProj x, by
    change 𝟙 _ ≫ (liftTcUnit real ru X hru fix hut law symm x ≫ (RL).tcProj x) ≫ (RL).tcProj x = _
    rw [Category.id_comp, Category.assoc, (RL).tcProj_idem]
    rfl⟩

/-- The underlying map of the unit of the lift range at `x` is the ambient unit of the lifted
    state. -/
theorem und_liftRangeUnit (x : Ξ) :
    rangeUnd (liftRangeUnit real ru X hru fix hut law symm x) = ambUnit (liftStateW X x) :=
  Category.comp_id _

/-- **The state of a lift is a central point of its detector range** (Section 15): it passes every object of the
ambient literally. -/
theorem liftRangeUnit_central (x : Ξ) :
    IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .letter x)
      (liftRangeUnit real ru X hru fix hut law symm x) := by
  refine (RL).isCentral_of_ambient _ fun T => ?_
  rw [und_liftRangeUnit]
  change ambUnit (liftStateW X x) ▷ T ≫ (XsL x).pass T = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ ambUnit (liftStateW X x)
  rw [Category.assoc]
  exact liftState_pass real ru X hru fix hut law x T

include fix in
/-- **The squared norm of the state of a lift on its detector range is `cⁿ` times the identity.** -/
theorem liftRangeUnit_norm (x : Ξ) {c : ℂ}
    (hc : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c • 𝟙 (𝟙_ C)) :
    liftRangeUnit real ru X hru fix hut law symm x ≫
        (DaggerKaroubi.monoidalDagger (tcDagger (XsL) (GsL))).adjoint (liftRangeUnit real ru X hru fix hut law symm x) =
      (c ^ (X x).n) • 𝟙 _ := by
  apply DetectorRanges.und_injective
  have e1 : rangeUnd ((DaggerKaroubi.monoidalDagger (tcDagger (XsL) (GsL))).adjoint
      (liftRangeUnit real ru X hru fix hut law symm x)) =
      (aAmbientDagger d (lobj X)).adjoint (rangeUnd (liftRangeUnit real ru X hru fix hut law symm x)) := rfl
  have e2 : rangeUnd ((c ^ (X x).n) •
      𝟙 (𝟙_ (DaggerKaroubi (tcDagger (XsL) (GsL)).toComplexDagger))) = (c ^ (X x).n) • 𝟙 _ := rfl
  have hu := und_liftRangeUnit real ru X hru fix hut law symm x
  have h3 := ambUnit_norm (liftStateW X x) (liftState_norm X fix x hc)
  refine (DetectorRanges.und_comp _ _).trans ?_
  refine (congrArg (rangeUnd (liftRangeUnit real ru X hru fix hut law symm x) ≫ ·) e1).trans ?_
  refine (congrArg (fun g => g ≫ (aAmbientDagger d (lobj X)).adjoint g) hu).trans ?_
  exact h3.trans e2.symm

variable {o : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL))}
  [Fact (UnitProj (tcDagger (XsL) (GsL)) o)]

variable (o) in
/-- **The state of a lift compressed to a corner of `Tc`.** -/
def liftCornerUnit (x : Ξ) : 𝟙_ (Corner (tcDagger (XsL) (GsL)) o) ⟶ cmp o ((RL).letter x) :=
  cmpW o (D := (RL).letter) (U := .empty) (W := .letter x) (liftRangeUnit real ru X hru fix hut law symm x)

/-- **The compressed state of a lift is central** (Section 15, Lemma 43.6). -/
theorem liftCornerUnit_central (x : Ξ) :
    IsCentral (cmpLetters o (RL).tcRangeCentralLetters) (U := .empty) (W := .letter x)
      (liftCornerUnit real ru X hru fix hut law symm o x) :=
  isCentral_cmpW (Z := (RL).tcRangeCentralLetters) (liftRangeUnit_central real ru X hru fix hut law symm x)

include fix in
/-- **The compressed state of a lift is nonzero at a simple unit of `Tc`**, when the unit of its probe has squared
norm a nonzero multiple of the identity. -/
theorem liftCornerUnit_ne_zero (ho : SimpleUnit (tcDagger (XsL) (GsL)) o) (x : Ξ) {c : ℂ}
    (hc : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c • 𝟙 (𝟙_ C)) (hc0 : c ≠ 0) :
    liftCornerUnit real ru X hru fix hut law symm o x ≠ 0 :=
  cmpW_unit_ne_zero _ (pow_ne_zero _ hc0) (liftRangeUnit_norm real ru X hru fix hut law symm x hc)
    (detector_scalarSimple ho).id_ne_zero

include fix in
/-- **The unitary super fibre of the ranges of central words in the compressed lift ranges** at a simple unit of
`Tc` (Lemma 15.16 and Theorem 13.32): the compressed states of the lifts are nonzero central points. -/
theorem exists_liftOmega [Fintype Ξ]
    (rows : ∀ T : AAmbient (lobj X), (aAmbientDagger d (lobj X)).toComplexDagger.RowState T)
    (fin : ∀ T T' : AAmbient (lobj X), FiniteDimensional ℂ (T ⟶ T'))
    (Q : CentralDuals (RL).tcRangeCentralLetters) (ho : SimpleUnit (tcDagger (XsL) (GsL)) o) {c : Pk → ℂ}
    (hc : ∀ b, (S b).probe.unit ≫ d.adjoint (S b).probe.unit = c b • 𝟙 (𝟙_ C)) (hc0 : ∀ b, c b ≠ 0) :
    Nonempty (UnitarySuperFibre (CentralRanges (detectorPairSetup (RL) rows fin Q ho).Z)
      (DaggerKaroubi.monoidalDagger (centralDagger (detectorPairSetup (RL) rows fin Q ho).Z))) :=
  (detectorPairSetup (RL) rows fin Q ho).exists_unitarySuperFibre_of_units
    (fun x => liftCornerUnit real ru X hru fix hut law symm o x)
    (fun x => liftCornerUnit_central real ru X hru fix hut law symm x)
    (fun x h => absurd h (liftCornerUnit_ne_zero real ru X hru fix hut law symm ho x (hc (side x)) (hc0 (side x))))

end Lifts

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Loops.Cut
  SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.CompactOpening SymPlGH.ComplexDagger
  CategoryTheory.Idempotents SymPlGH.Decision.Spaces.Sharp

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.HutY_2 Notation.PLiftY Notation.PFixY Notation.PLawY
  Notation.PSymmY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
