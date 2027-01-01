module

public import SymPlGH.Paper.Section15CutsTestStrandCell
public import SymPlGH.Paper.Section15CutsTestStrandCellCable
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftsActual
public import SymPlGH.Paper.Section15CutsTestAnchorLaw

/-!
# Section 15.12, clause (T0) at the cell: the strand of the test of a side through every word

Lemma 15.16 (the passage `r_T` of a total-zero lift through every word, cabled from its passages through the letters
and compressed to the realizations), clause (T0) of Theorem 15.20.

Over a realized alphabet of total-zero lifts, every total-zero lift `Z` of a probe of the family, a letter of the
alphabet or not, passes the letters of the alphabet: its cabled passage passes every realized letter state literally
(`lift_statesPass_of`), so the range projections of the realizations pass it (Lemma 15.16) and it compresses to
passages through the letters (`liftLettersOf`). For a word `w` and an isometry `j` of the range into the reading of `w`,
the conjugate `(j^* ▷ V) r_V (V ◁ j)` (`conjPass`) is a partial isometry from `w ⊗ V` to `V ⊗ w`, with
`p p^* = e ⊗ 1` and `p^* p = 1 ⊗ e` for the range projection `e = j^* j`, and is cut by `e` on both sides; through a
tensor of words it is the cable of the passages through the factors.

At the cell of a support pair, for the total-zero lift `P_DD` of the probe of a side on the square of the probe:

* `testStrandPass b V`: **the strand of the test of the side `b` through a word `V` over the alphabet of the cell**,
  actual (`testStrandPass_actual`), a partial isometry on the ranges of the test (`testStrandPass_comp_adjoint`,
  `testStrandPass_adjoint_comp`) and cut by the test on both sides (`testStrandPass_cut_left`,
  `testStrandPass_cut_right`);
* through the letters `W`, `Wᵛ` it is the passage of the square of the probe cut by `P_DD`
  (`testStrandPass_wireLetter`), and through the word of a tree of letters it is the cable of these passages
  (`testStrandPass_tree`, `testStrandPass_wireList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-! ### The passage of a word conjugated by an isometry into it -/

section Conj

variable {L : Type} {f : L → C} {R : C} (p : ALetters d f R) {w : AWords f} (j : R ⟶ aread f w)

/-- **The passage of a word cut by the range of an isometry into it**: `(j^* ▷ V) r_V (V ◁ j)`, for the passage `r`
of the range through the letters. -/
def conjPass (V : AWords f) : w ⊗ V ⟶ V ⊗ w :=
  InducedCategory.homMk ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j))

variable (d) in
/-- The range projection `j^* j` of the isometry, as a map of words. -/
def conjCut : w ⟶ w := InducedCategory.homMk (d.adjoint j ≫ j)

theorem conjPass_hom (V : AWords f) :
    (conjPass p j V).hom = (d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j) := rfl

variable {j} (iso : j ≫ d.adjoint j = 𝟙 R)

include iso in
/-- **The conjugated passage is unitary on the range at its input**: `p p^* = e ⊗ 1`. -/
theorem conjPass_comp_adjoint (V : AWords f) :
    conjPass p j V ≫ (AWords.dagger d f).adjoint (conjPass p j V) = conjCut d j ⊗ₘ 𝟙 V := by
  apply InducedCategory.hom_ext
  change ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) ≫
      d.adjoint ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) =
    (d.adjoint j ≫ j) ⊗ₘ 𝟙 (aread f V)
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, iso, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← Category.assoc (p.word V).map, (p.word V).unitary_left, Category.id_comp,
    ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_id]

include iso in
/-- **The conjugated passage is unitary on the range at its output**: `p^* p = 1 ⊗ e`. -/
theorem conjPass_adjoint_comp (V : AWords f) :
    (AWords.dagger d f).adjoint (conjPass p j V) ≫ conjPass p j V = 𝟙 V ⊗ₘ conjCut d j := by
  apply InducedCategory.hom_ext
  change d.adjoint ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) ≫
      ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) =
    𝟙 (aread f V) ⊗ₘ (d.adjoint j ≫ j)
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, iso, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← Category.assoc (d.adjoint (p.word V).map), (p.word V).unitary_right, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.id_tensorHom]

include iso in
/-- The range projection is idempotent. -/
theorem conjCut_idem : conjCut d j ≫ conjCut d j = conjCut d j := by
  apply InducedCategory.hom_ext
  change (d.adjoint j ≫ j) ≫ d.adjoint j ≫ j = d.adjoint j ≫ j
  rw [Category.assoc, ← Category.assoc j, iso, Category.id_comp]

/-- The range projection is self-adjoint. -/
theorem conjCut_adjoint : (AWords.dagger d f).adjoint (conjCut d j) = conjCut d j := by
  apply InducedCategory.hom_ext
  change d.adjoint (d.adjoint j ≫ j) = d.adjoint j ≫ j
  simp only [adjoint_comp', adjoint_adjoint']

include iso in
/-- **The conjugated passage is cut by the range projection at its input.** -/
theorem conjPass_cut_left (V : AWords f) : (conjCut d j ⊗ₘ 𝟙 V) ≫ conjPass p j V = conjPass p j V := by
  apply InducedCategory.hom_ext
  change ((d.adjoint j ≫ j) ⊗ₘ 𝟙 (aread f V)) ≫ (d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j) =
    (d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)
  rw [MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, iso,
    Category.comp_id]

include iso in
/-- **The conjugated passage is cut by the range projection at its output.** -/
theorem conjPass_cut_right (V : AWords f) : conjPass p j V ≫ (𝟙 V ⊗ₘ conjCut d j) = conjPass p j V := by
  apply InducedCategory.hom_ext
  change ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) ≫ (𝟙 (aread f V) ⊗ₘ (d.adjoint j ≫ j)) =
    (d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)
  rw [MonoidalCategory.id_tensorHom, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc j, iso, Category.id_comp]

/-- **The conjugated passage through the unit word** is `ρ ≫ e ≫ λ⁻¹`. -/
theorem conjPass_unit :
    conjPass p j (𝟙_ (AWords f)) = (ρ_ w).hom ≫ conjCut d j ≫ (λ_ w).inv := by
  apply InducedCategory.hom_ext
  change (d.adjoint j ▷ 𝟙_ C) ≫ ((ρ_ R).hom ≫ (λ_ R).inv) ≫ (𝟙_ C ◁ j) =
    (ρ_ (aread f w)).hom ≫ (d.adjoint j ≫ j) ≫ (λ_ (aread f w)).inv
  simp only [Category.assoc]
  rw [MonoidalCategory.rightUnitor_naturality_assoc, ← MonoidalCategory.leftUnitor_inv_naturality]

include iso in
/-- **The conjugated passage through a tensor of words is the cable of the passages through the factors.** -/
theorem conjPass_tensor (A B : AWords f) :
    conjPass p j (A ⊗ B) = (α_ w A B).inv ≫ (conjPass p j A ▷ B) ≫ (α_ A w B).hom ≫ (A ◁ conjPass p j B) ≫
      (α_ A B w).inv := by
  apply InducedCategory.hom_ext
  change (d.adjoint j ▷ (aread f A ⊗ aread f B)) ≫
      ((α_ R (aread f A) (aread f B)).inv ≫ ((p.word A).map ▷ aread f B) ≫ (α_ (aread f A) R (aread f B)).hom ≫
        (aread f A ◁ (p.word B).map) ≫ (α_ (aread f A) (aread f B) R).inv) ≫ ((aread f A ⊗ aread f B) ◁ j) =
    (α_ (aread f w) (aread f A) (aread f B)).inv ≫
      (((d.adjoint j ▷ aread f A) ≫ (p.word A).map ≫ (aread f A ◁ j)) ▷ aread f B) ≫
      (α_ (aread f A) (aread f w) (aread f B)).hom ≫
      (aread f A ◁ ((d.adjoint j ▷ aread f B) ≫ (p.word B).map ≫ (aread f B ◁ j))) ≫
      (α_ (aread f A) (aread f B) (aread f w)).inv
  have hm : (aread f A ◁ j) ▷ aread f B ≫ (α_ (aread f A) (aread f w) (aread f B)).hom ≫
      aread f A ◁ (d.adjoint j ▷ aread f B) = (α_ (aread f A) R (aread f B)).hom := by
    rw [MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.comp_whiskerRight, iso, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hm, ← MonoidalCategory.associator_inv_naturality_left_assoc,
    MonoidalCategory.associator_inv_naturality_right]

/-- **The conjugated passage is natural for a map of words that the passage of the range is natural for.** -/
theorem conjPass_natural_of_word {U V : AWords f} (g : U ⟶ V)
    (h : (R ◁ g.hom) ≫ (p.word V).map = (p.word U).map ≫ (g.hom ▷ R)) :
    (w ◁ g) ≫ conjPass p j V = conjPass p j U ≫ (g ▷ w) := by
  apply InducedCategory.hom_ext
  change (aread f w ◁ g.hom) ≫ (d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j) =
    ((d.adjoint j ▷ aread f U) ≫ (p.word U).map ≫ (aread f U ◁ j)) ≫ (g.hom ▷ aread f w)
  rw [MonoidalCategory.whisker_exchange_assoc, reassoc_of% h]
  simp only [Category.assoc]
  rw [MonoidalCategory.whisker_exchange]

/-- **The conjugated passage through a word compressed from the passage through another word**: when the passage
of the range through `U` is that through `V` compressed by `c` and `c'`, so is the conjugated passage. -/
theorem conjPass_sandwich {U V : AWords f} (c : U ⟶ V) (c' : V ⟶ U)
    (h : (p.word U).map = (R ◁ c.hom) ≫ (p.word V).map ≫ (c'.hom ▷ R)) :
    conjPass p j U = (w ◁ c) ≫ conjPass p j V ≫ (c' ▷ w) := by
  apply InducedCategory.hom_ext
  change (d.adjoint j ▷ aread f U) ≫ (p.word U).map ≫ (aread f U ◁ j) =
    (aread f w ◁ c.hom) ≫ ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) ≫ (c'.hom ▷ aread f w)
  rw [h]
  simp only [Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange]

end Conj

/-! ### The passages of every total-zero lift of the family through the letters -/

section LiftsOf

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  {a : Pk} (Z : TotalZeroLift (S a))

include fix hut in
/-- **Every total-zero lift of a probe of the family passes the realized letter states literally** (Section 15), a
letter of the alphabet or not. -/
theorem lift_statesPass_of : ∀ l,
    (D.cablePassage Z.letterPassage (lword real X l)).Transparent (lstate X l ≫ lincl real X l)
  | .inl b => Z.lift_transparent (wireState_cable_transparent a b)
  | .inr (.inl b) => Z.lift_transparent (hut a b)
  | .inr (.inr y) => by
    rw [lstate_lincl real X fix]
    exact Z.lift_transparent (unitPow_transparent real a (side y) (hut _ _) _)

variable (lawZ : AnchorLaw Z.wordPassage)

include hut lawZ in
/-- The range projections of the realizations pass the cabled passages of a total-zero lift of the family
(Lemma 15.16). -/
theorem liftLettersOf_rule : (liftAlphabet real ru X hru fix).Rule Z.letterPassage :=
  (liftAlphabet real ru X hru fix).rule_of_law Z.letterPassage lawZ (lift_statesPass_of real X fix hut Z)

/-- **The passages of a total-zero lift of the family through the letters** (Lemma 15.16): its cabled passages
compressed to the realizations. -/
def liftLettersOf : ALetters d (lobj X) Z.range :=
  (liftAlphabet real ru X hru fix).rLetters (liftLettersOf_rule real ru X hru fix hut Z lawZ)

/-- **The passages of a total-zero lift through the words are natural for a map of words whose realization its word
passages are natural for** (Lemma 15.16). -/
theorem liftLettersOf_natural {U V : FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ))} (g : aread (lobj X) U ⟶ aread (lobj X) V)
    (hg : WordNatural Z.wordPassage ((liftAlphabet real ru X hru fix).realize g)) :
    (Z.range ◁ g) ≫ ((liftLettersOf real ru X hru fix hut Z lawZ).word V).map =
      ((liftLettersOf real ru X hru fix hut Z lawZ).word U).map ≫ (g ▷ Z.range) :=
  (liftAlphabet real ru X hru fix).relates_of_realize (liftLettersOf_rule real ru X hru fix hut Z lawZ) g hg

/-- The passages of a total-zero lift through the letters are actual. -/
theorem liftLettersOf_actual (l : Bool ⊕ (Pk ⊕ Ξ)) :
    (liftLettersOf real ru X hru fix hut Z lawZ l).map ∈ act.actual :=
  act.comp_mem (act.whiskerLeft_mem _ ((liftAlphabet real ru X hru fix).ι_actual l)) (act.comp_mem
    (Realized.cablePassage_actual (Z.letterPassage_actual) _)
    (act.whiskerRight_mem _ (act.adjoint_mem ((liftAlphabet real ru X hru fix).ι_actual l))))

/-- **The passage of a total-zero lift through a wire letter is its passage through the wire.** -/
theorem liftLettersOf_wire (b : Bool) :
    (liftLettersOf real ru X hru fix hut Z lawZ (.inl b)).map = (Z.letterPassage b).map := by
  change (Z.range ◁ (ρ_ (D.letter b)).inv) ≫ ((α_ Z.range (D.letter b) (𝟙_ C)).inv ≫
      ((Z.letterPassage b).map ▷ 𝟙_ C) ≫ (α_ (D.letter b) Z.range (𝟙_ C)).hom ≫
      (D.letter b ◁ ((ρ_ Z.range).hom ≫ (λ_ Z.range).inv)) ≫ (α_ (D.letter b) (𝟙_ C) Z.range).inv) ≫
      (d.adjoint (ρ_ (D.letter b)).inv ▷ Z.range) = _
  rw [adjoint_rightUnitor_inv]
  have h1 : (Z.range ◁ (ρ_ (D.letter b)).inv) ≫ (α_ Z.range (D.letter b) (𝟙_ C)).inv =
      (ρ_ (Z.range ⊗ D.letter b)).inv := by monoidal
  have h2 : (ρ_ (D.letter b ⊗ Z.range)).inv ≫ (α_ (D.letter b) Z.range (𝟙_ C)).hom ≫
      (D.letter b ◁ ((ρ_ Z.range).hom ≫ (λ_ Z.range).inv)) ≫ (α_ (D.letter b) (𝟙_ C) Z.range).inv ≫
      ((ρ_ (D.letter b)).hom ▷ Z.range) = 𝟙 _ := by monoidal
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← MonoidalCategory.rightUnitor_inv_naturality_assoc, h2, Category.comp_id]

end LiftsOf

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY RNatCell.Notation.EDagY
  RNatCell.Notation.ExtCY_2 RNatCell.Notation.URealY RNatCell.Notation.LiftsY RNatCell.Notation.FixY
  RNatCell.Notation.HutY RNatCell.Notation.RY

set_option hygiene false in
local notation "PLiftY" => cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PEY" => cellPDDE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- **The passages of the total-zero lift `P_DD` of a side through the letters of the cell** (Lemma 15.16). -/
abbrev testStrandLetters (b : Bool) : Detectors.Alpha.ALetters (EDagY) (LObjY) ((PLiftY) b).range :=
  Detectors.Alpha.liftLettersOf (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) ((PLiftY) b)
    (cellPDDLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer b)

/-- The inclusion of the range of `P_DD` into the square of the probe, read as the word of the square. -/
abbrev testIncl (b : Bool) :
    ((PLiftY) b).range ⟶ Detectors.Alpha.aread (LObjY) (Y.twoLetterWord b) :=
  ((PLiftY) b).incl

theorem testIncl_iso (b : Bool) : Y.testIncl b ≫ (EDagY).adjoint (Y.testIncl b) = 𝟙 _ :=
  ((PLiftY) b).incl_iso

/-- **The strand of the test of a side through a word over the alphabet of the cell** (clause (T0)): the passage of
the range of `P_DD` through the word, conjugated by the inclusion of the range into the square of the probe. -/
def testStrandPass (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) : Y.twoLetterWord b ⊗ V ⟶ V ⊗ Y.twoLetterWord b :=
  Detectors.Alpha.conjPass (Y.testStrandLetters b) (Y.testIncl b) V

/-- The range projection of the inclusion is the total-zero pair. -/
theorem conjCut_testIncl (b : Bool) : Detectors.Alpha.conjCut (EDagY) (Y.testIncl b) = Y.twoLetterPartHom b :=
  InducedCategory.hom_ext (cellPDDLift_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b)

/-- **The strand of the test is actual.** -/
theorem testStrandPass_actual (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    (Y.testStrandPass b V).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem ((PLiftY) b).incl_actual))
    ((EActY).comp_mem (Detectors.Alpha.ALetters.word_actual _ (Detectors.Alpha.liftLettersOf_actual _ _ _ _ _ _ _ _) V)
      ((EActY).whiskerLeft_mem _ ((PLiftY) b).incl_actual))

/-- **The strand of the test is unitary on the range of the test at its input**: `p p^* = P_DD ⊗ 1`. -/
theorem testStrandPass_comp_adjoint (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Y.testStrandPass b V ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testStrandPass b V) =
      Y.twoLetterPartHom b ⊗ₘ 𝟙 V :=
  (Detectors.Alpha.conjPass_comp_adjoint _ (Y.testIncl_iso b) V).trans
    (congrArg (· ⊗ₘ 𝟙 V) (Y.conjCut_testIncl b))

/-- **The strand of the test is unitary on the range of the test at its output**: `p^* p = 1 ⊗ P_DD`. -/
theorem testStrandPass_adjoint_comp (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testStrandPass b V) ≫ Y.testStrandPass b V =
      𝟙 V ⊗ₘ Y.twoLetterPartHom b :=
  (Detectors.Alpha.conjPass_adjoint_comp _ (Y.testIncl_iso b) V).trans
    (congrArg (𝟙 V ⊗ₘ ·) (Y.conjCut_testIncl b))

/-- **The strand of the test is cut by the test at its input.** -/
theorem testStrandPass_cut_left (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    (Y.twoLetterPartHom b ⊗ₘ 𝟙 V) ≫ Y.testStrandPass b V = Y.testStrandPass b V := by
  rw [← Y.conjCut_testIncl b]
  exact Detectors.Alpha.conjPass_cut_left _ (Y.testIncl_iso b) V

/-- **The strand of the test is cut by the test at its output.** -/
theorem testStrandPass_cut_right (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Y.testStrandPass b V ≫ (𝟙 V ⊗ₘ Y.twoLetterPartHom b) = Y.testStrandPass b V := by
  rw [← Y.conjCut_testIncl b]
  exact Detectors.Alpha.conjPass_cut_right _ (Y.testIncl_iso b) V

/-- **The strand of the test through the unit word** is `ρ ≫ P_DD ≫ λ⁻¹`. -/
theorem testStrandPass_unit (b : Bool) :
    Y.testStrandPass b (𝟙_ _) = (ρ_ _).hom ≫ Y.twoLetterPartHom b ≫ (λ_ _).inv := by
  rw [← Y.conjCut_testIncl b]
  exact Detectors.Alpha.conjPass_unit _

/-- **The strand of the test through a tensor of words is the cable of its passages through the factors.** -/
theorem testStrandPass_tensor (b : Bool) (A B : Detectors.Alpha.AWords (LObjY)) :
    Y.testStrandPass b (A ⊗ B) = (α_ _ A B).inv ≫ (Y.testStrandPass b A ▷ B) ≫ (α_ A _ B).hom ≫
      (A ◁ Y.testStrandPass b B) ≫ (α_ A B _).inv :=
  Detectors.Alpha.conjPass_tensor _ (Y.testIncl_iso b) A B

/-- **The strand of the test through a letter of the wire is the passage of the square of the probe cut by
`P_DD`** (clause (T0)). -/
theorem testStrandPass_wireLetter (b c : Bool) : Y.testStrandPass b (wireLetterWord Y c) = Y.testPassMap b c := by
  apply InducedCategory.hom_ext
  have hw := Detectors.Alpha.liftLettersOf_wire (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) ((PLiftY) b)
    (cellPDDLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer b) c
  have hP : (EDagY).adjoint ((PLiftY) b).incl ≫ ((PLiftY) b).incl = (PEY) b :=
    cellPDDLift_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b
  change ((EDagY).adjoint ((PLiftY) b).incl ▷ (ExtCY).letter c) ≫ (Y.testStrandLetters b (Sum.inl c)).map ≫
      ((ExtCY).letter c ◁ ((PLiftY) b).incl) = ((PEY) b ▷ (ExtCY).letter c) ≫
        (((ExtCY).side b).powerPassage c 2).map
  rw [hw]
  change ((EDagY).adjoint ((PLiftY) b).incl ▷ (ExtCY).letter c) ≫ ((((PLiftY) b).incl ▷ (ExtCY).letter c) ≫
      (((ExtCY).side b).powerPassage c 2).map ≫ ((ExtCY).letter c ◁ (EDagY).adjoint ((PLiftY) b).incl)) ≫
      ((ExtCY).letter c ◁ ((PLiftY) b).incl) = _
  have e1 : ((EDagY).adjoint ((PLiftY) b).incl ▷ (ExtCY).letter c) ≫ ((((PLiftY) b).incl ▷ (ExtCY).letter c) ≫
      (((ExtCY).side b).powerPassage c 2).map ≫ ((ExtCY).letter c ◁ (EDagY).adjoint ((PLiftY) b).incl)) ≫
      ((ExtCY).letter c ◁ ((PLiftY) b).incl) = ((PEY) b ▷ (ExtCY).letter c) ≫
        (((ExtCY).side b).powerPassage c 2).map ≫ ((ExtCY).letter c ◁ (PEY) b) := by
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight_assoc]
    rw [hP]
    erw [hP]
    exact rfl
  rw [e1, ← Category.assoc, Y.pdd_passes b c, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Y.pdd_idem b]

/-- **The strand of the test through the word of a tree of letters of the wire is the cable of the cut passages of
the square of the probe** (clause (T0)). -/
theorem testStrandPass_tree (b : Bool) : ∀ x : WireTree,
    Y.testStrandPass b ((RY).evalTree x).obj = cutCab Y (Y.twoLetterPartHom b) (Y.testPassMap b) x
  | .unit => Y.testStrandPass_unit b
  | .letter c => Y.testStrandPass_wireLetter b c
  | .tensor x y => by
    refine (Y.testStrandPass_tensor b _ _).trans ?_
    rw [testStrandPass_tree b x, testStrandPass_tree b y]
    rfl

/-- **The strand of the test through the word of a list of letters of the wire is the cable of the cut passages.** -/
theorem testStrandPass_wireList (b : Bool) (l : List Bool) :
    Y.testStrandPass b (wireListWord Y l) = cutCab Y (Y.twoLetterPartHom b) (Y.testPassMap b) (WireTree.ofList l) :=
  Y.testStrandPass_tree b (WireTree.ofList l)

/-! ### The strand of the test carried to the position pair of the cell -/

open scoped RNatCell.Notation.FExtY RNatCell.Notation.FSidesY RNatCell.Notation.FUnitY RNatCell.Notation.FVacY
  RNatCell.Notation.FObjY RNatCell.Notation.FFixY RNatCell.Notation.FHutY RNatCell.Notation.FRngY
  RNatCell.Notation.LiftF RNatCell.Notation.c0Y RNatCell.Notation.FmY RNatCell.Notation.ActF
  RNatCell.Notation.FAlphY RNatCell.Notation.jFY_FDagY_etc

/-- **The passages of the lift `P_DD` of the side `b` through the letters of all the shores** (Lemma 15.16). -/
def copyTestLetters (b : Bool) : Detectors.Alpha.ALetters (FEDagY) (FObjY) (Y.copyTestLift b).range :=
  Detectors.Alpha.liftLettersOf (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (Y.copyTestLift b)
    (Y.copyTestLift_anchorLaw b)

/-- **The square of the probe of a side carried to the position pair of the cell**: the square of the probe of the
shore of the side. -/
abbrev copyTestWord (b : Bool) : Detectors.Alpha.AWords (FObjY) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl (cellLiftSide Y.M Y.O (cellPair₀ Y) b))) :
      Detectors.Alpha.AWords (FObjY)) ⊗
    ((FreeMonoidalCategory.of (Sum.inr (Sum.inl (cellLiftSide Y.M Y.O (cellPair₀ Y) b))) :
      Detectors.Alpha.AWords (FObjY)) ⊗ 𝟙_ (Detectors.Alpha.AWords (FObjY)))

/-- The inclusion of the range of `P_DD` at the shore of the side into the carried square of the probe. -/
abbrev copyTestIncl (b : Bool) :
    (Y.copyTestLift b).range ⟶ Detectors.Alpha.aread (FObjY) (Y.copyTestWord b) :=
  (Y.copyTestLift b).incl

theorem copyTestIncl_iso (b : Bool) : Y.copyTestIncl b ≫ (FEDagY).adjoint (Y.copyTestIncl b) = 𝟙 _ :=
  (Y.copyTestLift b).incl_iso

/-- **The total-zero pair `P_DD` on the carried square of the probe**, as a map of words of all the shores. -/
abbrev copyTestCut (b : Bool) : Y.copyTestWord b ⟶ Y.copyTestWord b :=
  InducedCategory.homMk (Y.copyTestLift b).proj

/-- **The strand of the test of a side carried to the position pair of the cell, through a word of all the shores**:
the passage of the range of `P_DD` at the shore of the side, conjugated by its inclusion into the carried square of
the probe. -/
def copyTestPass (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) : Y.copyTestWord b ⊗ U ⟶ U ⊗ Y.copyTestWord b :=
  Detectors.Alpha.conjPass (Y.copyTestLetters b) (Y.copyTestIncl b) U

/-- The carried strand of the test is unitary on the range of the test at its input. -/
theorem copyTestPass_comp_adjoint (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Y.copyTestPass b U ≫ (Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint (Y.copyTestPass b U) =
      Y.copyTestCut b ⊗ₘ 𝟙 U :=
  Detectors.Alpha.conjPass_comp_adjoint _ (Y.copyTestIncl_iso b) U

/-- The carried strand of the test is unitary on the range of the test at its output. -/
theorem copyTestPass_adjoint_comp (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    (Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint (Y.copyTestPass b U) ≫ Y.copyTestPass b U =
      𝟙 U ⊗ₘ Y.copyTestCut b :=
  Detectors.Alpha.conjPass_adjoint_comp _ (Y.copyTestIncl_iso b) U

/-- The carried strand of the test is cut by the test at its input. -/
theorem copyTestPass_cut_left (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    (Y.copyTestCut b ⊗ₘ 𝟙 U) ≫ Y.copyTestPass b U = Y.copyTestPass b U :=
  Detectors.Alpha.conjPass_cut_left _ (Y.copyTestIncl_iso b) U

/-- The carried strand of the test is cut by the test at its output. -/
theorem copyTestPass_cut_right (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Y.copyTestPass b U ≫ (𝟙 U ⊗ₘ Y.copyTestCut b) = Y.copyTestPass b U :=
  Detectors.Alpha.conjPass_cut_right _ (Y.copyTestIncl_iso b) U

/-- The carried strand of the test through the unit word is `ρ ≫ P_DD ≫ λ⁻¹`. -/
theorem copyTestPass_unit (b : Bool) :
    Y.copyTestPass b (𝟙_ _) = (ρ_ _).hom ≫ Y.copyTestCut b ≫ (λ_ _).inv :=
  Detectors.Alpha.conjPass_unit _

/-- The carried strand of the test through a tensor of words is the cable of its passages through the factors. -/
theorem copyTestPass_tensor (b : Bool) (A B : Detectors.Alpha.AWords (FObjY)) :
    Y.copyTestPass b (A ⊗ B) = (α_ _ A B).inv ≫ (Y.copyTestPass b A ▷ B) ≫ (α_ A _ B).hom ≫
      (A ◁ Y.copyTestPass b B) ≫ (α_ A B _).inv :=
  Detectors.Alpha.conjPass_tensor _ (Y.copyTestIncl_iso b) A B

/-- **The carried strand of the test passes a map of words of all the shores whose realization the word passages of
the lift `P_DD` of the shore of the side are natural for** (Lemma 15.16). -/
theorem copyTestPass_natural (b : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U')
    (hf : WordNatural (Y.copyTestLift b).wordPassage ((FAlphY).realize f.hom)) :
    (Y.copyTestWord b ◁ f) ≫ Y.copyTestPass b U' = Y.copyTestPass b U ≫ (f ▷ Y.copyTestWord b) :=
  Detectors.Alpha.conjPass_natural_of_word _ f
    (Detectors.Alpha.liftLettersOf_natural (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
      (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (Y.copyTestLift b)
      (Y.copyTestLift_anchorLaw b) f.hom hf)

/-- **The projection rule of the lift `P_DD` of the shore of the side at the idempotent multiples of the actual maps
of words of all the shores** (Lemma 15.16): `famLift_projRule` at `c = t⁻¹`, and the zero map at `t = 0`. -/
theorem copyTestRule (b : Bool) {T : List Bool} {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T}
    (hA : A ∈ (FActY).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural (Y.copyTestLift b).wordPassage (t • A) := by
  by_cases ht : t = 0
  · subst ht
    unfold WordNatural
    simp only [zero_smul, MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp, Limits.comp_zero]
  · have h : WordNatural (Y.copyTestLift b).wordPassage (t⁻¹⁻¹ • A) := by
      kernel_exact famLift_projRule Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer
        (cellLiftSide Y.M Y.O (cellPair₀ Y) b) T A t⁻¹ hA (inv_ne_zero ht) (by rw [inv_inv]; exact idem)
    rw [inv_inv] at h
    exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
