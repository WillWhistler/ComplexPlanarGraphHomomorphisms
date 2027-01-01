module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDualPass
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCut
public import SymPlGH.Evaluation.Odd.Detectors.JointSide
public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusSplit
public import SymPlGH.Evaluation.Odd.Chains.BraidedStrands
public import SymPlGH.Evaluation.Odd.Chains.JointCrossing
public import SymPlGH.Evaluation.Odd.Chains.CutCancel

/-!
# Vacuum algebras on the letters of lifts and their braided strands (Lemma 15.16 and Section 15)

Lemma 15.16 (the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum projection, with
its passages, natural by the anchor rule; the anchored realizations; the braid identity
by the naturality at each other's passages), Section 15 (the vacua `D_0`, `A_0` of the two
probes, special with the product `s^(1/2) m` and the unit `η / s^(1/2)`, twisted by the joint crossing; the
passage of the host through itself; the vacua and their twist in the fine host).

Over the realized alphabet of a family of total-zero lifts (`liftAlphabet`, `liftFamily`, Detectors/Alpha/Lifted):

* `liftStrand x`: the passage of the letter of the lift `x` through every word over the alphabet;
* `LiftVacuum X x`: a closed projection of the word chain of the side of `x` whose range is the letter of `x`, split by
  an isometry `ι` of the letter into the probe that reads the state of the letter as the unit of the probe, is
  actual and is natural for the passages of the lift and of the probe through `W` and `Wᵛ`; `LiftVacuum.alg`: the
  special dagger Frobenius algebra on the letter (Section 15);
* in the passed slot every strand is natural for the inclusion, the product and the unit of every vacuum algebra
  (`LiftVacuum.ιW_natural`, `natMul`, `natUnit`: Lemma 15.16 with the unit anchor of Lemma 15.16) and for the passages
  of every strand (`DetectorFamily.word_pass_natural`, Lemma 15.16); a crossing of two probes with actual cut on the
  right is natural for every strand (`liftStrand_natural_cutCross`, Section 15 with the anchor rule at the cut);
* in the passing slot the unit and the product of the vacuum algebra of a lift pass its strand through every letter
  (`LiftVacuum.flipUnit`, `flipMul`: Lemma 15.16);
* for two lifts indexed by `Bool` and a twist `t` of their probes passing both vacua (Lemma 15.16): the
  compressed twist `liftVacTau` of the two vacuum algebras (`liftVacTau_twist`), natural for every strand
  (`liftVacTau_natural`) and carrying the cable of the strands in one order to the other (`liftVacTau_flip`,
  Section 15); with them the two vacua are braided strands (`liftVacuaBraided`), whose host carries the
  self-passage of Theorem 13.32 and the braided opposite of Lemma 15.17 (Chains/BraidedStrands).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-! ### Isometries into a probe and split algebras -/

/-- The state of the letter of a one-letter lift, read in the probe, is the unit of the probe, when the projection
of the lift fixes the tensor of units. -/
theorem state_isometry_unit {D : ChainData d act} (s : D.ProbeSide) {R : C} (i : R ⟶ s.probe.obj ⊗ 𝟙_ C)
    (hfix : s.unitPow 1 ≫ d.adjoint i ≫ i = s.unitPow 1) :
    (s.unitPow 1 ≫ d.adjoint i) ≫ i ≫ (ρ_ s.probe.obj).hom = s.probe.unit := by
  calc (s.unitPow 1 ≫ d.adjoint i) ≫ i ≫ (ρ_ s.probe.obj).hom
      = (s.unitPow 1 ≫ d.adjoint i ≫ i) ≫ (ρ_ s.probe.obj).hom := by simp only [Category.assoc]
    _ = s.unitPow 1 ≫ (ρ_ s.probe.obj).hom := by rw [hfix]; exact rfl
    _ = s.probe.unit := by
        change ((λ_ _).inv ≫ (s.probe.unit ⊗ₘ 𝟙 _)) ≫ (ρ_ _).hom = _
        rw [Category.assoc, MonoidalCategory.tensorHom_id, rightUnitor_naturality, ← unitors_equal,
          Iso.inv_hom_id_assoc]

/-- The unit of a probe, read in the letter of a one-letter lift, is the state of the letter. -/
theorem unit_isometry_state {D : ChainData d act} (s : D.ProbeSide) {R : C} (i : R ⟶ s.probe.obj ⊗ 𝟙_ C) :
    s.probe.unit ≫ d.adjoint (i ≫ (ρ_ s.probe.obj).hom) = s.unitPow 1 ≫ d.adjoint i := by
  rw [d.adjoint_comp, d.adjoint_rightUnitor, ← Category.assoc]
  refine congrArg (· ≫ d.adjoint i) ?_
  change _ = (λ_ _).inv ≫ (s.probe.unit ⊗ₘ 𝟙 _)
  rw [MonoidalCategory.tensorHom_id, rightUnitor_inv_naturality, unitors_inv_equal]

/-- The product of the probe compressed to the letter of a one-letter lift carries the product of the states to the
state. -/
theorem unit_tensor_isometry {D : ChainData d act} (s : D.ProbeSide) {R : C} (i : R ⟶ s.probe.obj) (σ : 𝟙_ C ⟶ R)
    (hσ : σ ≫ i = s.probe.unit) (hu : s.probe.unit ≫ d.adjoint i = σ) :
    ((λ_ (𝟙_ C)).inv ≫ (σ ⊗ₘ σ)) ≫ (i ⊗ₘ i) ≫ s.probe.mul ≫ d.adjoint i = σ := by
  calc ((λ_ (𝟙_ C)).inv ≫ (σ ⊗ₘ σ)) ≫ (i ⊗ₘ i) ≫ s.probe.mul ≫ d.adjoint i
      = (((λ_ (𝟙_ C)).inv ≫ ((σ ≫ i) ⊗ₘ (σ ≫ i))) ≫ s.probe.mul) ≫ d.adjoint i := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    _ = σ := by rw [hσ, unit_tensor_mul, hu]

/-- The product of a split algebra is natural for a detector when the unscaled product is. -/
theorem natural_splitMul {X : DetectorPassage d} {A : FrobeniusAlgebra d} {P : A.obj ⟶ A.obj} {c : ℝ}
    (h : RangeClosure A P c) {Y : C} (ι : Y ⟶ A.obj) (iso : ι ≫ d.adjoint ι = 𝟙 Y)
    (proj : d.adjoint ι ≫ ι = P) (hn : X.Natural ((ι ⊗ₘ ι) ≫ A.mul ≫ d.adjoint ι)) :
    X.Natural (h.splitAlgebra ι iso proj).mul := by
  rw [RangeClosure.splitAlgebra_mul]
  exact DetectorPassage.natural_smul _ hn

/-- The unit of a split algebra is natural for a detector when the unscaled unit is. -/
theorem natural_splitUnit {X : DetectorPassage d} {A : FrobeniusAlgebra d} {P : A.obj ⟶ A.obj} {c : ℝ}
    (h : RangeClosure A P c) {Y : C} (ι : Y ⟶ A.obj) (iso : ι ≫ d.adjoint ι = 𝟙 Y)
    (proj : d.adjoint ι ≫ ι = P) (hn : X.Natural (A.unit ≫ d.adjoint ι)) :
    X.Natural (h.splitAlgebra ι iso proj).unit := by
  rw [RangeClosure.splitAlgebra_unit]
  exact DetectorPassage.natural_smul _ hn

/-- An intertwining relation through a map padded by identities. -/
theorem comp_padded {X Y : C} (i : X ⟶ Y) (f : Y ⟶ Y) {g : X ⟶ X} (h : i ≫ f = g ≫ i) :
    i ≫ (𝟙 Y ≫ f ≫ 𝟙 Y) = g ≫ i := by
  rw [Category.id_comp, Category.comp_id, h]

/-- The tensor product of two actual maps is actual. -/
theorem actual_tensorHom (act : ActualClass d) {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ∈ act.actual)
    (hg : g ∈ act.actual) : f ⊗ₘ g ∈ act.actual := by
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hf) (act.whiskerLeft_mem _ hg)

/-- An isometry into a product with the unit, followed by the unitor, is an isometry. -/
theorem isometry_rightUnitor {X Y : C} (i : X ⟶ Y ⊗ 𝟙_ C) (h : i ≫ d.adjoint i = 𝟙 X) :
    (i ≫ (ρ_ Y).hom) ≫ d.adjoint (i ≫ (ρ_ Y).hom) = 𝟙 X := by
  rw [d.adjoint_comp, d.adjoint_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc, h]

/-- The range projection of an isometry into a product with the unit, followed by the unitor. -/
theorem isometry_rightUnitor_proj {X Y : C} (i : X ⟶ Y ⊗ 𝟙_ C) {E : Y ⟶ Y}
    (h : d.adjoint i ≫ i = E ▷ 𝟙_ C) : d.adjoint (i ≫ (ρ_ Y).hom) ≫ i ≫ (ρ_ Y).hom = E := by
  rw [d.adjoint_comp, d.adjoint_rightUnitor, Category.assoc, ← Category.assoc _ i, h, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- **A twist of the probes of two sides is a twist of their word chains.** -/
theorem wordChain_twist {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
    {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x))) (r l : Pk)
    {t : (S l).probe.obj ⊗ (S r).probe.obj ⟶ (S r).probe.obj ⊗ (S l).probe.obj}
    (h : SymPlGH.Evaluation.Odd.Fine.TwistPassage (S r).probe (S l).probe t) :
    SymPlGH.Evaluation.Odd.Fine.TwistPassage (wordChain X r) (wordChain X l)
      (InducedCategory.homMk t : (wordChain X l).obj ⊗ (wordChain X r).obj ⟶
        (wordChain X r).obj ⊗ (wordChain X l).obj) :=
  ⟨InducedCategory.hom_ext h.unitary, InducedCategory.hom_ext h.unitary', InducedCategory.hom_ext h.natR,
    InducedCategory.hom_ext h.natL', InducedCategory.hom_ext h.unitR, InducedCategory.hom_ext h.unitL'⟩

/-- **The twist of two closed ranges of word chains** (Section 15 on the vacua): a twist of the probes of two sides
passing projections of both probes restricts to a twist of the split algebras on the ranges of the projections. -/
theorem wordChain_twistSplit {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
    {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x))) {r l : Pk}
    {t : (S l).probe.obj ⊗ (S r).probe.obj ⟶ (S r).probe.obj ⊗ (S l).probe.obj}
    (h : SymPlGH.Evaluation.Odd.Fine.TwistPassage (S r).probe (S l).probe t)
    {ER : (S r).probe.obj ⟶ (S r).probe.obj} {EL : (S l).probe.obj ⟶ (S l).probe.obj} {cR cL : ℝ}
    (hR : RangeClosure (wordChain X r) (InducedCategory.homMk ER) cR)
    (hL : RangeClosure (wordChain X l) (InducedCategory.homMk EL) cL) {XR XL : AWords (lobj X)}
    {ιR : XR ⟶ (wordChain X r).obj} {ιL : XL ⟶ (wordChain X l).obj}
    (isoR : ιR ≫ (AWords.dagger d (lobj X)).adjoint ιR = 𝟙 XR)
    (projR : (AWords.dagger d (lobj X)).adjoint ιR ≫ ιR =
      (InducedCategory.homMk ER : (wordChain X r).obj ⟶ (wordChain X r).obj))
    (isoL : ιL ≫ (AWords.dagger d (lobj X)).adjoint ιL = 𝟙 XL)
    (projL : (AWords.dagger d (lobj X)).adjoint ιL ≫ ιL =
      (InducedCategory.homMk EL : (wordChain X l).obj ⟶ (wordChain X l).obj))
    (commL : (EL ▷ (S r).probe.obj) ≫ t = t ≫ ((S r).probe.obj ◁ EL))
    (commR : ((S l).probe.obj ◁ ER) ≫ t = t ≫ (ER ▷ (S l).probe.obj)) :
    SymPlGH.Evaluation.Odd.Fine.TwistPassage (hR.splitAlgebra ιR isoR projR) (hL.splitAlgebra ιL isoL projL)
      ((ιL ⊗ₘ ιR) ≫ (InducedCategory.homMk t : (wordChain X l).obj ⊗ (wordChain X r).obj ⟶
        (wordChain X r).obj ⊗ (wordChain X l).obj) ≫
        ((AWords.dagger d (lobj X)).adjoint ιR ⊗ₘ (AWords.dagger d (lobj X)).adjoint ιL)) :=
  Chains.twistPassage_split (wordChain_twist X r l h) hR hL isoR projR isoL projL (InducedCategory.hom_ext commL)
    (InducedCategory.hom_ext commR)

/-- **The units of a twist carry the product of the two units to the reversed product.** -/
theorem twist_unit_tensor {A B : FrobeniusAlgebra d} {τ : B.obj ⊗ A.obj ⟶ A.obj ⊗ B.obj}
    (h : SymPlGH.Evaluation.Odd.Fine.TwistPassage A B τ) :
    ((λ_ (𝟙_ C)).inv ≫ (B.unit ⊗ₘ A.unit)) ≫ τ = (λ_ (𝟙_ C)).inv ≫ (A.unit ⊗ₘ B.unit) := by
  calc ((λ_ (𝟙_ C)).inv ≫ (B.unit ⊗ₘ A.unit)) ≫ τ
      = (λ_ (𝟙_ C)).inv ≫ (B.unit ▷ 𝟙_ C) ≫ ((B.obj ◁ A.unit) ≫ τ) := by
        rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
    _ = ((λ_ (𝟙_ C)).inv ≫ ((B.unit ▷ 𝟙_ C) ≫ (ρ_ B.obj).hom)) ≫ (λ_ B.obj).inv ≫ (A.unit ▷ B.obj) := by
        rw [h.unitR]; simp only [Category.assoc]
    _ = (B.unit ≫ (λ_ B.obj).inv) ≫ (A.unit ▷ B.obj) := by
        rw [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc, Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (A.unit ⊗ₘ B.unit) := by
        rw [leftUnitor_inv_naturality, MonoidalCategory.tensorHom_def', Category.assoc]

/-- An endomorphism of the unit acting equally on both sides of an object acts equally on both sides of the source
of an isometry into it. -/
theorem unitCommutes_of_isometry {z : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (i : X ⟶ Y) (iso : i ≫ d.adjoint i = 𝟙 X)
    (h : UnitCommutes z Y) : UnitCommutes z X := by
  have h' : lact z Y = ract z Y := h
  show lact z X = ract z X
  calc lact z X = lact z X ≫ i ≫ d.adjoint i := by rw [iso, Category.comp_id]
    _ = i ≫ lact z Y ≫ d.adjoint i := by rw [← Category.assoc, lact_natural, Category.assoc]
    _ = i ≫ ract z Y ≫ d.adjoint i := by rw [h']
    _ = ract z X ≫ i ≫ d.adjoint i := by rw [← Category.assoc, ← ract_natural, Category.assoc]
    _ = ract z X := by rw [iso, Category.comp_id]

/-- The product of a left and a right position of a chain datum is idempotent. -/
theorem pos_idem (D : ChainData d act) (i : Fin D.hL) (j : Fin D.hR) :
    (D.zL i ≫ D.zR j) ≫ (D.zL i ≫ D.zR j) = D.zL i ≫ D.zR j := by
  have hl := D.zL_idem i i
  have hr := D.zR_idem j j
  simp only [↓reduceIte] at hl hr
  rw [Category.assoc, ← Category.assoc (D.zR j), ChainData.unit_scalar_comm (D.zR j) (D.zL i), Category.assoc, hr,
    ← Category.assoc, hl]

/-! ### Detector families: the passed slot -/

/-- **Section 15, for the strands**: a crossing of two letters whose tensor with a letter carrying a cup of
invertible cut Gram, followed by the right action of the position, has actual realization, is natural for the
strand of every detector of the family on which the position acts equally on both sides. -/
theorem DetectorFamily.natural_of_cutCross {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x : F.Ξ) {a b w : L} {W' : C} {cup : 𝟙_ C ⟶ A.obj w ⊗ W'} {e : 𝟙_ C ⟶ 𝟙_ C}
    (he : e ≫ e = e) (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) cup e ≫ y = 𝟙 _)
    (hX : UnitCommutes e (A.obj (F.letter x)))
    (c : aread A.obj (.tensor (.of a) (.of b)) ⟶ aread A.obj (.tensor (.of b) (.of a)))
    (hunit : A.rstate (.tensor (.of a) (.of b)) ≫ c = A.rstate (.tensor (.of b) (.of a)))
    (actual : A.realize (U := .tensor (.tensor (.of a) (.of b)) (.of w))
      (V := .tensor (.tensor (.of b) (.of a)) (.of w))
      ((c ▷ A.obj w) ≫ ract e (aread A.obj (.tensor (.tensor (.of b) (.of a)) (.of w)))) ∈ act.actual) :
    (aWordDetector (w := FreeMonoidalCategory.of (F.letter x)) (F.letters x)).Natural
      (InducedCategory.homMk c : (show AWords A.obj from .tensor (.of a) (.of b)) ⟶ .tensor (.of b) (.of a)) := by
  unfold DetectorPassage.Natural
  apply InducedCategory.hom_ext
  exact A.natural_of_cutCross (F.law x) (F.rule x) (F.states x) he hgram hX c hunit actual

/-- **The braid relations of the strands of a detector family** (Section 44 and Lemma 15.16, on words): the passage
of the strand of every detector through every word is natural for the strand of every detector. -/
theorem DetectorFamily.word_pass_natural {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x y : F.Ξ) (T : AWords A.obj) :
    (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural
      ((aWordDetector (w := FreeMonoidalCategory.of (F.letter x)) (F.letters x)).pass T) :=
  aWordPass_natural_of_letters (w := FreeMonoidalCategory.of (F.letter x))
    (w' := FreeMonoidalCategory.of (F.letter y)) (F.letters x) (F.letters y) (fun l =>
    F.wordNatural_of_state (U := .tensor (.of (F.letter x)) (.of l)) (V := .tensor (.of l) (.of (F.letter x)))
      (F.letters x l).map
      (by
        change ((λ_ (𝟙_ C)).inv ≫ (A.σ (F.letter x) ⊗ₘ A.σ l)) ≫ (F.letters x l).map =
          (λ_ (𝟙_ C)).inv ≫ (A.σ l ⊗ₘ A.σ (F.letter x))
        rw [Category.assoc]
        exact A.state_pass (F.rule x) (F.states x) (A.σ (F.letter x)) l)
      (DetectorFamily.realize_actual (A := A) (F.letters_actual x l)) y) T

/-! ### Detector families: the passing slot -/

/-- A map natural for the passages of two objects through every letter is natural for their cabled passages
through every word. -/
theorem objNatural_cablePassage {D : ChainData d act} {X Y : C} {p : ∀ b, Passage d X (D.letter b)}
    {q : ∀ b, Passage d Y (D.letter b)} {g : X ⟶ Y} (h : ∀ b, ObjNatural (p b) (q b) g) :
    ∀ T, ObjNatural (D.cablePassage p T) (D.cablePassage q T) g
  | [] => ObjNatural.throughUnit g
  | b :: T => ObjNatural.cable (h b) (objNatural_cablePassage h T)

/-- A map of products natural for the passages through every letter is natural for the cabled passages through every
word. -/
theorem objNatural_cablePassage₂ {D : ChainData d act} {X Y : C} {p : ∀ b, Passage d X (D.letter b)}
    {q : ∀ b, Passage d Y (D.letter b)} {g : X ⊗ Y ⟶ Y ⊗ X}
    (h : ∀ b, ObjNatural ((p b).tensorLeft (q b)) ((q b).tensorLeft (p b)) g) :
    ∀ T, ObjNatural ((D.cablePassage p T).tensorLeft (D.cablePassage q T))
      ((D.cablePassage q T).tensorLeft (D.cablePassage p T)) g
  | [] => ObjNatural.congr (tensorLeft_throughUnit_map X Y).symm (tensorLeft_throughUnit_map Y X).symm
      (ObjNatural.throughUnit g)
  | b :: T => ObjNatural.congr (tensorLeft_cable_map _ _ _ _).symm (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable (h b) (objNatural_cablePassage₂ h T))

/-- **(Section 15) for the passages of two detectors of a family through a letter**: a map natural for the cabled
passages through the realization word of the letter is natural for the compressed passages. -/
theorem DetectorFamily.objNatural_letter₂ {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x y x' y' : F.Ξ) (l : L)
    {g : A.obj (F.letter x) ⊗ A.obj (F.letter y) ⟶ A.obj (F.letter x') ⊗ A.obj (F.letter y')}
    (h : ObjNatural ((D.cablePassage (F.q x) (A.word l)).tensorLeft (D.cablePassage (F.q y) (A.word l)))
      ((D.cablePassage (F.q x') (A.word l)).tensorLeft (D.cablePassage (F.q y') (A.word l))) g) :
    ObjNatural ((F.letters x l).tensorLeft (F.letters y l)) ((F.letters x' l).tensorLeft (F.letters y' l)) g :=
  ObjNatural.congr
    (Passage.restrictCarrier_tensorLeft _ _ _ _ (F.rule x l) (F.rule y l) _)
    (Passage.restrictCarrier_tensorLeft _ _ _ _ (F.rule x' l) (F.rule y' l) _)
    (ObjNatural.restrictCarrier (A.ι l) (A.ι_iso l) (Passage.rule_tensorLeft _ _ _ (F.rule x l) (F.rule y l))
      (Passage.rule_tensorLeft _ _ _ (F.rule x' l) (F.rule y' l)) h)

/-- The same for a product of the letter of a detector with itself into the letter. -/
theorem DetectorFamily.objNatural_letter_mul {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x : F.Ξ) (l : L)
    {g : A.obj (F.letter x) ⊗ A.obj (F.letter x) ⟶ A.obj (F.letter x)}
    (h : ObjNatural ((D.cablePassage (F.q x) (A.word l)).tensorLeft (D.cablePassage (F.q x) (A.word l)))
      (D.cablePassage (F.q x) (A.word l)) g) :
    ObjNatural ((F.letters x l).tensorLeft (F.letters x l)) (F.letters x l) g :=
  ObjNatural.congr (Passage.restrictCarrier_tensorLeft _ _ _ _ (F.rule x l) (F.rule x l) _) rfl
    (ObjNatural.restrictCarrier (A.ι l) (A.ι_iso l) (Passage.rule_tensorLeft _ _ _ (F.rule x l) (F.rule x l))
      (F.rule x l) h)

/-- The same for a point of the letter of a detector. -/
theorem DetectorFamily.objNatural_letter_unit {D : ChainData d act} {L : Type} {A : Realized D L}
    (F : DetectorFamily A) (x : F.Ξ) (l : L) {g : 𝟙_ C ⟶ A.obj (F.letter x)}
    (h : ObjNatural (Passage.ofUnit (D.wordObj (A.word l))) (D.cablePassage (F.q x) (A.word l)) g) :
    ObjNatural (Passage.ofUnit (A.obj l)) (F.letters x l) g :=
  ObjNatural.congr (Passage.ofUnit_restrictCarrier_map (A.ι l) (A.ι_iso l)) rfl
    (ObjNatural.restrictCarrier (A.ι l) (A.ι_iso l) (Passage.rule_ofUnit _) (F.rule x l) h)

/-- **A map of the letters of two pairs of detectors flips through a letter** when it is natural for the compressed
passages through the letter. -/
theorem DetectorFamily.flips_letter {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)
    (x y x' y' : F.Ξ) (l : L)
    {f : (show AWords A.obj from .tensor (.of (F.letter x)) (.of (F.letter y))) ⟶
      .tensor (.of (F.letter x')) (.of (F.letter y'))}
    (h : ObjNatural ((F.letters x l).tensorLeft (F.letters y l)) ((F.letters x' l).tensorLeft (F.letters y' l))
      f.hom) :
    DetectorPassage.Flips
      (DetectorPassage.cable (aWordDetector (w := .of (F.letter x)) (F.letters x))
        (aWordDetector (w := .of (F.letter y)) (F.letters y)))
      (DetectorPassage.cable (aWordDetector (w := .of (F.letter x')) (F.letters x'))
        (aWordDetector (w := .of (F.letter y')) (F.letters y'))) f (FreeMonoidalCategory.of l) := by
  unfold DetectorPassage.Flips
  apply InducedCategory.hom_ext
  exact h

/-- **A product of the letter of a detector passes a letter** as the cable of its inputs when it is natural for the
compressed passages through the letter. -/
theorem DetectorFamily.mulFlip_letter {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)
    (x : F.Ξ) (l : L)
    {m : (show AWords A.obj from .tensor (.of (F.letter x)) (.of (F.letter x))) ⟶ .of (F.letter x)}
    (h : ObjNatural ((F.letters x l).tensorLeft (F.letters x l)) (F.letters x l) m.hom) :
    (aWordDetector (w := .of (F.letter x)) (F.letters x)).MulFlip m (FreeMonoidalCategory.of l) := by
  unfold DetectorPassage.MulFlip
  apply InducedCategory.hom_ext
  exact h

/-- **A point of the letter of a detector passes a letter literally** when it is natural for the compressed
passages through the letter. -/
theorem DetectorFamily.unitFlip_letter {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)
    (x : F.Ξ) (l : L) {e : (show AWords A.obj from .unit) ⟶ .of (F.letter x)}
    (h : ObjNatural (Passage.ofUnit (A.obj l)) (F.letters x l) e.hom) :
    (aWordDetector (w := .of (F.letter x)) (F.letters x)).UnitFlip e (FreeMonoidalCategory.of l) := by
  unfold DetectorPassage.UnitFlip
  apply InducedCategory.hom_ext
  unfold ObjNatural at h
  simp only [Passage.ofUnit] at h
  have h2 := congrArg (fun g => (λ_ (A.obj l)).inv ≫ g) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h2
  exact h2

/-! ### Vacuum algebras on the letters of lifts -/

section LiftVacua

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The strand of a lift** (for Lemma 15.17): the passage of the letter of the lift through every word over the
alphabet, the cable of its realized passages through the letters. -/
abbrev liftStrand (x : Ξ) : DetectorPassage (AWords.dagger d (lobj X)) :=
  aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) ((liftFamily real ru X hru fix hut law).letters x)

/-- **The braid relations of the strands of the lifts** (Section 44 and Lemma 15.16). -/
theorem liftStrand_braid (p p' : Ξ) (T : AWords (lobj X)) :
    (liftStrand real ru X hru fix hut law p).Natural ((liftStrand real ru X hru fix hut law p').pass T) :=
  DetectorFamily.word_pass_natural (liftFamily real ru X hru fix hut law) p' p T

/-- **A crossing of two probes is natural for every strand** (Section 15, with the anchor rule of Lemma 15.16 at
the cut by a position `e`): it carries the product of the units to the reversed product, and followed through `Wᵛ`
by the right action of `e` it is actual. -/
theorem liftStrand_natural_cutCross (p : Ξ) {l r : Pk} {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) D.cup e ≫ y = 𝟙 _) (hX : UnitCommutes e (X p).range)
    (t : (S l).probe.obj ⊗ (S r).probe.obj ⟶ (S r).probe.obj ⊗ (S l).probe.obj)
    (hunit : ((λ_ (𝟙_ C)).inv ≫ ((S l).probe.unit ⊗ₘ (S r).probe.unit)) ≫ t =
      (λ_ (𝟙_ C)).inv ≫ ((S r).probe.unit ⊗ₘ (S l).probe.unit))
    (hact : ((t ▷ D.Wd) ≫ ract e (((S r).probe.obj ⊗ (S l).probe.obj) ⊗ D.Wd)) ∈ act.actual) :
    (liftStrand real ru X hru fix hut law p).Natural
      (InducedCategory.homMk t : (wordChain X l).obj ⊗ (wordChain X r).obj ⟶
        (wordChain X r).obj ⊗ (wordChain X l).obj) :=
  DetectorFamily.natural_of_cutCross (liftFamily real ru X hru fix hut law) p (a := .inr (.inl l))
    (b := .inr (.inl r)) (w := .inl true) (cup := D.cup) he hgram hX t hunit
    (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix) hact)

/-- **A vacuum on the letter of a lift** (Section 15): a closed projection `E` of the word chain of the side of
the lift, with range the letter of the lift, split by an isometry `ι` of the letter into the probe; `ι` reads the
state of the letter as the unit of the probe and back, is actual, and is natural for the passages of the lift and of
the probe through `W` and `Wᵛ` (Lemma 15.16). -/
structure LiftVacuum (x : Ξ) where
  /-- The vacuum projection of the probe. -/
  E : (S (side x)).probe.obj ⟶ (S (side x)).probe.obj
  /-- The scale of the closure. -/
  s : ℝ
  closure : RangeClosure (wordChain X (side x)) (InducedCategory.homMk E) s
  /-- The inclusion of the letter of the lift into the probe. -/
  ι : (X x).range ⟶ (S (side x)).probe.obj
  iso : ι ≫ d.adjoint ι = 𝟙 _
  proj : d.adjoint ι ≫ ι = E
  state : lstate X (.inr (.inr x)) ≫ ι = (S (side x)).probe.unit
  unit : (S (side x)).probe.unit ≫ d.adjoint ι = lstate X (.inr (.inr x))
  actual : ι ∈ act.actual
  natural : ∀ b, ObjNatural ((X x).letterPassage b) ((S (side x)).letterPassage b) ι

namespace LiftVacuum

variable {X} {x : Ξ} (V : LiftVacuum X x)

/-- The inclusion of the letter of the lift into the word chain of its side. -/
abbrev ιW : (show AWords (lobj X) from FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) ⟶ (wordChain X (side x)).obj :=
  InducedCategory.homMk V.ι

/-- The inclusion of the vacuum into the chain word is an isometry. -/
theorem ιW_iso : V.ιW ≫ (AWords.dagger d (lobj X)).adjoint V.ιW = 𝟙 _ :=
  InducedCategory.hom_ext V.iso

/-- The range projection of the vacuum inclusion is the vacuum projection `E`. -/
theorem ιW_proj : (AWords.dagger d (lobj X)).adjoint V.ιW ≫ V.ιW =
    (InducedCategory.homMk V.E : (wordChain X (side x)).obj ⟶ (wordChain X (side x)).obj) :=
  InducedCategory.hom_ext V.proj

/-- **The vacuum algebra on the letter of the lift** (Section 15): the product
`c^(-1/2) (ι ⊗ ι) m ι^*` and the unit `c^(1/2) η ι^*` of the split closed range, `c` the scale of the closure. -/
def alg : FrobeniusAlgebra (AWords.dagger d (lobj X)) := V.closure.splitAlgebra V.ιW V.ιW_iso V.ιW_proj

/-- The multiplication of the vacuum algebra is the scaled compressed chain multiplication. -/
theorem alg_mul : V.alg.mul = RangeClosure.k V.s • ((V.ιW ⊗ₘ V.ιW) ≫ (wordChain X (side x)).mul ≫
    (AWords.dagger d (lobj X)).adjoint V.ιW) := rfl

/-- The unit of the vacuum algebra is the scaled compressed chain unit. -/
theorem alg_unit : V.alg.unit =
    RangeClosure.k' V.s • ((wordChain X (side x)).unit ≫ (AWords.dagger d (lobj X)).adjoint V.ιW) :=
  rfl

/-- The inclusion is natural for the passages of the lift and of the probe through every word in `W` and `Wᵛ`. -/
theorem wordNatural (T : List Bool) :
    ObjNatural ((X x).wordPassage T) (D.probeWordPassage (S (side x)) T) V.ι :=
  objNatural_cablePassage V.natural T

/-- **The inclusion of the letter is natural for every strand** (Lemma 15.16 with the anchor of Lemma 15.16). -/
theorem ιW_natural (p : Ξ) : (liftStrand real ru X hru fix hut law p).Natural V.ιW :=
  (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .of (Sum.inr (Sum.inr x)))
    (V := .of (Sum.inr (Sum.inl (side x)))) V.ι V.state
    (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix) V.actual) p

/-- **The product of the vacuum algebra is natural for every strand** (Lemma 15.16: Lemma 15.16 with the unit
anchor). -/
theorem natMul (p : Ξ) : (liftStrand real ru X hru fix hut law p).Natural V.alg.mul :=
  natural_splitMul V.closure V.ιW V.ιW_iso V.ιW_proj
    ((liftFamily real ru X hru fix hut law).wordNatural_of_state
      (U := .tensor (.of (Sum.inr (Sum.inr x))) (.of (Sum.inr (Sum.inr x)))) (V := .of (Sum.inr (Sum.inr x)))
      ((V.ι ⊗ₘ V.ι) ≫ (S (side x)).probe.mul ≫ d.adjoint V.ι)
      (unit_tensor_isometry (S (side x)) V.ι _ V.state V.unit)
      (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix)
        (act.comp_mem (actual_tensorHom act V.actual V.actual)
          (act.comp_mem (side_mul_actual (S := S) (side x)) (act.adjoint_mem V.actual)))) p)

/-- **The unit of the vacuum algebra is natural for every strand** (Section 15). -/
theorem natUnit (p : Ξ) : (liftStrand real ru X hru fix hut law p).Natural V.alg.unit :=
  natural_splitUnit V.closure V.ιW V.ιW_iso V.ιW_proj
    ((liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit) (V := .of (Sum.inr (Sum.inr x)))
      ((S (side x)).probe.unit ≫ d.adjoint V.ι) ((Category.id_comp _).trans V.unit)
      (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix)
        (act.comp_mem (side_unit_actual (S := S) (side x)) (act.adjoint_mem V.actual))) p)

/-- **The unit of the vacuum algebra passes the strand of its lift through every letter** (Lemma 15.16: the unit of
the passing strand passes literally). -/
theorem flipUnit (l : Bool ⊕ (Pk ⊕ Ξ)) :
    (liftStrand real ru X hru fix hut law x).UnitFlip V.alg.unit (FreeMonoidalCategory.of l) := by
  have hn := V.wordNatural (lword real X l)
  have h0 : ObjNatural (Passage.ofUnit (D.wordObj (lword real X l))) ((X x).wordPassage (lword real X l))
      ((S (side x)).probe.unit ≫ d.adjoint V.ι) :=
    ((unitFlip_iff _ _).mp (word_unit (ChainData.FamilyLaws.laws (D := D) (S := S) (side x)) _)).comp hn.adjoint
  refine DetectorFamily.unitFlip_letter (liftFamily real ru X hru fix hut law) x l ?_
  refine DetectorFamily.objNatural_letter_unit (liftFamily real ru X hru fix hut law) x l ?_
  rw [alg_unit, AWords.smul_hom]
  exact objNatural_smul _ h0

/-- **The product of the vacuum algebra passes the strand of its lift through every letter as the cable of its two
inputs** (Section 15: it is natural for the COPY). -/
theorem flipMul (l : Bool ⊕ (Pk ⊕ Ξ)) :
    (liftStrand real ru X hru fix hut law x).MulFlip V.alg.mul (FreeMonoidalCategory.of l) := by
  have hn := V.wordNatural (lword real X l)
  have h0 : ObjNatural (((X x).wordPassage (lword real X l)).tensorLeft ((X x).wordPassage (lword real X l)))
      ((X x).wordPassage (lword real X l)) (((V.ι ⊗ₘ V.ι) ≫ (S (side x)).probe.mul) ≫ d.adjoint V.ι) :=
    ((ObjNatural.tensor hn hn).comp ((mulNatural_iff _ _).mp
      (word_mul (ChainData.FamilyLaws.laws (D := D) (S := S) (side x)) _))).comp hn.adjoint
  rw [Category.assoc] at h0
  refine DetectorFamily.mulFlip_letter (liftFamily real ru X hru fix hut law) x l ?_
  refine DetectorFamily.objNatural_letter_mul (liftFamily real ru X hru fix hut law) x l ?_
  rw [alg_mul, AWords.smul_hom]
  exact objNatural_smul _ h0

end LiftVacuum

end LiftVacua

/-! ### Two vacua twisted by a crossing of their probes -/

section Twist

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)
  {t : (S (side false)).probe.obj ⊗ (S (side true)).probe.obj ⟶ (S (side true)).probe.obj ⊗ (S (side false)).probe.obj}

/-- **The twist of the two vacuum algebras** (Section 15): the crossing of the probes compressed to the letters
of the two lifts. -/
def liftVacTau (t : (S (side false)).probe.obj ⊗ (S (side true)).probe.obj ⟶
    (S (side true)).probe.obj ⊗ (S (side false)).probe.obj) :
    (V false).alg.obj ⊗ (V true).alg.obj ⟶ (V true).alg.obj ⊗ (V false).alg.obj :=
  ((V false).ιW ⊗ₘ (V true).ιW) ≫
    (InducedCategory.homMk t : (wordChain X (side false)).obj ⊗ (wordChain X (side true)).obj ⟶
      (wordChain X (side true)).obj ⊗ (wordChain X (side false)).obj) ≫
    ((AWords.dagger d (lobj X)).adjoint (V true).ιW ⊗ₘ (AWords.dagger d (lobj X)).adjoint (V false).ιW)

/-- **The two vacuum algebras are twisted by the compressed crossing** (Section 15): when the crossing twists the
probes and passes both vacuum projections (Section 15). -/
theorem liftVacTau_twist (ht : SymPlGH.Evaluation.Odd.Fine.TwistPassage (S (side true)).probe (S (side false)).probe t)
    (hL : ((V false).E ▷ (S (side true)).probe.obj) ≫ t = t ≫ ((S (side true)).probe.obj ◁ (V false).E))
    (hR : ((S (side false)).probe.obj ◁ (V true).E) ≫ t = t ≫ ((V true).E ▷ (S (side false)).probe.obj)) :
    SymPlGH.Evaluation.Odd.Fine.TwistPassage (V true).alg (V false).alg (liftVacTau X V t) :=
  wordChain_twistSplit X ht (V true).closure (V false).closure (V true).ιW_iso (V true).ιW_proj (V false).ιW_iso
    (V false).ιW_proj hL hR

/-- **The twist of the vacua is natural for every strand** when the crossing is. -/
theorem liftVacTau_natural
    (hC : ∀ p, (liftStrand real ru X hru fix hut law p).Natural
      (InducedCategory.homMk t : (wordChain X (side false)).obj ⊗ (wordChain X (side true)).obj ⟶
        (wordChain X (side true)).obj ⊗ (wordChain X (side false)).obj)) (p : Bool) :
    (liftStrand real ru X hru fix hut law p).Natural (liftVacTau X V t) :=
  DetectorPassage.natural_comp
    (DetectorPassage.natural_tensorHom ((V false).ιW_natural real ru hru fix hut law p)
      ((V true).ιW_natural real ru hru fix hut law p))
    (DetectorPassage.natural_comp (hC p)
      (DetectorPassage.natural_tensorHom
        (DetectorPassage.natural_adjoint ((V true).ιW_natural real ru hru fix hut law p))
        (DetectorPassage.natural_adjoint ((V false).ιW_natural real ru hru fix hut law p))))

/-- **The twist of the vacua carries the cable of the strands in one order to the cable in the other order through
every letter** (Section 15 and Lemma 15.16), when the crossing is natural for the passages of the probes through `W` and
`Wᵛ` (Section 15). -/
theorem liftVacTau_flip
    (hW : ∀ b, ObjNatural (((S (side false)).letterPassage b).tensorLeft ((S (side true)).letterPassage b))
      (((S (side true)).letterPassage b).tensorLeft ((S (side false)).letterPassage b)) t)
    (l : Bool ⊕ (Pk ⊕ Bool)) :
    DetectorPassage.Flips
      (DetectorPassage.cable (liftStrand real ru X hru fix hut law false) (liftStrand real ru X hru fix hut law true))
      (DetectorPassage.cable (liftStrand real ru X hru fix hut law true) (liftStrand real ru X hru fix hut law false))
      (liftVacTau X V t) (FreeMonoidalCategory.of l) := by
  have hf := (V false).wordNatural (lword real X l)
  have ht := (V true).wordNatural (lword real X l)
  exact DetectorFamily.flips_letter (liftFamily real ru X hru fix hut law) false true true false l
    (DetectorFamily.objNatural_letter₂ (liftFamily real ru X hru fix hut law) false true true false l
      ((ObjNatural.tensor hf ht).comp ((objNatural_cablePassage₂ hW (lword real X l)).comp
        (ObjNatural.tensor ht.adjoint hf.adjoint))))

/-- **The passages of the two lifts through every word over the alphabet** (for Lemma 15.17). -/
def liftVacPassages : Chains.StrandPassages (fun x => (V x).alg) where
  pass p T := (liftStrand real ru X hru fix hut law p).pass T
  tensor p T T' := (liftStrand real ru X hru fix hut law p).tensor T T'
  unit p := (liftStrand real ru X hru fix hut law p).unit
  unitary p T := (liftStrand real ru X hru fix hut law p).unitary T
  unitary' p T := (liftStrand real ru X hru fix hut law p).unitary' T

/-- **The two vacua of the lifts as braided strands** (Lemma 15.16 and Section 15): the vacuum algebras
twisted by the compressed crossing, with the passages of the lifts. -/
def liftVacuaBraided
    (ht : SymPlGH.Evaluation.Odd.Fine.TwistPassage (S (side true)).probe (S (side false)).probe t)
    (hL : ((V false).E ▷ (S (side true)).probe.obj) ≫ t = t ≫ ((S (side true)).probe.obj ◁ (V false).E))
    (hR : ((S (side false)).probe.obj ◁ (V true).E) ≫ t = t ≫ ((V true).E ▷ (S (side false)).probe.obj))
    (hC : ∀ p, (liftStrand real ru X hru fix hut law p).Natural
      (InducedCategory.homMk t : (wordChain X (side false)).obj ⊗ (wordChain X (side true)).obj ⟶
        (wordChain X (side true)).obj ⊗ (wordChain X (side false)).obj))
    (hW : ∀ b, ObjNatural (((S (side false)).letterPassage b).tensorLeft ((S (side true)).letterPassage b))
      (((S (side true)).letterPassage b).tensorLeft ((S (side false)).letterPassage b)) t) :
    Chains.BraidedStrands (fun x => (V x).alg) (liftVacTau X V t) where
  toStrandPassages := liftVacPassages real ru X hru fix hut law V
  twist := liftVacTau_twist X V ht hL hR
  natMul p p' := (V p').natMul real ru hru fix hut law p
  natUnit p p' := (V p').natUnit real ru hru fix hut law p
  natTau p := liftVacTau_natural real ru X hru fix hut law V hC p
  braid p p' T := liftStrand_braid real ru X hru fix hut law p p' T
  flipUnit p p' := (V p).flipUnit real ru hru fix hut law (.inr (.inr p'))
  flipMul p p' := (V p).flipMul real ru hru fix hut law (.inr (.inr p'))
  flipTau p' := liftVacTau_flip real ru X hru fix hut law V hW (.inr (.inr p'))

end Twist

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The cut of the joint crossing through `Wᵛ` -/

namespace SymPlGH.Evaluation.Odd.Chains.ChainData.JointCorner

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

/-- **The joint crossing read through `Wᵛ` and cut by the position is actual** (Section 15): it is the
corner crossing read through the passages on the right (`crossing_right`). -/
theorem crossing_right_actual :
    ((J.jointCrossing.C ▷ D.Wd) ≫ ract J.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.Wd)) ∈ act.actual := by
  change ((J.crossing ▷ D.Wd) ≫ ract J.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.Wd)) ∈ act.actual
  rw [← J.crossing_right]
  exact act.comp_mem (ChainData.tensorLeft_actual D.Rd_actual D.Sd_actual)
    (act.comp_mem (act.whiskerLeft_mem _ J.cross_actual)
      (act.adjoint_mem (ChainData.tensorLeft_actual D.Sd_actual D.Rd_actual)))

end SymPlGH.Evaluation.Odd.Chains.ChainData.JointCorner
