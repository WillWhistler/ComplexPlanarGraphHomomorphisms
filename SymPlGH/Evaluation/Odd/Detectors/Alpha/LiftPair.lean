module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftIota
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# The pair data of the chains and the lift detectors (Section 44; the identity of Lemma 15.16(b))

Section 44 (the chains `P` with their word inclusions, units, products, dualities,
passages through `W` and the reorderings of two chains are arrows of the natural category, and the identity of
Lemma 15.16(b) holds on `P`).

* `half`: the half-braidings of the detector ranges through the chains (Section 44);
* `swap`: the reorderings of two chains: the identity for two chains of one side, and for the two sides
  the crossing of one probe through the realization of the other (Section 15), natural by the anchor rule
  and unitary by the projection rule of the full probe at the realization (Lemma 15.16);
* `J`: the isometry `P P → X P`, `√s (1 ⊗ m^*)(ι^* ⊗ 1)`, from the identity
  `s (1 ⊗ m)(Π ⊗ 1)(1 ⊗ m^*) = 1` of Lemma 15.16(b) at the full chain (`Gram`, Section 44).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.DetectorPassage SymPlGH.MatrixEnvelope
  SymPlGH.Decision.Compile.Bal CategoryTheory.Idempotents SymPlGH.IdempotentCompletion
  SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.ComplexDagger
  SymPlGH.Decision.Spaces.Words

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- Objects of a full subcategory with equal underlying objects are equal. -/
theorem fullSubcategory_eq {C' : Type*} [Category C'] {P : ObjectProperty C'} {a b : P.FullSubcategory}
    (h : a.obj = b.obj) : a = b := by
  cases a; cases b; cases h; rfl

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X)

local notation "E" => Mat_.embedding (AWords (lobj X))

/-! ### The reorderings of two chains -/

/-- The crossing of the probe of side `a` through the realization of the probe of side `b`, as a map of
words. -/
def crossW (a b : Pk) : plW X a ⊗ plW X b ⟶ plW X b ⊗ plW X a :=
  InducedCategory.homMk (B.crossing a b).map

include hru fix hut law in
/-- The lift detectors are natural for the chain crossings. -/
theorem crossW_natural (a b : Pk) (y : Ξ) :
    (wdet B.real ru X hru fix hut law y).Natural (crossW B X a b) := by
  refine (liftFamily B.real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inr (Sum.inl a))) (.of (Sum.inr (Sum.inl b)))) (V := .tensor (.of (Sum.inr (Sum.inl b))) (.of (Sum.inr (Sum.inl a))))
    (B.crossing a b).map ?_ (DetectorFamily.realize_actual ?_) y
  · have t := B.unit_transparent_crossing hut a b
    unfold Passage.Transparent at t
    change ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S b).probe.unit)) ≫ (B.crossing a b).map =
      (λ_ (𝟙_ C)).inv ≫ ((S b).probe.unit ⊗ₘ (S a).probe.unit)
    calc ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S b).probe.unit)) ≫ (B.crossing a b).map
        = (S a).probe.unit ≫ ((ρ_ _).inv ≫ _ ◁ (S b).probe.unit ≫ (B.crossing a b).map) := by
          rw [MonoidalCategory.tensorHom_def, unitors_inv_equal]
          simp only [Category.assoc]
          rw [← rightUnitor_inv_naturality_assoc]
      _ = (S a).probe.unit ≫ (λ_ _).inv ≫ (S b).probe.unit ▷ _ := by rw [t]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def', leftUnitor_inv_naturality_assoc, whisker_exchange]
  · exact act.comp_mem (act.whiskerLeft_mem _ (B.real b).incl_actual) (act.comp_mem
      (word_actual _) (act.whiskerRight_mem _ (act.adjoint_mem (B.real b).incl_actual)))

/-- The chain crossings are unitary. -/
theorem crossW_unitary (a b : Pk) :
    crossW B X a b ≫ (AWords.dagger d (lobj X)).adjoint (crossW B X a b) = 𝟙 _ ∧
      (AWords.dagger d (lobj X)).adjoint (crossW B X a b) ≫ crossW B X a b = 𝟙 _ :=
  ⟨by ext; exact (B.crossing a b).unitary_left, by ext; exact (B.crossing a b).unitary_right⟩

/-- The ambient embedding of words commutes with adjoints. -/
theorem amb_map_adjoint {A A' : AWords (lobj X)} (g : A ⟶ A') :
    (aAmbientDagger d (lobj X)).adjoint ((E).map g) = (E).map ((AWords.dagger d (lobj X)).adjoint g) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  rfl

/-- The adjoint of the inverse tensor comparison of the ambient embedding is the comparison. -/
theorem embeddingTensorIso_adjoint_inv (A A' : AWords (lobj X)) :
    (aAmbientDagger d (lobj X)).adjoint (embeddingTensorIso A A').inv = (embeddingTensorIso A A').hom := by
  rw [← embeddingTensorIso_adjoint, (aAmbientDagger d (lobj X)).adjoint_adjoint]

/-- The crossing of two probes in the ambient. -/
def crossAmb (a b : Pk) :
    (E).obj (plW X a) ⊗ (E).obj (plW X b) ⟶ (E).obj (plW X b) ⊗ (E).obj (plW X a) :=
  (embeddingTensorIso (plW X a) (plW X b)).hom ≫ (E).map (crossW B X a b) ≫
    (embeddingTensorIso (plW X b) (plW X a)).inv

/-- The ambient chain crossings are unitary. -/
theorem crossAmb_unitary (a b : Pk) :
    IsUnitary (aAmbientDagger d (lobj X)) (crossAmb B X a b) := by
  constructor
  · unfold crossAmb
    simp only [(aAmbientDagger d (lobj X)).adjoint_comp, embeddingTensorIso_adjoint,
      embeddingTensorIso_adjoint_inv, amb_map_adjoint, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((E).map _), ← (E).map_comp, (crossW_unitary B X a b).1, (E).map_id,
      Category.id_comp, Iso.hom_inv_id]
  · unfold crossAmb
    simp only [(aAmbientDagger d (lobj X)).adjoint_comp, embeddingTensorIso_adjoint,
      embeddingTensorIso_adjoint_inv, amb_map_adjoint, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((E).map _), ← (E).map_comp, (crossW_unitary B X a b).2, (E).map_id,
      Category.id_comp, Iso.hom_inv_id]

include hru fix hut law in
/-- The lift detectors are natural for the ambient chain crossings. -/
theorem crossAmb_natural (a b : Pk) (y : Ξ) :
    (liftXs B.real ru X hru fix hut law y).Natural (crossAmb B X a b) :=
  natural_comp (aNatural_route _ _ _ (fun _ => natural_id _)) (natural_comp
    (aAmbient_natural _ _ (crossW_natural B ru X hru fix hut law a b y))
    ((tensorSplitNat B.real ru X hru fix hut law (plW X b) (plW X a)).2 y))

/-- The chain of a detector as an object of `Tc`. -/
abbrev chainTcObj (p : Ξ) := (liftChainTc B.real ru X hru fix hut law p).obj

/-- The square of the chain objects of `Tc` as self-adjoint ranges. -/
abbrev chainRange (p : Ξ) :=
  incl (tcDagger (liftXs B.real ru X hru fix hut law) (liftGens B.real ru X hru fix hut law))
    (chainTcObj B ru X hru fix hut law p)

/-- Lifts on the same side have the same chain object. -/
theorem chainTcObj_eq {p q : Ξ} (h : side p = side q) :
    chainTcObj B ru X hru fix hut law p = chainTcObj B ru X hru fix hut law q :=
  fullSubcategory_eq (by
    change (⟨(E).obj (plW X (side p))⟩ : NaturalCat (liftXs B.real ru X hru fix hut law)) =
      ⟨(E).obj (plW X (side q))⟩
    rw [h])

/-- **The reorderings of two chains** (Section 44 and Lemma 15.16). -/
theorem lift_swap (p q : Ξ) : ∃ s : chainRange B ru X hru fix hut law p ⊗ chainRange B ru X hru fix hut law q ⟶
    chainRange B ru X hru fix hut law q ⊗ chainRange B ru X hru fix hut law p,
    IsUnitary (DaggerKaroubi.monoidalDagger (tcDagger (liftXs B.real ru X hru fix hut law)
      (liftGens B.real ru X hru fix hut law))) s := by
  by_cases h : side p = side q
  · have e : chainRange B ru X hru fix hut law p = chainRange B ru X hru fix hut law q :=
      congrArg (incl (tcDagger (liftXs B.real ru X hru fix hut law) (liftGens B.real ru X hru fix hut law)))
        (chainTcObj_eq B ru X hru fix hut law h)
    refine ⟨eqToHom (by rw [e]), ?_, ?_⟩
    · rw [SymPlGH.Tensor.Symmetry.adjoint_eqToHom, eqToHom_trans, eqToHom_refl]
    · rw [SymPlGH.Tensor.Symmetry.adjoint_eqToHom, eqToHom_trans, eqToHom_refl]
  · let Ftc : chainTcObj B ru X hru fix hut law p ⊗ chainTcObj B ru X hru fix hut law q ⟶
        chainTcObj B ru X hru fix hut law q ⊗ chainTcObj B ru X hru fix hut law p :=
      ObjectProperty.homMk ⟨crossAmb B X (side p) (side q),
        fun y => crossAmb_natural B ru X hru fix hut law _ _ y⟩
    refine ⟨ObjectProperty.homMk ⟨Ftc, by
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Ftc ≫ (𝟙 _ ⊗ₘ 𝟙 _) = Ftc
      rw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id]⟩, ?_, ?_⟩
    · apply tcRange_hom_ext
      change crossAmb B X (side p) (side q) ≫ (aAmbientDagger d (lobj X)).adjoint (crossAmb B X (side p) (side q)) =
        𝟙 _ ⊗ₘ 𝟙 _
      rw [id_tensorHom_id]
      exact (crossAmb_unitary B X (side p) (side q)).1
    · apply tcRange_hom_ext
      change (aAmbientDagger d (lobj X)).adjoint (crossAmb B X (side p) (side q)) ≫ crossAmb B X (side p) (side q) =
        𝟙 _ ⊗ₘ 𝟙 _
      rw [id_tensorHom_id]
      exact (crossAmb_unitary B X (side p) (side q)).2

/-- **The half-braidings of the detector ranges through the chains** (Section 44). -/
theorem lift_half (z p : Ξ) :
    ∃ h : (liftDetectorRanges B.real ru X hru fix hut law symm).letter z ⊗
        chainRange B ru X hru fix hut law p ⟶
      chainRange B ru X hru fix hut law p ⊗ (liftDetectorRanges B.real ru X hru fix hut law symm).letter z,
    IsUnitary (DaggerKaroubi.monoidalDagger (tcDagger (liftXs B.real ru X hru fix hut law)
      (liftGens B.real ru X hru fix hut law))) h :=
  ⟨(liftDetectorRanges B.real ru X hru fix hut law symm).tcRangeCentralLetters.hb z _,
    (liftDetectorRanges B.real ru X hru fix hut law symm).tcRangeCentralLetters.unitary' z _,
    (liftDetectorRanges B.real ru X hru fix hut law symm).tcRangeCentralLetters.unitary z _⟩

/-! ### The isometry of the pair criterion -/

variable (hn : ∀ x, (X x).n = 2)

/-- **The identity of Lemma 15.16(b) at the full chain** (Section 44:
`s (1_D m)(Π 1_D)(1_D m^*) = 1_{D D}` transferred to
the chain): with `Π` the range projection of the lift `x` read on `P ⊗ P` and `m` the product of the probe,
`s (1 ⊗ m^*) (Π ⊗ 1) (1 ⊗ m) = 1` for a positive `s`. -/
def Gram : Prop :=
  ∀ x, ∃ s : ℝ, 0 < s ∧ (s : ℂ) • (((S (side x)).probe.obj ◁ d.adjoint (S (side x)).probe.mul) ≫
    (α_ _ _ _).inv ≫ ((d.adjoint (liftSquare X hn x).hom ≫ (liftSquare X hn x).hom) ▷ (S (side x)).probe.obj) ≫
      (α_ _ _ _).hom ≫ ((S (side x)).probe.obj ◁ (S (side x)).probe.mul)) = 𝟙 _

include hru fix hut law in
/-- The lift detectors are natural for the lift squares. -/
theorem liftSquare_natural (x y : Ξ) :
    (wdet B.real ru X hru fix hut law y).Natural (liftSquare X hn x) :=
  natural_comp (liftIncl_natural B.real ru X hru fix hut law x y)
    (natural_comp (natural_eqToHom _ _) (natural_whiskerLeft _ (natural_rightUnitor _)))

/-- If `s` times the Gram of `ι` through `μ` is the identity, the scaled map is an isometry. -/
theorem gram_iso_aux {P R : C} (μ : P ⊗ P ⟶ P) (ι : R ⟶ P ⊗ P) (s : ℝ) (hs : 0 < s)
    (hg : (s : ℂ) • ((P ◁ d.adjoint μ) ≫ (α_ P P P).inv ≫ ((d.adjoint ι ≫ ι) ▷ P) ≫ (α_ P P P).hom ≫
      (P ◁ μ)) = 𝟙 _) :
    (((Real.sqrt s : ℝ) : ℂ) • ((P ◁ d.adjoint μ) ≫ (α_ P P P).inv ≫ (d.adjoint ι ▷ P))) ≫
      d.adjoint (((Real.sqrt s : ℝ) : ℂ) • ((P ◁ d.adjoint μ) ≫ (α_ P P P).inv ≫ (d.adjoint ι ▷ P))) =
        𝟙 _ := by
  rw [map_smulₛₗ, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs.le]
  convert hg using 2
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
    LiftDagger.adjoint_associator_inv, Category.assoc, comp_whiskerRight]

/-- The isometry `√s (1 ⊗ m^*) (ι^* ⊗ 1)` as a map of words. -/
def jW (x : Ξ) (s : ℝ) : plW X (side x) ⊗ plW X (side x) ⟶ xW X x ⊗ plW X (side x) :=
  ((Real.sqrt s : ℝ) : ℂ) • ((plW X (side x) ◁ (AWords.dagger d (lobj X)).adjoint (wordChain (d := d) X (side x)).mul) ≫
    (α_ _ _ _).inv ≫ ((AWords.dagger d (lobj X)).adjoint (liftSquare X hn x) ▷ plW X (side x)))

/-- Under the Gram condition, the scaled lift inclusion is an isometry. -/
theorem jW_iso (x : Ξ) (s : ℝ) (hs : 0 < s)
    (hg : (s : ℂ) • (((S (side x)).probe.obj ◁ d.adjoint (S (side x)).probe.mul) ≫
      (α_ _ _ _).inv ≫ ((d.adjoint (liftSquare X hn x).hom ≫ (liftSquare X hn x).hom) ▷ (S (side x)).probe.obj) ≫
        (α_ _ _ _).hom ≫ ((S (side x)).probe.obj ◁ (S (side x)).probe.mul)) = 𝟙 _) :
    jW X hn x s ≫ (AWords.dagger d (lobj X)).adjoint (jW X hn x s) = 𝟙 _ := by
  ext
  exact gram_iso_aux (S (side x)).probe.mul (liftSquare X hn x).hom s hs hg

include hru fix hut law in
/-- The lift detectors are natural for the scaled lift inclusion. -/
theorem jW_natural (x : Ξ) (s : ℝ) (y : Ξ) : (wdet B.real ru X hru fix hut law y).Natural (jW X hn x s) :=
  natural_smul _ (natural_comp (natural_whiskerLeft _ (natural_adjoint
    (wordChain_mul_natural B.real ru X hru fix hut law _ y))) (natural_comp (natural_associator_inv _ _ _)
      (natural_whiskerRight (natural_adjoint (liftSquare_natural B ru X hru fix hut law hn x y)) _)))

/-- The isometry of the pair criterion in the ambient. -/
def jAmb (x : Ξ) (s : ℝ) :
    (E).obj (plW X (side x)) ⊗ (E).obj (plW X (side x)) ⟶ (E).obj (xW X x) ⊗ (E).obj (plW X (side x)) :=
  (embeddingTensorIso _ _).hom ≫ (E).map (jW X hn x s) ≫ (embeddingTensorIso _ _).inv

/-- The ambient scaled lift inclusion is an isometry when the word one is. -/
theorem jAmb_iso (x : Ξ) (s : ℝ) (h : jW X hn x s ≫ (AWords.dagger d (lobj X)).adjoint (jW X hn x s) = 𝟙 _) :
    jAmb X hn x s ≫ (aAmbientDagger d (lobj X)).adjoint (jAmb X hn x s) = 𝟙 _ := by
  unfold jAmb
  simp only [(aAmbientDagger d (lobj X)).adjoint_comp, embeddingTensorIso_adjoint,
    embeddingTensorIso_adjoint_inv, amb_map_adjoint, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((E).map _), ← (E).map_comp, h, (E).map_id, Category.id_comp, Iso.hom_inv_id]

include hru fix hut law in
/-- The lift detectors are natural for the ambient scaled lift inclusion. -/
theorem jAmb_natural (x : Ξ) (s : ℝ) (y : Ξ) :
    (liftXs B.real ru X hru fix hut law y).Natural (jAmb X hn x s) :=
  natural_comp (aNatural_route _ _ _ (fun _ => natural_id _)) (natural_comp
    (aAmbient_natural _ _ (jW_natural B ru X hru fix hut law hn x s y))
    ((tensorSplitNat B.real ru X hru fix hut law (xW X x) (plW X (side x))).2 y))

/-- **The isometry `P P → X P` of the pair criterion** (Section 44). -/
theorem lift_J (gram : Gram X hn) (p : Ξ) :
    ∃ j : chainRange B ru X hru fix hut law p ⊗ chainRange B ru X hru fix hut law p ⟶
      (liftDetectorRanges B.real ru X hru fix hut law symm).letter p ⊗ chainRange B ru X hru fix hut law p,
    IsIsometry (DaggerKaroubi.monoidalDagger (tcDagger (liftXs B.real ru X hru fix hut law)
      (liftGens B.real ru X hru fix hut law))) j := by
  obtain ⟨s, hs, hg⟩ := gram p
  let Jtc : chainTcObj B ru X hru fix hut law p ⊗ chainTcObj B ru X hru fix hut law p ⟶
      (liftDetectorRanges B.real ru X hru fix hut law symm).tcObjOf p ⊗ chainTcObj B ru X hru fix hut law p :=
    ObjectProperty.homMk ⟨jAmb X hn p s, fun y => jAmb_natural B ru X hru fix hut law hn p s y⟩
  have hp : (liftDetectorRanges B.real ru X hru fix hut law symm).tcProj p = 𝟙 _ := by
    apply tc_hom_ext; rfl
  refine ⟨ObjectProperty.homMk ⟨Jtc, by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Jtc ≫ ((liftDetectorRanges B.real ru X hru fix hut law symm).tcProj p ⊗ₘ 𝟙 _) = Jtc
    rw [hp, id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.comp_id]⟩, ?_⟩
  apply tcRange_hom_ext
  change jAmb X hn p s ≫ (aAmbientDagger d (lobj X)).adjoint (jAmb X hn p s) = 𝟙 _ ⊗ₘ 𝟙 _
  rw [id_tensorHom_id]
  exact jAmb_iso X hn p s (jW_iso X hn p s hs hg)

/-- **The pair data of the chains with the lift detector ranges** (Section 44; the identity of Lemma 15.16(b)). -/
theorem liftChainPairData (gram : Gram X hn) :
    PairData (DaggerKaroubi.monoidalDagger (tcDagger (liftXs B.real ru X hru fix hut law)
        (liftGens B.real ru X hru fix hut law)))
      (fun p => incl (tcDagger (liftXs B.real ru X hru fix hut law) (liftGens B.real ru X hru fix hut law))
        (liftChainTc B.real ru X hru fix hut law p).obj)
      (liftDetectorRanges B.real ru X hru fix hut law symm).letter where
  J p := lift_J B ru X hru fix hut law symm hn gram p
  swap p q := lift_swap B ru X hru fix hut law p q
  half z p := lift_half B ru X hru fix hut law symm z p

end SymPlGH.Evaluation.Odd.Detectors.Alpha
