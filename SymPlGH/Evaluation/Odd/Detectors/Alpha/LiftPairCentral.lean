module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairFrobenius
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RoutePass
public import SymPlGH.Evaluation.Odd.Record.StrandBasicPassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation

/-!
# The algebra on two lift ranges is central for the detector ranges (Sections 15 and 44 and Lemma 15.17)

Lemma 15.17 (a code of the cell: its structure maps intertwine the passages of its word through
the letters; `J` a range in `X_t ⊗ X_f`), Section 44 (central maps
of the detector ranges, read in the ambient).

The passage of the word `X₁ ⊗ X₂` of two detector ranges through an object of the ambient is given summandwise by the
passages of the pair through the words (`liftPairCable_routePass`), and so is the passage of its square. The
projection, the product and the unit of the algebra on two lift ranges are given summandwise
(`liftPairAmb_e_route`, `liftPairAmb_mul_route`, `liftPairAmb_unit_route`). So **when they intertwine the passages of
the pair through every word, they are central** for the detector ranges (`liftPairRange_e_central`,
`liftPairRange_mul_central`, `liftPairRange_unit_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Compile.Bal
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

open scoped Notation.E Notation.FL Notation.RL

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbP (Y : AWords (lobj X)) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `Unit × Unit` has exactly one element. -/
local instance uniqueUnitPairP : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩

/-- `(A ⊗ B).ι` has exactly one element. -/
local instance uniqueTensorP (A B : AAmbient (lobj X)) [Unique A.ι] [Unique B.ι] : Unique (A ⊗ B).ι := by
  change Unique (A.ι × B.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

variable {x₁ x₂ : Ξ}

/-- The passage of the pair of two lifts through a word. -/
abbrev liftPairPass (x₁ x₂ : Ξ) (v : AWords (lobj X)) :
    Passage d (aread (lobj X) (liftPairWord X x₁ x₂)) (aread (lobj X) v) :=
  (((FL).letters x₁).word v).tensorLeft (((FL).letters x₂).word v)

/-- The summand passage of the pair of two detectors through a word. -/
abbrev liftPairEntry (x₁ x₂ : Ξ) (v : AWords (lobj X)) : liftPairWord X x₁ x₂ ⊗ v ⟶ v ⊗ liftPairWord X x₁ x₂ :=
  InducedCategory.homMk (liftPairPass real ru X hru fix hut law x₁ x₂ v).map

/-- **The passage of the word of two detector ranges through an object of the ambient is given summandwise** by the
passages of the pair through the words. -/
theorem liftPairCable_routePass :
    RoutePass (A := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      ((RL).ambCable (.tensor (.letter x₁) (.letter x₂)))
      (fun _ v => liftPairEntry real ru X hru fix hut law x₁ x₂ v) := by
  have h := routePass_cable
    (routePass_aDetector (f := lobj X) (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ((FL).letters x₁))
    (routePass_aDetector (f := lobj X) (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))) ((FL).letters x₂))
  intro T
  refine (h T).trans ?_
  refine aRoute_congr _ _ _ _ rfl fun _ => heq_of_eq ?_
  apply InducedCategory.hom_ext
  simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
    AWords.associator_hom_hom, AWords.associator_inv_hom, aWordPassIso]
  rfl

variable (B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂)))


/-- **The projection of the algebra on two lift ranges is given summandwise.** -/
theorem liftPairAmb_e_route :
    (liftPairAmb X B).e = route (X := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Equiv.refl _) (fun _ => (InducedCategory.homMk B.e : liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂)) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  have hr : ∀ (g : ∀ _ : Unit × Unit, liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂),
      route (X := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) (Equiv.refl _) g ((), ()) ((), ()) = g ((), ()) :=
    fun g => by
      unfold route
      split_ifs with h
      · exact (congrArg (g ((), ()) ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
      · exact absurd rfl h
  rw [hr]
  change ((liftPairCmp X x₁ x₂).hom ≫ (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).e ≫
    (Envelope.monoidalDagger (AWords.dagger d (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom) ((), ()) ((), ()) = _
  simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply,
    Envelope.monoidalDagger_adjoint_apply, Envelope.embedRange_e_apply]
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ B.e ≫ d.adjoint (𝟙 _) = B.e
  rw [d.adjoint_id, Category.id_comp, Category.comp_id]

/-- **The projection of the algebra on two lift ranges is central for the detector ranges** when it intertwines the
passages of the pair through every word. -/
theorem liftPairRange_e_central (L : LiftPairLaws X B)
    (he : ∀ v, ObjNatural (liftPairPass real ru X hru fix hut law x₁ x₂ v)
      (liftPairPass real ru X hru fix hut law x₁ x₂ v) B.e) :
    IsCentral (RL).tcRangeCentralLetters (U := .tensor (.letter x₁) (.letter x₂))
      (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).e := by
  refine (RL).isCentral_of_ambient _ fun T => ?_
  have hW := liftPairCable_routePass real ru X hru fix hut law symm (x₁ := x₁) (x₂ := x₂)
  have hc := routePass_comm hW hW (Equiv.refl _)
    (fun _ => (InducedCategory.homMk B.e : liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂)) (fun _ v => by
      apply InducedCategory.hom_ext
      exact he v) T
  have e1 := rangeUnd_liftPairRange_e real ru hru fix hut law symm L
  rw [e1, liftPairAmb_e_route]
  exact hc

/-- **The unit of the algebra on two lift ranges is given summandwise.** -/
theorem liftPairAmb_unit_route :
    (liftPairAmb X B).unit = route (X := 𝟙_ (AAmbient (lobj X)))
      (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Equiv.prodUnique Unit Unit).symm
      (fun _ => (InducedCategory.homMk B.unit : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂)) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  have hr : ∀ (g : ∀ _ : Unit, 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂),
      route (X := 𝟙_ (AAmbient (lobj X)))
        (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
          (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) (Equiv.prodUnique Unit Unit).symm g ()
        ((), ()) = g () :=
    fun g => by
      unfold route
      split_ifs with h
      · exact (congrArg (g () ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
      · exact absurd rfl h
  rw [hr]
  change ((Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).unit ≫
    (Envelope.monoidalDagger (AWords.dagger d (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom) () ((), ()) = _
  simp only [Mat_.comp_apply, Fintype.sum_unique, embeddingTensorIso_hom_apply,
    Envelope.monoidalDagger_adjoint_apply, Envelope.embedRange_unit_apply]
  apply InducedCategory.hom_ext
  change B.unit ≫ d.adjoint (𝟙 _) = B.unit
  rw [d.adjoint_id, Category.comp_id]

/-- **The unit of the algebra on two lift ranges is central for the detector ranges** when it is passed by the pair as
through the unit, through every word. -/
theorem liftPairRange_unit_central (L : LiftPairLaws X B)
    (hu : ∀ v, ObjNatural (Passage.ofUnit (aread (lobj X) v)) (liftPairPass real ru X hru fix hut law x₁ x₂ v)
      B.unit) :
    IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
      (liftPairRange real ru hru fix hut law symm L).unit := by
  refine (RL).isCentral_of_ambient _ fun T => ?_
  have hW := liftPairCable_routePass real ru X hru fix hut law symm (x₁ := x₁) (x₂ := x₂)
  have hc := routePass_comm routePass_unit hW (Equiv.prodUnique Unit Unit).symm
    (fun _ => (InducedCategory.homMk B.unit : 𝟙_ (AWords (lobj X)) ⟶ liftPairWord X x₁ x₂)) (fun _ v => by
      apply InducedCategory.hom_ext
      have h := hu v
      unfold ObjNatural at h
      simp only [Passage.ofUnit] at h
      simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
        AWords.leftUnitor_hom_hom, AWords.rightUnitor_inv_hom]
      exact h) T
  have e1 := rangeUnd_liftPairRange_unit real ru hru fix hut law symm L
  rw [e1, liftPairAmb_unit_route]
  exact hc

/-- The square of the word of two lift letters. -/
abbrev liftPairSq (x₁ x₂ : Ξ) : AAmbient (lobj X) :=
  ((E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
      (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) ⊗
    ((E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
      (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))

/-- **The product of the algebra on two lift ranges is given summandwise.** -/
theorem liftPairAmb_mul_route :
    (liftPairAmb X B).mul = route (X := liftPairSq X x₁ x₂)
      (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
        (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂))))
      (Equiv.prodUnique (Unit × Unit) (Unit × Unit))
      (fun _ => (InducedCategory.homMk B.mul :
        liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂)) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  have hr : ∀ (g : ∀ _ : (Unit × Unit) × (Unit × Unit), liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶
      liftPairWord X x₁ x₂),
      route (X := liftPairSq X x₁ x₂)
        (Y := (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₁))) ⊗
          (E).obj (FreeMonoidalCategory.of (Sum.inr (Sum.inr x₂)))) (Equiv.prodUnique (Unit × Unit) (Unit × Unit)) g
        (((), ()), ((), ())) ((), ()) = g (((), ()), ((), ())) :=
    fun g => by
      unfold route
      split_ifs with h
      · exact (congrArg (g _ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
      · exact absurd rfl h
  rw [hr]
  change (((liftPairCmp X x₁ x₂).hom ⊗ₘ (liftPairCmp X x₁ x₂).hom) ≫
    (Envelope.embedRange (RangeFrobenius.toAWords (liftPairWord X x₁ x₂) B)).mul ≫
    (Envelope.monoidalDagger (AWords.dagger d (lobj X))).adjoint (liftPairCmp X x₁ x₂).hom)
      (((), ()), ((), ())) ((), ()) = _
  simp only [Mat_.comp_apply, Fintype.sum_unique, Envelope.monoidalDagger_adjoint_apply,
    Envelope.embedRange_mul_apply, embeddingTensorIso_hom_apply]
  change ((((liftPairCmp X x₁ x₂).hom : Mat_.Hom _ _) ((), ()) () ⊗ₘ
    ((liftPairCmp X x₁ x₂).hom : Mat_.Hom _ _) ((), ()) ()) ≫ _) = _
  simp only [embeddingTensorIso_hom_apply]
  apply InducedCategory.hom_ext
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ B.mul ≫ d.adjoint (𝟙 _) = B.mul
  rw [d.adjoint_id, Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- **The product of the algebra on two lift ranges is central for the detector ranges** when it intertwines the
passage of the square of the pair with that of the pair, through every word. -/
theorem liftPairRange_mul_central (L : LiftPairLaws X B)
    (hm : ∀ v, ObjNatural ((liftPairPass real ru X hru fix hut law x₁ x₂ v).tensorLeft
      (liftPairPass real ru X hru fix hut law x₁ x₂ v)) (liftPairPass real ru X hru fix hut law x₁ x₂ v) B.mul) :
    IsCentral (RL).tcRangeCentralLetters
      (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
      (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul := by
  refine (RL).isCentral_of_ambient _ fun T => ?_
  have hW := liftPairCable_routePass real ru X hru fix hut law symm (x₁ := x₁) (x₂ := x₂)
  have hWW := routePass_cable hW hW
  have hc := routePass_comm hWW hW (Equiv.prodUnique (Unit × Unit) (Unit × Unit))
    (fun _ => (InducedCategory.homMk B.mul : liftPairWord X x₁ x₂ ⊗ liftPairWord X x₁ x₂ ⟶ liftPairWord X x₁ x₂))
    (fun _ v => by
      apply InducedCategory.hom_ext
      have h := hm v
      unfold ObjNatural at h
      simp only [Passage.tensorLeft] at h
      simp only [InducedCategory.comp_hom, AWords.whiskerRight_hom, AWords.whiskerLeft_hom,
        AWords.associator_hom_hom, AWords.associator_inv_hom, Category.assoc] at h ⊢
      exact h) T
  have e1 := rangeUnd_liftPairRange_mul real ru hru fix hut law symm L
  rw [e1, liftPairAmb_mul_route]
  exact hc

section Letters

variable {L : Type} {f : L → C} {X₁ X₂ : C} (p₁ : ALetters d f X₁) (p₂ : ALetters d f X₂)

/-- **An endomorphism of a pair natural for the pair passages through the letters is natural for them through every
word.** -/
theorem objNatural_pairWord (g : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂)
    (h : ∀ l, ObjNatural ((p₁ l).tensorLeft (p₂ l)) ((p₁ l).tensorLeft (p₂ l)) g) :
    ∀ v, ObjNatural ((p₁.word v).tensorLeft (p₂.word v)) ((p₁.word v).tensorLeft (p₂.word v)) g
  | .of l => h l
  | .unit => ObjNatural.congr (tensorLeft_throughUnit_map _ _).symm (tensorLeft_throughUnit_map _ _).symm
      (ObjNatural.throughUnit g)
  | .tensor A B => ObjNatural.congr (tensorLeft_cable_map _ _ _ _).symm (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable (objNatural_pairWord g h A) (objNatural_pairWord g h B))

/-- **A product on a pair natural for the passages of its square and of the pair through the letters is natural for
them through every word.** -/
theorem objNatural_pairWord_mul (g : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂)
    (h : ∀ l, ObjNatural (((p₁ l).tensorLeft (p₂ l)).tensorLeft ((p₁ l).tensorLeft (p₂ l)))
      ((p₁ l).tensorLeft (p₂ l)) g) :
    ∀ v, ObjNatural (((p₁.word v).tensorLeft (p₂.word v)).tensorLeft ((p₁.word v).tensorLeft (p₂.word v)))
      ((p₁.word v).tensorLeft (p₂.word v)) g
  | .of l => h l
  | .unit => ObjNatural.congr
      ((Structure.tensorLeft_maps_congr (tensorLeft_throughUnit_map _ _) (tensorLeft_throughUnit_map _ _)).trans
        (tensorLeft_throughUnit_map _ _)).symm
      (tensorLeft_throughUnit_map _ _).symm (ObjNatural.throughUnit g)
  | .tensor A B => ObjNatural.congr
      ((Structure.tensorLeft_maps_congr (tensorLeft_cable_map _ _ _ _) (tensorLeft_cable_map _ _ _ _)).trans
        (tensorLeft_cable_map _ _ _ _)).symm
      (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable (objNatural_pairWord_mul g h A) (objNatural_pairWord_mul g h B))

/-- **A point of a pair passed by the pair as through the unit at the letters is passed so through every word.** -/
theorem objNatural_pairWord_unit (g : 𝟙_ C ⟶ X₁ ⊗ X₂)
    (h : ∀ l, ObjNatural (Passage.ofUnit (f l)) ((p₁ l).tensorLeft (p₂ l)) g) :
    ∀ v, ObjNatural (Passage.ofUnit (aread f v)) ((p₁.word v).tensorLeft (p₂.word v)) g
  | .of l => h l
  | .unit => ObjNatural.congr rfl (tensorLeft_throughUnit_map _ _).symm (ObjNatural.ofUnit_throughUnit g)
  | .tensor A B => ObjNatural.congr rfl (tensorLeft_cable_map _ _ _ _).symm
      (ObjNatural.cable_ofUnit (objNatural_pairWord_unit g h A) (objNatural_pairWord_unit g h B))

end Letters

/-- **The projection, the product and the unit of the algebra on two lift ranges are central for the detector
ranges** when they intertwine the passages of the pair through the letters (Lemma 15.17). -/
theorem liftPairRange_central_of_letters (L : LiftPairLaws X B)
    (he : ∀ l, ObjNatural ((((FL).letters x₁) l).tensorLeft (((FL).letters x₂) l))
      ((((FL).letters x₁) l).tensorLeft (((FL).letters x₂) l)) B.e)
    (hm : ∀ l, ObjNatural (((((FL).letters x₁) l).tensorLeft (((FL).letters x₂) l)).tensorLeft
      ((((FL).letters x₁) l).tensorLeft (((FL).letters x₂) l))) ((((FL).letters x₁) l).tensorLeft
        (((FL).letters x₂) l)) B.mul)
    (hu : ∀ l, ObjNatural (Passage.ofUnit (lobj X l)) ((((FL).letters x₁) l).tensorLeft (((FL).letters x₂) l))
      B.unit) :
    IsCentral (RL).tcRangeCentralLetters (U := .tensor (.letter x₁) (.letter x₂))
        (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).e ∧
      IsCentral (RL).tcRangeCentralLetters
        (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
        (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul ∧
      IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
        (liftPairRange real ru hru fix hut law symm L).unit :=
  ⟨liftPairRange_e_central real ru X hru fix hut law symm B L (objNatural_pairWord _ _ B.e he),
    liftPairRange_mul_central real ru X hru fix hut law symm B L (objNatural_pairWord_mul _ _ B.mul hm),
    liftPairRange_unit_central real ru X hru fix hut law symm B L (objNatural_pairWord_unit _ _ B.unit hu)⟩

end SymPlGH.Evaluation.Odd.Detectors.Alpha
