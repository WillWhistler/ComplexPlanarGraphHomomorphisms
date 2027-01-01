module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.EmbedFrobenius
public import SymPlGH.Evaluation.Odd.Detectors.ChainNatural
public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily

/-!
# The detectors of the odd reference on the total-zero lifts (Section 44 and Lemma 15.16)

Section 44 (for each `P` the only detector is `X = Z_P`, given by the lift of the total-zero summand of `D D`;
each detector `X` has its passage `r^X_T : X T → T X` through every product `T` of `W` and `Wᵛ`, cabled from
its passage through the letters; the objects of the natural category are the products of letters and ranges)
and Lemma 15.16 (the lift and its passages, the anchored realizations and the symmetry).

The alphabet of the ambient has the two wires `W`, `Wᵛ` (`inl b`, the letters of the words, realized by
themselves: Section 44: the objects of the natural category are the products of `W` and `Wᵛ`), one letter for the
probe of each chain (`inr (inl b)`, realized in a word in `W`, `Wᵛ` by the anchored realization of
Lemma 15.16) and one letter for each detector (`inr (inr x)`, the range `X` of a total-zero lift on a power
`Pⁿ` of the probe of its chain, realized by its inclusion followed by the `n`-th power of the realization).
The letter states are the seed `v` at `W` and the dual seed `(1 ⊗ v^*) cup` at `Wᵛ` (left inverses `v^*` and
`cap (v ⊗ 1)`, by the snake of the pair: `wireState_retr`), the units of the probes, and the tensors of
units compressed to the lifts.

The probes form a family `S : Pk → D.ProbeSide` with the laws of `ChainData.FamilyLaws`: the two sides
`D.side` of the datum (`Pk = Bool`), or the sides `D.chainSides T` of a family of chains on its wire.

* `liftFamily`: the detector family; the detector `x` is the lift range with its own passages
  `r^X_T` (Lemma 15.16 preamble), compressed to the realizations of the letters.
* `liftDetector`, `liftDetector_pass_natural`, `liftDetector_symm`: Section 44 and Lemma 15.16.
* `liftChain`: the probe of each chain as a Frobenius algebra of the ambient; `liftChain_mul_natural`,
  `liftChain_unit_natural`: its product and unit are natural for every detector (Section 44 and Lemma 15.16).

The hypotheses are: the anchor rule of Lemma 15.16 for each lift (`AnchorLaw`); the transparency
of the realized units for the chains (Section 15); left inverses of the units of the probes (Lemma 15.16:
the unit goes to a vector of positive scalar squared norm); the projection of each lift fixes the tensor
of units (Section 15); and the symmetry of the crossings of the lifts (Lemma 15.16, `LiftSymm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-! ### Powers of the realizations -/

/-- The `n`-th power of a word. -/
def pw (T : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => T ++ pw T n

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))

/-- The `n`-th power of the realization of a probe. -/
def powIncl (b : Pk) : ∀ n, (S b).power n ⟶ D.wordObj (pw (real b).word n)
  | 0 => 𝟙 _
  | n + 1 => ((real b).incl ⊗ₘ powIncl b n) ≫ (D.appendIso _ _).inv

/-- The power inclusions of the probe into the wire words are isometries. -/
theorem powIncl_iso (b : Pk) : ∀ n, powIncl real b n ≫ d.adjoint (powIncl real b n) = 𝟙 _
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.comp_id]
  | n + 1 => by
    change (((real b).incl ⊗ₘ powIncl real b n) ≫ (D.appendIso _ _).inv) ≫
      d.adjoint (((real b).incl ⊗ₘ powIncl real b n) ≫ (D.appendIso _ _).inv) =
        𝟙 ((S b).probe.obj ⊗ (S b).power n)
    rw [adjoint_comp', D.appendIso_adjoint_inv,
      SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom, (real b).incl_iso, powIncl_iso b n, id_tensorHom_id]

/-- The power inclusions of the probe into the wire words are actual. -/
theorem powIncl_actual (b : Pk) : ∀ n, powIncl real b n ∈ act.actual
  | 0 => act.id_mem _
  | n + 1 => by
    refine act.comp_mem ?_ (D.appendIso_inv_actual _ _)
    rw [tensorHom_def]
    exact act.comp_mem (act.whiskerRight_mem _ (real b).incl_actual)
      (act.whiskerLeft_mem _ (powIncl_actual b n))

/-- The tensor of units of the power `Pⁿ` of a probe. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.ProbeSide.unitPow (s : D.ProbeSide) : ∀ n, 𝟙_ C ⟶ s.power n
  | 0 => 𝟙 _
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n)

variable (D) in
/-- The tensor of units of the power `Pⁿ` of a side of the datum. -/
abbrev unitPow (b : Bool) (n : ℕ) : 𝟙_ C ⟶ (D.side b).power n := (D.side b).unitPow n

variable (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)

/-- The left inverse of the tensor of units. -/
def ruPow (b : Pk) : ∀ n, (S b).power n ⟶ 𝟙_ C
  | 0 => 𝟙 _
  | n + 1 => (ru b ⊗ₘ ruPow b n) ≫ (λ_ (𝟙_ C)).hom

/-- The powers of the probe unit followed by the powers of the retraction are the identity. -/
theorem unitPow_ruPow (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _) (b : Pk) :
    ∀ n, (S b).unitPow n ≫ ruPow ru b n = 𝟙 _
  | 0 => Category.id_comp _
  | n + 1 => by
    change ((λ_ (𝟙_ C)).inv ≫ ((S b).probe.unit ⊗ₘ (S b).unitPow n)) ≫
      (ru b ⊗ₘ ruPow ru b n) ≫ (λ_ (𝟙_ C)).hom = _
    rw [Category.assoc, ← Category.assoc ((S b).probe.unit ⊗ₘ _), tensorHom_comp_tensorHom,
      hru, unitPow_ruPow hru b n, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- The realized tensor of units is passed literally by the chain (Lemma 15.16: so are the tensors of
units on the words of these realisations). -/
theorem unitPow_transparent (a b : Pk)
    (hut : (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)) :
    ∀ n, (D.probeWordPassage (S a) (pw (real b).word n)).Transparent ((S b).unitPow n ≫ powIncl real b n)
  | 0 => by
    unfold Passage.Transparent
    change (ρ_ _).inv ≫ _ ◁ (𝟙 _ ≫ 𝟙 _) ≫ (ρ_ _).hom ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 _ ≫ 𝟙 _) ▷ _
    simp
  | n + 1 => by
    have e : (S b).unitPow (n + 1) ≫ powIncl real b (n + 1) =
        ((λ_ (𝟙_ C)).inv ≫ (((S b).probe.unit ≫ (real b).incl) ⊗ₘ
          ((S b).unitPow n ≫ powIncl real b n))) ≫ (D.appendIso _ _).inv := by
      change ((λ_ (𝟙_ C)).inv ≫ ((S b).probe.unit ⊗ₘ (S b).unitPow n)) ≫
        ((real b).incl ⊗ₘ powIncl real b n) ≫ (D.appendIso _ _).inv = _
      rw [Category.assoc, ← Category.assoc ((S b).probe.unit ⊗ₘ _), tensorHom_comp_tensorHom,
        Category.assoc]
    rw [e]
    exact (D.relates_append _ _ _).inv.transparent
      (Passage.transparent_cable hut (unitPow_transparent a b hut n))

/-- The multiplication of each side probe is actual. -/
theorem side_mul_actual : ∀ b, (S b).probe.mul ∈ act.actual :=
  ChainData.FamilyLaws.mul_actual

/-- The unit of each side probe is actual. -/
theorem side_unit_actual : ∀ b, (S b).probe.unit ∈ act.actual :=
  ChainData.FamilyLaws.unit_actual

/-! ### The states of the wires -/

variable (D) in
/-- **The state of a wire**: the seed `v` at `W` (Section 15), the dual seed `(1 ⊗ v^*) cup` at `Wᵛ`. -/
def wireState : ∀ b, 𝟙_ C ⟶ D.letter b
  | false => D.seed
  | true => dualSeed D

variable (D) in
/-- **The left inverse of the state of a wire**: `v^*` at `W`, `cap (v ⊗ 1)` at `Wᵛ`. -/
def wireRetr : ∀ b, D.letter b ⟶ 𝟙_ C
  | false => d.adjoint D.seed
  | true => (λ_ D.Wd).inv ≫ D.seed ▷ D.Wd ≫ D.cap

variable (D) in
/-- **The dual seed has the left inverse `cap (v ⊗ 1)`**: by the snake of the pair `W`, `Wᵛ` the composite is
`v^* v = 1`. -/
theorem dualSeed_retr : dualSeed D ≫ ((λ_ D.Wd).inv ≫ D.seed ▷ D.Wd ≫ D.cap) = 𝟙 _ := by
  have e1 : D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom ≫ (λ_ D.Wd).inv ≫ D.seed ▷ D.Wd =
      (λ_ (D.Wd ⊗ D.W)).inv ≫ D.seed ▷ (D.Wd ⊗ D.W) ≫ D.W ◁ (D.Wd ◁ d.adjoint D.seed) ≫
        D.W ◁ (ρ_ D.Wd).hom := by
    rw [← whisker_exchange_assoc]
    monoidal
  have e2 : D.cup ≫ (λ_ (D.Wd ⊗ D.W)).inv ≫ D.seed ▷ (D.Wd ⊗ D.W) =
      D.seed ≫ (ρ_ D.W).inv ≫ D.W ◁ D.cup := by
    have ex := whisker_exchange D.seed D.cup
    calc D.cup ≫ (λ_ (D.Wd ⊗ D.W)).inv ≫ D.seed ▷ (D.Wd ⊗ D.W)
        = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ D.cup ≫ D.seed ▷ (D.Wd ⊗ D.W)) := by monoidal
      _ = (ρ_ (𝟙_ C)).inv ≫ (D.seed ▷ 𝟙_ C ≫ D.W ◁ D.cup) := by rw [ex]
      _ = _ := by monoidal
  have e3 : D.W ◁ (D.Wd ◁ d.adjoint D.seed) ≫ D.W ◁ (ρ_ D.Wd).hom ≫ D.cap =
      (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom ≫ d.adjoint D.seed := by
    have ex := whisker_exchange D.cap (d.adjoint D.seed)
    calc D.W ◁ (D.Wd ◁ d.adjoint D.seed) ≫ D.W ◁ (ρ_ D.Wd).hom ≫ D.cap
        = (α_ D.W D.Wd D.W).inv ≫ ((D.W ⊗ D.Wd) ◁ d.adjoint D.seed ≫ D.cap ▷ 𝟙_ C) ≫
            (ρ_ (𝟙_ C)).hom := by monoidal
      _ = (α_ D.W D.Wd D.W).inv ≫ (D.cap ▷ D.W ≫ 𝟙_ C ◁ d.adjoint D.seed) ≫ (ρ_ (𝟙_ C)).hom := by
            rw [ex]
      _ = _ := by monoidal
  unfold dualSeed
  calc (D.cup ≫ D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom) ≫ ((λ_ D.Wd).inv ≫ D.seed ▷ D.Wd ≫ D.cap)
      = D.cup ≫ (D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom ≫ (λ_ D.Wd).inv ≫ D.seed ▷ D.Wd) ≫ D.cap := by
        simp only [Category.assoc]
    _ = (D.cup ≫ (λ_ (D.Wd ⊗ D.W)).inv ≫ D.seed ▷ (D.Wd ⊗ D.W)) ≫
          (D.W ◁ (D.Wd ◁ d.adjoint D.seed) ≫ D.W ◁ (ρ_ D.Wd).hom ≫ D.cap) := by
        rw [e1]; simp only [Category.assoc]
    _ = D.seed ≫ ((ρ_ D.W).inv ≫ D.W ◁ D.cup ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom) ≫
          d.adjoint D.seed := by
        rw [e2, e3]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [D.snake_W, Category.id_comp, D.seed_iso]

/-- The wire state followed by the wire retraction is the identity. -/
theorem wireState_retr (b : Bool) : wireState D b ≫ wireRetr D b = 𝟙 _ := by
  cases b
  · exact D.seed_iso
  · exact dualSeed_retr D

/-- The probes pass the state of each wire literally (Section 15 and the genuine mates). -/
theorem wireState_transparent (a : Pk) (b : Bool) : ((S a).letterPassage b).Transparent (wireState D b) := by
  cases b
  · exact ChainData.FamilyLaws.seed a
  · exact ChainData.FamilyLaws.dualSeed a

/-- The cabled passage of a probe through the one-letter word of a wire passes its realized state. -/
theorem wireState_cable_transparent (a : Pk) (b : Bool) :
    (D.cablePassage (S a).letterPassage [b]).Transparent (wireState D b ≫ (ρ_ (D.letter b)).inv) := by
  have h := Passage.transparent_cable (wireState_transparent a b)
    (show (Passage.throughUnit (d := d) (S a).probe.obj).Transparent (𝟙 (𝟙_ C)) by
      unfold Passage.Transparent Passage.throughUnit; simp)
  have e : (λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ 𝟙 (𝟙_ C)) = wireState D b ≫ (ρ_ (D.letter b)).inv := by
    rw [tensorHom_id, unitors_inv_equal, rightUnitor_inv_naturality]
  rw [e] at h
  exact h

/-! ### The alphabet and the detector family -/

variable {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))

/-- The objects of the letters: the wires, the probes and the lift ranges. -/
def lobj : Bool ⊕ (Pk ⊕ Ξ) → C
  | .inl b => D.letter b
  | .inr (.inl b) => (S b).probe.obj
  | .inr (.inr x) => (X x).range

/-- The realization words of the letters. -/
def lword : Bool ⊕ (Pk ⊕ Ξ) → List Bool
  | .inl b => [b]
  | .inr (.inl b) => (real b).word
  | .inr (.inr x) => pw (real (side x)).word (X x).n

/-- The realizations of the letters. -/
def lincl : ∀ l, lobj X l ⟶ D.wordObj (lword real X l)
  | .inl b => (ρ_ (D.letter b)).inv
  | .inr (.inl b) => (real b).incl
  | .inr (.inr x) => (X x).incl ≫ powIncl real (side x) (X x).n

/-- The states of the letters: the wire states, the units, and the tensors of units compressed to the
lifts. -/
def lstate : ∀ l, 𝟙_ C ⟶ lobj X l
  | .inl b => wireState D b
  | .inr (.inl b) => (S b).probe.unit
  | .inr (.inr x) => (S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl

/-- The left inverses of the letter states. -/
def lretr : ∀ l, lobj X l ⟶ 𝟙_ C
  | .inl b => wireRetr D b
  | .inr (.inl b) => ru b
  | .inr (.inr x) => (X x).incl ≫ ruPow ru (side x) (X x).n

variable (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

include fix in
/-- The state of a lift followed by its inclusion projection is the unit power. -/
theorem lstate_incl (x : Ξ) :
    ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl = (S (side x)).unitPow (X x).n := by
  rw [Category.assoc]; exact fix x

include fix in
/-- The state of a lift followed by its word inclusion is the unit power followed by the power
    inclusion. -/
theorem lstate_lincl (x : Ξ) :
    (lstate X (.inr (.inr x)) ≫ lincl real X (.inr (.inr x)) : 𝟙_ C ⟶ D.wordObj (lword real X (.inr (.inr x)))) =
      (S (side x)).unitPow (X x).n ≫ powIncl real (side x) (X x).n := by
  change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl ≫ powIncl real _ _ = _
  rw [← Category.assoc, lstate_incl X fix]

include fix in
/-- **The realized alphabet of the odd detectors.** -/
def liftAlphabet : Realized D (Bool ⊕ (Pk ⊕ Ξ)) where
  obj := lobj X
  word := lword real X
  ι := lincl real X
  ι_actual
    | .inl b => by
      have := act.adjoint_mem (act.rightUnitor_mem (D.letter b))
      rwa [d.adjoint_rightUnitor] at this
    | .inr (.inl b) => (real b).incl_actual
    | .inr (.inr x) => act.comp_mem (X x).incl_actual (powIncl_actual real _ _)
  ι_iso
    | .inl b => by
      change (ρ_ (D.letter b)).inv ≫ d.adjoint (ρ_ (D.letter b)).inv = 𝟙 _
      rw [adjoint_rightUnitor_inv, Iso.inv_hom_id]
    | .inr (.inl b) => (real b).incl_iso
    | .inr (.inr x) => by
      change ((X x).incl ≫ powIncl real _ _) ≫ d.adjoint ((X x).incl ≫ powIncl real _ _) = _
      rw [adjoint_comp', Category.assoc, ← Category.assoc (powIncl real _ _), powIncl_iso,
        Category.id_comp, (X x).incl_iso]
      rfl
  σ := lstate X
  ρ := lretr ru X
  σ_ρ
    | .inl b => wireState_retr b
    | .inr (.inl b) => hru b
    | .inr (.inr x) => by
      change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl ≫ ruPow ru _ _ = 𝟙 _
      rw [← Category.assoc, lstate_incl X fix, unitPow_ruPow ru hru]

variable (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
  ((S b).probe.unit ≫ (real b).incl))

include fix hut in
/-- The lift passages are transparent to the lift states. -/
theorem lift_statesPass (x : Ξ) : ∀ l,
    (D.cablePassage (X x).letterPassage (lword real X l)).Transparent (lstate X l ≫ lincl real X l)
  | .inl b => (X x).lift_transparent (wireState_cable_transparent (side x) b)
  | .inr (.inl b) => (X x).lift_transparent (hut (side x) b)
  | .inr (.inr y) => by
    rw [lstate_lincl real X fix]
    exact (X x).lift_transparent (unitPow_transparent real (side x) (side y) (hut _ _) _)

include hut in
/-- **The detector family of the total-zero lifts** (for Lemma 15.17). -/
def liftFamily (law : ∀ x, AnchorLaw (X x).wordPassage) :
    DetectorFamily (liftAlphabet real ru X hru fix) where
  Ξ := Ξ
  letter x := .inr (.inr x)
  q x := (X x).letterPassage
  actual x b := (X x).letterPassage_actual b
  law := law
  states x := lift_statesPass real X fix hut x

variable (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The detector of a total-zero lift** (Section 44 and Lemma 15.16): the lift range with its own
passages, an object of the ambient of words over the probes and the lift ranges. -/
abbrev liftDetector (x : Ξ) : DetectorPassage (aAmbientDagger d (lobj X)) :=
  (liftFamily real ru X hru fix hut law).detector x

/-- **The passages of the detectors are natural** (Section 44 and Lemma 15.16): the passages of the detectors
are natural for every detector. -/
theorem liftDetector_pass_natural (x y : Ξ) (T : AAmbient (lobj X)) :
    (liftDetector real ru X hru fix hut law y).Natural ((liftDetector real ru X hru fix hut law x).pass T) :=
  (liftFamily real ru X hru fix hut law).pass_natural x y T

/-- The passage of the lift `x` through the lift `y`: the passage of `x` through the realization word of
`y`, compressed by the realization of `y`. -/
def liftCross (x y : Ξ) : (X x).range ⊗ (X y).range ⟶ (X y).range ⊗ (X x).range :=
  ((X x).range ◁ lincl real X (.inr (.inr y))) ≫ ((X x).wordPassage (lword real X (.inr (.inr y)))).map ≫
    (d.adjoint (lincl real X (.inr (.inr y))) ▷ (X x).range)

/-- **The symmetry of Lemma 15.16 on the lifts**: the passage of `x` through `y` followed by the passage of
`y` through `x` is the identity. -/
def LiftSymm : Prop := ∀ x y, liftCross real X x y ≫ liftCross real X y x = 𝟙 _


/-- **(Section 15), the double passages of the detectors are trivial** in the ambient. -/
theorem liftDetector_symm (symm : LiftSymm real X) (x y : Ξ) :
    (liftDetector real ru X hru fix hut law x).pass (liftDetector real ru X hru fix hut law y).obj ≫
      (liftDetector real ru X hru fix hut law y).pass (liftDetector real ru X hru fix hut law x).obj = 𝟙 _ :=
  (liftFamily real ru X hru fix hut law).symm symm x y

/-! ### The chains -/

/-- The probe of a side as a Frobenius algebra of the words over the alphabet. -/
def wordChain (b : Pk) : FrobeniusAlgebra (AWords.dagger d (lobj X)) where
  obj := FreeMonoidalCategory.of (Sum.inr (Sum.inl b))
  mul := InducedCategory.homMk (S b).probe.mul
  unit := InducedCategory.homMk (S b).probe.unit
  mul_assoc := by ext; exact (S b).probe.mul_assoc
  unit_mul := by ext; exact (S b).probe.unit_mul
  mul_unit := by ext; exact (S b).probe.mul_unit
  special := by ext; exact (S b).probe.special
  frobenius := by ext; exact (S b).probe.frobenius

/-- **The chain of a detector** (Section 44): the probe of its side, a Frobenius algebra of the
ambient. -/
def liftChain (x : Ξ) : FrobeniusAlgebra (aAmbientDagger d (lobj X)) :=
  Envelope.embedFrobenius (wordChain X (side x))

/-- **The product of every chain is natural** (Section 44 and Lemma 15.16): the product of every chain is
natural for every detector (Lemma 15.16 with the unit anchor). -/
theorem liftChain_mul_natural (p x : Ξ) :
    (liftDetector real ru X hru fix hut law x).Natural (liftChain X p).mul := by
  refine aDetector_natural_of_entries _ _ (fun i j => ?_)
  exact (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inr (Sum.inl (side p)))) (.of (Sum.inr (Sum.inl (side p))))) (V := .of (Sum.inr (Sum.inl (side p))))
    (S (side p)).probe.mul (unit_tensor_mul (S (side p)).probe)
    (DetectorFamily.realize_actual (side_mul_actual _)) x

/-- **The unit of every chain is natural** (Section 44 and Lemma 15.16): the unit of every chain is natural
for every detector. -/
theorem liftChain_unit_natural (p x : Ξ) :
    (liftDetector real ru X hru fix hut law x).Natural (liftChain X p).unit := by
  refine aDetector_natural_of_entries _ _ (fun i j => ?_)
  exact (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .unit) (V := .of (Sum.inr (Sum.inl (side p))))
    (S (side p)).probe.unit (Category.id_comp _)
    (DetectorFamily.realize_actual (side_unit_actual _)) x

end SymPlGH.Evaluation.Odd.Detectors.Alpha
