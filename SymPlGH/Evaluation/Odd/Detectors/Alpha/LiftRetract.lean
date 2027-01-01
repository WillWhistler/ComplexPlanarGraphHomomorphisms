module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm

/-!
# The crossings of the lifts along split inclusions of lifts (Section 15)

Lemma 15.16 (the total-zero lifts of both chains, with their tensor products, units, duals,
the structural arrows made natural by the anchor rule (products, coproducts, units, counits and crossings), their
adjoints and the induced crossings, generate a symmetric C*-tensor category: `c_(Y,X) c_(X,Y) = 1`
for any two of its objects;
linear combinations, direct sums and the splitting of intertwining projections keep these properties), and
Lemma 15.16 (the anchor rule, with the unit anchor).

For a family of lifts `X` with the laws of the lift detectors:

* `unitIns`: the unit of the probe inserted on the first letter of a power, `λ⁻¹ ≫ (η ▷ Pⁿ) : Pⁿ ⟶ Pⁿ⁺¹`, with
  `unitIns_actual`, `unitPow_unitIns` (it carries the tensor of units of `Pⁿ` to that of `Pⁿ⁺¹`), `unitIns_retract`
  (a left inverse of the unit gives a left inverse) and `unitIns_tensor` (it commutes with `E ⊗ V` when `E` fixes the
  unit of the probe);
* `TotalZeroLift.incl_objNatural`, `TotalZeroLift.inclAdj_objNatural`, `unitIns_objNatural`: **the inclusion of a lift
  into its power, its adjoint and the inserted unit intertwine the passages through every word** (the projection of
  the lift passes the cables of the power; the unit flip of the probe through every word); `TotalZeroLift.inclAdj`
  (the adjoint inclusion, for the dagger of the chain data) with `TotalZeroLift.inclAdj_actual`, and
  `TotalZeroLift.incl_comp_proj` (the inclusion is fixed by the projection);
* `retractIncl`, `retractProj`, `unitIns_proj`, `unitIns_split`: **a range of `P¹` lying, after the inserted unit,
  under a projection `ιZᵛ ιZ` of `P ⊗ P¹` splits off**: the inclusion `ι ≫ (η ▷ P¹) ≫ ιZᵛ` has the left inverse
  `ιZ ≫ (r ▷ P¹) ≫ λ ≫ ιᵛ` through a retraction `r` of the unit;
* `compress_objNatural`, `whisker_natural_three`: naturality passes to compressions to a range and along three maps;
* `liftCross_left_natural`: a map of lifts intertwining their passages through every word intertwines their crossings
  through every realized lift;
* `liftWord_natural_of_state`, `liftLetters_map`, `liftCross_right_natural_three`: **(Lemma 15.16)
  with the unit anchor**:
  a map of words over the alphabet carrying the product state to the product state, actual, is natural for the
  passages of every lift; for a composite of three such maps from one lift letter to another, the crossing of every
  lift through the first lift is carried to its crossing through the second;
* `liftCross_symm_of_retract`: **the symmetry of the crossings passes along split monomorphisms natural in both
  arguments**: if `u : X ⟶ Z` and `u' : X' ⟶ Z'` have left inverses and intertwine the crossings, then
  `c_(Z',Z) c_(Z,Z') = 1` gives `c_(X',X) c_(X,X') = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-! ### The inserted unit and the inclusions of the lifts -/

section Pieces

variable {D : ChainData d act}

/-- **The unit of the probe inserted on the first letter of a power**: `λ⁻¹ ≫ (η ▷ Pⁿ) : Pⁿ ⟶ P ⊗ Pⁿ = Pⁿ⁺¹`. -/
abbrev unitIns (s : D.ProbeSide) (n : ℕ) : s.power n ⟶ s.probe.obj ⊗ s.power n :=
  (λ_ (s.power n)).inv ≫ (s.probe.unit ▷ s.power n)

/-- The unit insertion into a power of the probe is actual. -/
theorem unitIns_actual (s : D.ProbeSide) (n : ℕ) (hu : s.probe.unit ∈ act.actual) : unitIns s n ∈ act.actual :=
  act.comp_mem (ChainData.leftUnitor_inv_actual (act := act) _) (act.whiskerRight_mem _ hu)

/-- The inserted unit carries the tensor of units of `Pⁿ` to that of `Pⁿ⁺¹`. -/
theorem unitPow_unitIns (s : D.ProbeSide) (n : ℕ) :
    s.unitPow n ≫ unitIns s n = (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n) := by
  change s.unitPow n ≫ (λ_ (s.power n)).inv ≫ (s.probe.unit ▷ s.power n) =
    (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n)
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← MonoidalCategory.tensorHom_def']

/-- A left inverse of the unit of the probe gives a left inverse of the inserted unit. -/
theorem unitIns_retract (s : D.ProbeSide) (n : ℕ) {r : s.probe.obj ⟶ 𝟙_ C} (hr : s.probe.unit ≫ r = 𝟙 _) :
    unitIns s n ≫ (r ▷ s.power n) ≫ (λ_ (s.power n)).hom = 𝟙 _ := by
  change ((λ_ (s.power n)).inv ≫ (s.probe.unit ▷ s.power n)) ≫ (r ▷ s.power n) ≫ (λ_ (s.power n)).hom = 𝟙 _
  rw [Category.assoc, ← comp_whiskerRight_assoc, hr, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- **The inserted unit followed by `E ⊗ V` is `V` followed by the inserted unit** when `E` fixes the unit of the
probe. -/
theorem unitIns_tensor (s : D.ProbeSide) (n : ℕ) {E : s.probe.obj ⟶ s.probe.obj}
    (hE : s.probe.unit ≫ E = s.probe.unit) (V : s.power n ⟶ s.power n) :
    unitIns s n ≫ (E ⊗ₘ V) = V ≫ unitIns s n := by
  change ((λ_ (s.power n)).inv ≫ (s.probe.unit ▷ s.power n)) ≫ (E ⊗ₘ V) =
    V ≫ (λ_ (s.power n)).inv ≫ (s.probe.unit ▷ s.power n)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hE, ← whisker_exchange,
    ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

/-- **The inclusion of a lift into its power intertwines the passages through every word** (the projection of the lift
passes the cables of the power, `proj_comm_powerCable`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.incl_objNatural {s : D.ProbeSide}
    (Y : TotalZeroLift s) (T : List Bool) :
    ObjNatural (Y.wordPassage T) (TotalZeroLift.powerCable s Y.n T) Y.incl := by
  unfold ObjNatural
  rw [Y.liftWord_map T]
  have hc := Y.proj_comm_powerCable T
  have hi : Y.incl ≫ Y.proj = Y.incl := by
    unfold TotalZeroLift.proj
    rw [← Category.assoc, Y.incl_iso, Category.id_comp]
  calc (Y.incl ▷ D.wordObj T) ≫ (TotalZeroLift.powerCable s Y.n T).map
      = ((Y.incl ≫ Y.proj) ▷ D.wordObj T) ≫ (TotalZeroLift.powerCable s Y.n T).map := by rw [hi]
    _ = (Y.incl ▷ D.wordObj T) ≫ (TotalZeroLift.powerCable s Y.n T).map ≫ (D.wordObj T ◁ Y.proj) := by
        rw [comp_whiskerRight, Category.assoc, hc]
    _ = _ := by
        unfold TotalZeroLift.proj
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The adjoint of the inclusion of a lift intertwines the passages through every word. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.inclAdj_objNatural {s : D.ProbeSide}
    (Y : TotalZeroLift s) (T : List Bool) :
    ObjNatural (TotalZeroLift.powerCable s Y.n T) (Y.wordPassage T) (d.adjoint Y.incl) :=
  (Y.incl_objNatural T).adjoint

/-- **The inserted unit intertwines the passages of `Pⁿ` and `Pⁿ⁺¹` through every word** (the unit flip of the probe
through the word, Section 15). -/
theorem unitIns_objNatural (s : D.ProbeSide) (hs : SideLaws s) (n : ℕ) (T : List Bool) :
    ObjNatural (TotalZeroLift.powerCable s n T) (TotalZeroLift.powerCable s (n + 1) T) (unitIns s n) :=
  ((ObjNatural.leftUnitor_inv (TotalZeroLift.powerCable s n T)).comp
    (ObjNatural.whiskerRight (TotalZeroLift.powerCable s n T)
      ((unitFlip_iff s.probe _).mp (word_unit hs T)))).congr rfl (TotalZeroLift.powerCable_succ_map s n T).symm

/-- The inclusion of a lift is fixed by its projection. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.incl_comp_proj {s : D.ProbeSide}
    (Y : TotalZeroLift s) : Y.incl ≫ Y.proj = Y.incl := by
  unfold TotalZeroLift.proj
  rw [← Category.assoc, Y.incl_iso, Category.id_comp]

/-- **After the inserted unit, a range lies under a projection of `P²` fixing `E ⊗ V`** when `E` fixes the unit of
the probe and `V` fixes the range: `ι (η ⊗ 1) Z = ι (η ⊗ 1)`. -/
theorem unitIns_proj (s : D.ProbeSide) {R : C} (ι : R ⟶ s.power 1) {E : s.probe.obj ⟶ s.probe.obj}
    {V : s.power 1 ⟶ s.power 1} {Zp : s.probe.obj ⊗ s.power 1 ⟶ s.probe.obj ⊗ s.power 1}
    (hE : s.probe.unit ≫ E = s.probe.unit) (hV : ι ≫ V = ι) (hT : (E ⊗ₘ V) ≫ Zp = E ⊗ₘ V) :
    ι ≫ unitIns s 1 ≫ Zp = ι ≫ unitIns s 1 := by
  have e4 : ι ≫ unitIns s 1 ≫ (E ⊗ₘ V) = ι ≫ unitIns s 1 := by
    rw [unitIns_tensor s 1 hE, ← Category.assoc, hV]
  calc ι ≫ unitIns s 1 ≫ Zp = (ι ≫ unitIns s 1) ≫ Zp := (Category.assoc _ _ _).symm
    _ = (ι ≫ unitIns s 1 ≫ (E ⊗ₘ V)) ≫ Zp := by rw [e4]
    _ = ι ≫ unitIns s 1 ≫ ((E ⊗ₘ V) ≫ Zp) := by simp only [Category.assoc]
    _ = ι ≫ unitIns s 1 ≫ (E ⊗ₘ V) := by rw [hT]
    _ = ι ≫ unitIns s 1 := e4

/-- The adjoint of the inclusion of a lift, for the dagger of the chain data. -/
abbrev _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.inclAdj {s : D.ProbeSide} (Y : TotalZeroLift s) :
    s.power Y.n ⟶ Y.range :=
  d.adjoint Y.incl

/-- The adjoint inclusion of a total-zero lift is actual. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.inclAdj_actual {s : D.ProbeSide}
    (Y : TotalZeroLift s) : Y.inclAdj ∈ act.actual :=
  act.adjoint_mem Y.incl_actual

/-- **The inclusion through the inserted unit** `ι ≫ (η ▷ P¹) ≫ ιZᵛ` of a range of `P¹` into a range of `P ⊗ P¹`. -/
abbrev retractIncl (s : D.ProbeSide) {R R' : C} (ι : R ⟶ s.power 1) (ιZ : R' ⟶ s.probe.obj ⊗ s.power 1) :
    R ⟶ R' :=
  ι ≫ unitIns s 1 ≫ d.adjoint ιZ

/-- **Its left inverse through a retraction `r` of the unit of the probe**: `ιZ ≫ (r ▷ P¹) ≫ λ ≫ ιᵛ`. -/
abbrev retractProj (s : D.ProbeSide) {R R' : C} (ι : R ⟶ s.power 1) (ιZ : R' ⟶ s.probe.obj ⊗ s.power 1)
    (r : s.probe.obj ⟶ 𝟙_ C) : R' ⟶ R :=
  ιZ ≫ (r ▷ s.power 1) ≫ (λ_ (s.power 1)).hom ≫ d.adjoint ι

/-- **A range lying under a projection `ιZᵛ ιZ` after the inserted unit splits off its range**: the left inverse
through a retraction of the unit. -/
theorem unitIns_split (s : D.ProbeSide) {R R' : C} (ι : R ⟶ s.power 1) (hι : ι ≫ d.adjoint ι = 𝟙 R)
    (ιZ : R' ⟶ s.probe.obj ⊗ s.power 1) {r : s.probe.obj ⟶ 𝟙_ C} (hr : s.probe.unit ≫ r = 𝟙 _)
    (hR : ι ≫ unitIns s 1 ≫ (d.adjoint ιZ ≫ ιZ) = ι ≫ unitIns s 1) :
    retractIncl s ι ιZ ≫ retractProj s ι ιZ r = 𝟙 R := by
  simp only [retractIncl, retractProj, Category.assoc]
  rw [reassoc_of% hR, reassoc_of% (unitIns_retract s 1 hr), hι]

/-- **A map of passing objects natural for two passages through one carrier is natural for their compressions to a
range** of the carrier. -/
theorem compress_objNatural {A B L Z : C} {p : Passage d A Z} {q : Passage d B Z} (u : L ⟶ Z) {g : A ⟶ B}
    (hg : ObjNatural p q g) :
    (g ▷ L) ≫ (B ◁ u) ≫ q.map ≫ (d.adjoint u ▷ B) = ((A ◁ u) ≫ p.map ≫ (d.adjoint u ▷ A)) ≫ (L ◁ g) := by
  unfold ObjNatural at hg
  rw [← whisker_exchange_assoc, reassoc_of% hg]
  simp only [Category.assoc]
  rw [whisker_exchange]

/-- Three maps each intertwining two passing maps of `Y` compose to a map intertwining the first and the last. -/
theorem whisker_natural_three {Y A₁ A₂ A₃ A₄ : C} {p₁ : Y ⊗ A₁ ⟶ A₁ ⊗ Y} {p₂ : Y ⊗ A₂ ⟶ A₂ ⊗ Y}
    {p₃ : Y ⊗ A₃ ⟶ A₃ ⊗ Y} {p₄ : Y ⊗ A₄ ⟶ A₄ ⊗ Y} (g₁ : A₁ ⟶ A₂) (g₂ : A₂ ⟶ A₃) (g₃ : A₃ ⟶ A₄)
    (n₁ : (Y ◁ g₁) ≫ p₂ = p₁ ≫ (g₁ ▷ Y)) (n₂ : (Y ◁ g₂) ≫ p₃ = p₂ ≫ (g₂ ▷ Y))
    (n₃ : (Y ◁ g₃) ≫ p₄ = p₃ ≫ (g₃ ▷ Y)) :
    (Y ◁ (g₁ ≫ g₂ ≫ g₃)) ≫ p₄ = p₁ ≫ ((g₁ ≫ g₂ ≫ g₃) ▷ Y) := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [n₃, reassoc_of% n₂, reassoc_of% n₁]

end Pieces

/-! ### The crossings of a family of lifts -/

section Family

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **A map of lifts intertwining their passages through every word intertwines their crossings through every
realized lift.** -/
theorem liftCross_left_natural {x z : Ξ} (g : (X x).range ⟶ (X z).range)
    (hg : ∀ T, ObjNatural ((X x).wordPassage T) ((X z).wordPassage T) g) (w : Ξ) :
    (g ▷ (X w).range) ≫ liftCross real X z w = liftCross real X x w ≫ ((X w).range ◁ g) :=
  compress_objNatural (lincl real X (.inr (.inr w))) (hg (lword real X (.inr (.inr w))))

/-- **The anchor rule of Lemma 15.16, with the unit anchor**: a map of words over the alphabet carrying the
product state to the product state, actual, is natural for the passages of every lift through the words
(`Realized.natural_of_state`). -/
theorem liftWord_natural_of_state (y : Ξ) {U V : FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ))}
    (g : aread (lobj X) U ⟶ aread (lobj X) V)
    (hg : (liftAlphabet real ru X hru fix).rstate U ≫ g = (liftAlphabet real ru X hru fix).rstate V)
    (ha : g ∈ act.actual) :
    ((X y).range ◁ g) ≫ (((liftFamily real ru X hru fix hut law).letters y).word V).map =
      (((liftFamily real ru X hru fix hut law).letters y).word U).map ≫ (g ▷ (X y).range) :=
  (liftAlphabet real ru X hru fix).natural_of_state ((liftFamily real ru X hru fix hut law).law y)
    ((liftFamily real ru X hru fix hut law).rule y) ((liftFamily real ru X hru fix hut law).states y) g hg
    (DetectorFamily.realize_actual ha)

include hut law in
/-- **The crossings through two lifts joined by three maps of words carrying the product state** (Lemma 15.16 with the
unit anchor at each map): for every lift `y`, the crossing of `y` through `x` is carried to its crossing through `z`. -/
theorem liftCross_right_natural_three (y : Ξ) {x z : Ξ} {U₂ U₃ : FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ))}
    (g₁ : (X x).range ⟶ aread (lobj X) U₂) (g₂ : aread (lobj X) U₂ ⟶ aread (lobj X) U₃)
    (g₃ : aread (lobj X) U₃ ⟶ (X z).range)
    (h₁ : (liftAlphabet real ru X hru fix).rstate (.of (.inr (.inr x))) ≫ g₁ =
      (liftAlphabet real ru X hru fix).rstate U₂)
    (h₂ : (liftAlphabet real ru X hru fix).rstate U₂ ≫ g₂ = (liftAlphabet real ru X hru fix).rstate U₃)
    (h₃ : (liftAlphabet real ru X hru fix).rstate U₃ ≫ g₃ =
      (liftAlphabet real ru X hru fix).rstate (.of (.inr (.inr z))))
    (a₁ : g₁ ∈ act.actual) (a₂ : g₂ ∈ act.actual) (a₃ : g₃ ∈ act.actual) :
    ((X y).range ◁ (g₁ ≫ g₂ ≫ g₃)) ≫ liftCross real X y z =
      liftCross real X y x ≫ ((g₁ ≫ g₂ ≫ g₃) ▷ (X y).range) := by
  have n₁ := liftWord_natural_of_state real ru X hru fix hut law y (U := .of (.inr (.inr x))) g₁ h₁ a₁
  have n₂ := liftWord_natural_of_state real ru X hru fix hut law y g₂ h₂ a₂
  have n₃ := liftWord_natural_of_state real ru X hru fix hut law y (V := .of (.inr (.inr z))) g₃ h₃ a₃
  change ((X y).range ◁ g₁) ≫ (((liftFamily real ru X hru fix hut law).letters y).word U₂).map =
    liftCross real X y x ≫ (g₁ ▷ (X y).range) at n₁
  change ((X y).range ◁ g₃) ≫ liftCross real X y z =
    (((liftFamily real ru X hru fix hut law).letters y).word U₃).map ≫ (g₃ ▷ (X y).range) at n₃
  exact whisker_natural_three g₁ g₂ g₃ n₁ n₂ n₃

/-- **The symmetry of the crossings passes along split monomorphisms natural in both arguments** (Lemma 15.16: the
splitting of intertwining projections keeps the symmetry): for `u: X ⟶ Z`, `u' : X' ⟶ Z'` with left inverses, natural
for the crossings of `Z`, `Z'` through `X'`, `X` in the second argument and for the crossings through `X'`, `X` in the
first, `c_(Z',Z) c_(Z,Z') = 1` gives `c_(X',X) c_(X,X') = 1`. -/
theorem liftCross_symm_of_retract {x x' z z' : Ξ} (u : (X x).range ⟶ (X z).range) (v : (X z).range ⟶ (X x).range)
    (u' : (X x').range ⟶ (X z').range) (v' : (X z').range ⟶ (X x').range) (huv : u ≫ v = 𝟙 _)
    (huv' : u' ≫ v' = 𝟙 _)
    (r₁ : ((X z).range ◁ u') ≫ liftCross real X z z' = liftCross real X z x' ≫ (u' ▷ (X z).range))
    (r₂ : ((X z').range ◁ u) ≫ liftCross real X z' z = liftCross real X z' x ≫ (u ▷ (X z').range))
    (l₁ : (u ▷ (X x').range) ≫ liftCross real X z x' = liftCross real X x x' ≫ ((X x').range ◁ u))
    (l₂ : (u' ▷ (X x).range) ≫ liftCross real X z' x = liftCross real X x' x ≫ ((X x).range ◁ u'))
    (h : liftCross real X z z' ≫ liftCross real X z' z = 𝟙 _) :
    liftCross real X x x' ≫ liftCross real X x' x = 𝟙 _ := by
  have e₁ : (u ⊗ₘ u') ≫ liftCross real X z z' = liftCross real X x x' ≫ (u' ⊗ₘ u) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, r₁, ← Category.assoc, l₁, Category.assoc,
      MonoidalCategory.tensorHom_def']
  have e₂ : (u' ⊗ₘ u) ≫ liftCross real X z' z = liftCross real X x' x ≫ (u ⊗ₘ u') := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, r₂, ← Category.assoc, l₂, Category.assoc,
      MonoidalCategory.tensorHom_def']
  have e₃ : (liftCross real X x x' ≫ liftCross real X x' x) ≫ (u ⊗ₘ u') = u ⊗ₘ u' := by
    rw [Category.assoc, ← e₂, ← Category.assoc, ← e₁, Category.assoc, h, Category.comp_id]
  calc liftCross real X x x' ≫ liftCross real X x' x
      = (liftCross real X x x' ≫ liftCross real X x' x) ≫ ((u ⊗ₘ u') ≫ (v ⊗ₘ v')) := by
        rw [tensorHom_comp_tensorHom, huv, huv', id_tensorHom_id, Category.comp_id]
    _ = 𝟙 _ := by
        rw [← Category.assoc, e₃, tensorHom_comp_tensorHom, huv, huv', id_tensorHom_id]

end Family

end SymPlGH.Evaluation.Odd.Detectors.Alpha
