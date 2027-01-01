module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Detectors.LiftCoordinates
public import SymPlGH.Evaluation.Odd.Detectors.Symmetric
public import SymPlGH.Evaluation.Odd.Chains.MoritaTransport

/-!
# Passages of the powers of a probe, and inverse passages as passages of the probe (Section 15)

Lemma 15.16 (the passage of the full `P` through `Y` exists, and that of `Y` through `P` exists and is natural
for the structure of `P`; at the `p` cut both give, the second inverted, actual ordinary passages
`D ⊗ pY → pY ⊗ D`), with the lift `X` of Lemma 15.16 on a power `Pⁿ` of the probe.

* `powerThrough_one_map`: the passage of the first power `P ⊗ 𝟙` of a probe through a carrier is the passage of `P`
  through the right unitor;
* `cable_throughUnit_map`: the cable of a passage with the passage through the unit is the passage through the right
  unitor;
* `map_eq_compress_of_objNatural`, `compress_whisker`: a passage carried to another by an isometry is its
  compression; compressions on the passing and on the carrier side commute;
* `mulNatural_restrictCarrier`, `unitFlip_restrictCarrier`: the compression of a passage to a supported range keeps
  the naturality for a product and the unit flip;
* `transparent_inverse_of_objNatural`, `rel_mul_inverse`, `rel_unit_inverse`: **the inverse of a passage of `Y`
  through `P`, natural for the product of `P` and passing its unit, is a passage of `P` through `Y` natural for the
  product and the unit of `P`**, in the form of the dictionaries of `MoritaDict`, and it passes literally a state of
  `Y` that the passage carries as the unit;
* `probeCross`, `LiftVacuum.liftCross_eq`, `LiftVacuum.liftCross_adjoint`: **the crossing of the lift `x` through the
  lift `y` and the inverse of the crossing of `y` through `x` are the compressions, by the inclusion of the letter of
  `x` into its probe, of the passage of the probe through the realized `y` and of the inverse of the passage of `y`
  through the realized probe** (Lemma 15.16, with the unit anchor);
* `inverse_cable_map`, `objNatural_inverse_of_relates`: the inverse of a cabled passage is the passage, factor after
  factor, of the inverses; a map of carriers related by two passages intertwines their inverses;
* `rule_powerThrough`, `powerThrough_restrictCarrier_map`: the range projection of a carrier isometry passing a
  passage of the probe passes its powers, and the compression of the powers is the power of the compression;
* `powerCross`, `powerCross_eq`, `powerInverse`, `liftCross_eq_power`, `liftCross_adjoint_power`: **the crossing of
  the lift `x` through the lift `y` and the inverse of the crossing of `y` through `x` are the compressions, by the
  inclusion of `x` into the power `Pⁿ` of its probe, of the passage of `Pⁿ` through the realized `y` (the power of the
  passage of the probe, `powerCross_eq`) and of the power of the inverse of the passage of `y` through the realized
  probe** (Lemma 15.16, with the unit anchor, through the reading `powRead` of `Pⁿ` as its
  chain word);
* `liftSymm_of_powers`: **(Section 15) on the lifts** from the equality of these two compressions;
  `liftSymm_of_vacua`: the same from the comparison at the vacua (`LiftVacuum.liftCross_eq`,
  `LiftVacuum.liftCross_adjoint`), through `liftSymm_of_powers`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **The cable of a passage with the passage through the unit is the passage through the right unitor.** -/
theorem cable_throughUnit_map {A Z : C} (p : Passage d A Z) :
    (p.cable (Passage.throughUnit A)).map = (A ◁ (ρ_ Z).hom) ≫ p.map ≫ ((ρ_ Z).inv ▷ A) := by
  have hr : p.map ▷ 𝟙_ C = (ρ_ (A ⊗ Z)).hom ≫ p.map ≫ (ρ_ (Z ⊗ A)).inv := by
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [Passage.cable, Passage.throughUnit]
  rw [hr]
  monoidal

/-- **A passage intertwined with another by an isometry is its compression**: if `ι` carries the passage `p` of `A`
to the passage `q` of `B` (`ObjNatural`), then `p = (ι ⊗ 1) q (1 ⊗ ι^*)`. -/
theorem map_eq_compress_of_objNatural {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {ι : A ⟶ B}
    (h : ObjNatural p q ι) (iso : ι ≫ d.adjoint ι = 𝟙 A) :
    p.map = (ι ▷ Z) ≫ q.map ≫ (Z ◁ d.adjoint ι) := by
  have h' : (ι ▷ Z) ≫ q.map = p.map ≫ (Z ◁ ι) := h
  rw [← Category.assoc, h', Category.assoc, ← MonoidalCategory.whiskerLeft_comp, iso,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **Compressions on the two sides commute**: compressing a square `m` of `B` by `ι : A → B` on the passing side and
by `L : Y → Z` on the carrier side, in either order. -/
theorem compress_whisker {A B Y Z : C} (ι : A ⟶ B) (L : Y ⟶ Z) (m : B ⊗ Z ⟶ Z ⊗ B) :
    (A ◁ L) ≫ ((ι ▷ Z) ≫ m ≫ (Z ◁ d.adjoint ι)) ≫ (d.adjoint L ▷ A) =
      (ι ▷ Y) ≫ ((B ◁ L) ≫ m ≫ (d.adjoint L ▷ B)) ≫ (Y ◁ d.adjoint ι) := by
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange]

/-- **The compression of a passage to a supported range keeps the naturality for a product** (Lemma 15.16 at the
carrier: the range projection commutes with the passage). -/
theorem mulNatural_restrictCarrier (A : FrobeniusAlgebra d) {T L : C} (r : Passage d A.obj T) (u : L ⟶ T)
    (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (A.obj ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ A.obj))
    (h : r.MulNatural A) : (r.restrictCarrier u iso rule).MulNatural A := by
  have ruleT := Passage.rule_tensorLeft r r u rule rule
  have e := Passage.restrictCarrier_tensorLeft r r u iso rule rule ruleT
  have hT : (A.mul ▷ T) ≫ r.map = (r.tensorLeft r).map ≫ (T ◁ A.mul) := by
    unfold Passage.MulNatural at h
    rw [h]
    simp only [Passage.tensorLeft, Category.assoc]
  have goal : (A.mul ▷ L) ≫ (r.restrictCarrier u iso rule).map =
      ((r.restrictCarrier u iso rule).tensorLeft (r.restrictCarrier u iso rule)).map ≫ (L ◁ A.mul) := by
    rw [← e]
    simp only [Passage.restrictCarrier, Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% hT, whisker_exchange]
  unfold Passage.MulNatural
  rw [goal]
  simp only [Passage.tensorLeft, Category.assoc]

/-- **The compression of a passage to a supported range keeps the unit flip.** -/
theorem unitFlip_restrictCarrier (A : FrobeniusAlgebra d) {T L : C} (r : Passage d A.obj T) (u : L ⟶ T)
    (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (A.obj ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ A.obj))
    (h : r.UnitFlip A) : (r.restrictCarrier u iso rule).UnitFlip A := by
  unfold Passage.UnitFlip at *
  simp only [Passage.restrictCarrier]
  calc (λ_ L).inv ≫ (A.unit ▷ L) ≫ (A.obj ◁ u) ≫ r.map ≫ (d.adjoint u ▷ A.obj)
      = u ≫ ((λ_ T).inv ≫ (A.unit ▷ T) ≫ r.map) ≫ (d.adjoint u ▷ A.obj) := by
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = u ≫ ((ρ_ T).inv ≫ (T ◁ A.unit)) ≫ (d.adjoint u ▷ A.obj) := by rw [h]
    _ = (ρ_ L).inv ≫ (L ◁ A.unit) ≫ ((u ≫ d.adjoint u) ▷ A.obj) := by
        rw [MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    _ = _ := by rw [iso, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- **The inverse of a passage of `Y` through `P` passes a state of `Y` literally** when the passage carries the state
across `P` as the unit does (`ObjNatural` with the passage of the unit). -/
theorem transparent_inverse_of_objNatural {P Y : C} (c : Passage d Y P) (σ : 𝟙_ C ⟶ Y)
    (h : ObjNatural (Passage.ofUnit P) c σ) : (Passage.inverse c).Transparent σ := by
  unfold ObjNatural at h
  simp only [Passage.ofUnit] at h
  unfold Passage.Transparent
  change (ρ_ P).inv ≫ (P ◁ σ) ≫ d.adjoint c.map = (λ_ P).inv ≫ (σ ▷ P)
  calc (ρ_ P).inv ≫ (P ◁ σ) ≫ d.adjoint c.map
      = (λ_ P).inv ≫ ((σ ▷ P) ≫ c.map) ≫ d.adjoint c.map := by
        rw [h]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [Category.assoc, c.unitary_left, Category.comp_id]

/-- **The inverse of a passage natural for a product is natural for the product**, as a passage of the other object:
if the passage `c` of `Y` through `P` satisfies `(1 ⊗ μ) c = (c ⊗ c-cable) (μ ⊗ 1)`, then `c^*` satisfies the
dictionary square of `μ` (`MoritaDict.Rel`). -/
theorem rel_mul_inverse {P Y : C} (μ : P ⊗ P ⟶ P) (c : Passage d Y P)
    (h : (Y ◁ μ) ≫ c.map = (c.cable c).map ≫ (μ ▷ Y)) :
    MoritaDict.Rel (MoritaDict.tens (d.adjoint c.map) (d.adjoint c.map)) (d.adjoint c.map) μ μ := by
  have ha : d.adjoint (c.cable c).map = MoritaDict.tens (d.adjoint c.map) (d.adjoint c.map) := by
    simp only [Passage.cable, MoritaDict.tens, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight',
      LiftDagger.adjoint_associator_hom, LiftDagger.adjoint_associator_inv, Category.assoc]
  unfold MoritaDict.Rel
  rw [← ha]
  calc (μ ▷ Y) ≫ d.adjoint c.map
      = d.adjoint (c.cable c).map ≫ (c.cable c).map ≫ (μ ▷ Y) ≫ d.adjoint c.map := by
        rw [← Category.assoc (d.adjoint (c.cable c).map) (c.cable c).map, (c.cable c).unitary_right,
          Category.id_comp]
    _ = d.adjoint (c.cable c).map ≫ (Y ◁ μ) ≫ c.map ≫ d.adjoint c.map := by
        rw [← Category.assoc ((c.cable c).map), ← h, Category.assoc]
    _ = _ := by rw [c.unitary_left, Category.comp_id]

/-- **The inverse of a passage passing a state of `P` literally passes it as a unit**: if `c` passes the state `η` of
`P` literally, then `c^*` satisfies the dictionary square of the unit (`MoritaDict.Rel` at `unitDict`). -/
theorem rel_unit_inverse {P Y : C} (η : 𝟙_ C ⟶ P) (c : Passage d Y P) (h : c.Transparent η) :
    MoritaDict.Rel (MoritaDict.unitDict Y) (d.adjoint c.map) η η := by
  unfold Passage.Transparent at h
  unfold MoritaDict.Rel MoritaDict.unitDict
  have e : (λ_ Y).inv ≫ (η ▷ Y) ≫ d.adjoint c.map = (ρ_ Y).inv ≫ (Y ◁ η) := by
    calc (λ_ Y).inv ≫ (η ▷ Y) ≫ d.adjoint c.map
        = ((ρ_ Y).inv ≫ (Y ◁ η) ≫ c.map) ≫ d.adjoint c.map := by rw [h, Category.assoc]
      _ = (ρ_ Y).inv ≫ (Y ◁ η) := by rw [Category.assoc, Category.assoc, c.unitary_left, Category.comp_id]
  calc (η ▷ Y) ≫ d.adjoint c.map = (λ_ Y).hom ≫ ((λ_ Y).inv ≫ (η ▷ Y) ≫ d.adjoint c.map) := by
        rw [Iso.hom_inv_id_assoc]
    _ = _ := by rw [e, ← Category.assoc]

/-- **The inverse of a cabled passage is the passage, factor after factor, of the product of the carriers through the
passing object**, with the inverses of the two passages. -/
theorem inverse_cable_map {A Z₁ Z₂ : C} (p : Passage d A Z₁) (q : Passage d A Z₂) :
    (Passage.inverse (p.cable q)).map = ((Passage.inverse p).tensorLeft (Passage.inverse q)).map := by
  simp only [Passage.inverse, Passage.cable, Passage.tensorLeft, adjoint_comp', adjoint_whiskerLeft',
    adjoint_whiskerRight', LiftDagger.adjoint_associator_hom, LiftDagger.adjoint_associator_inv, Category.assoc]

/-- **A map of carriers related by two passages intertwines their inverses**: if `(1 ⊗ g) q = p (g ⊗ 1)`, then `g`
carries the inverse of `p` to the inverse of `q` (`ObjNatural`). -/
theorem objNatural_inverse_of_relates {X A B : C} {p : Passage d X A} {q : Passage d X B} {g : A ⟶ B}
    (h : (X ◁ g) ≫ q.map = p.map ≫ (g ▷ X)) : ObjNatural (Passage.inverse p) (Passage.inverse q) g := by
  unfold ObjNatural
  change (g ▷ X) ≫ d.adjoint q.map = d.adjoint p.map ≫ (X ◁ g)
  calc (g ▷ X) ≫ d.adjoint q.map = d.adjoint p.map ≫ (p.map ≫ (g ▷ X)) ≫ d.adjoint q.map := by
        rw [← Category.assoc, ← Category.assoc, p.unitary_right, Category.id_comp]
    _ = d.adjoint p.map ≫ ((X ◁ g) ≫ q.map) ≫ d.adjoint q.map := by rw [h]
    _ = d.adjoint p.map ≫ (X ◁ g) := by simp only [Category.assoc, q.unitary_left, Category.comp_id]

/-- **The range projection of a carrier isometry passing a passage of the probe passes its powers** (Lemma 15.16 on
`Pⁿ`). -/
theorem rule_powerThrough {D : ChainData d act} (s : D.ProbeSide) {T L : C} (c : Passage d s.probe.obj T)
    (u : L ⟶ T) (rule : (s.probe.obj ◁ (d.adjoint u ≫ u)) ≫ c.map = c.map ≫ ((d.adjoint u ≫ u) ▷ s.probe.obj)) :
    ∀ n, (s.power n ◁ (d.adjoint u ≫ u)) ≫ (s.powerThrough c n).map =
      (s.powerThrough c n).map ≫ ((d.adjoint u ≫ u) ▷ s.power n)
  | 0 => Passage.rule_ofUnit u
  | n + 1 => Passage.rule_tensorLeft c (s.powerThrough c n) u rule (rule_powerThrough s c u rule n)

/-- **The compression of the powers of a passage of the probe to a supported range is the power of the
compression** (Section 15 on `Pⁿ`). -/
theorem powerThrough_restrictCarrier_map {D : ChainData d act} (s : D.ProbeSide) {T L : C}
    (c : Passage d s.probe.obj T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (s.probe.obj ◁ (d.adjoint u ≫ u)) ≫ c.map = c.map ≫ ((d.adjoint u ≫ u) ▷ s.probe.obj)) :
    ∀ n, ((s.powerThrough c n).restrictCarrier u iso (rule_powerThrough s c u rule n)).map =
      (s.powerThrough (c.restrictCarrier u iso rule) n).map
  | 0 => Passage.ofUnit_restrictCarrier_map u iso
  | n + 1 => (Passage.restrictCarrier_tensorLeft c (s.powerThrough c n) u iso rule
      (rule_powerThrough s c u rule n) (rule_powerThrough s c u rule (n + 1))).trans
      (tensorLeft_map_congr _ (powerThrough_restrictCarrier_map s c u iso rule n))

/-! ### The crossings of the lifts as compressions of passages of the probes -/

section Vacua

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The passage of a probe through a realized lift** (Lemma 15.16, the first passage): the cabled passage of the
probe `a` through the realization word of the lift `y`, compressed by the realization of `y`. -/
def probeCross (a : Pk) (y : Ξ) : (S a).probe.obj ⊗ (X y).range ⟶ (X y).range ⊗ (S a).probe.obj :=
  ((S a).probe.obj ◁ lincl real X (.inr (.inr y))) ≫
    (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map ≫
    (d.adjoint (lincl real X (.inr (.inr y))) ▷ (S a).probe.obj)

/-- The passage of a probe through a realized lift is actual. -/
theorem probeCross_actual (a : Pk) (y : Ξ) : probeCross real X a y ∈ act.actual :=
  act.comp_mem (act.whiskerLeft_mem _ (act.comp_mem (X y).incl_actual (powIncl_actual real _ _)))
    (act.comp_mem (word_actual (D := D) (s := S a) _)
      (act.whiskerRight_mem _ (act.adjoint_mem (act.comp_mem (X y).incl_actual (powIncl_actual real _ _)))))

/-- The realization of a lift is an isometry. -/
theorem lincl_lift_iso (y : Ξ) :
    lincl real X (.inr (.inr y)) ≫ d.adjoint (lincl real X (.inr (.inr y))) = 𝟙 _ := by
  change ((X y).incl ≫ powIncl real _ _) ≫ d.adjoint ((X y).incl ≫ powIncl real _ _) = _
  rw [adjoint_comp', Category.assoc, ← Category.assoc (powIncl real _ _), powIncl_iso, Category.id_comp,
    (X y).incl_iso]
  rfl

include fix hut in
/-- **The realized state of a lift is passed literally by the word passage of every probe** (Section 15). -/
theorem lstate_lincl_transparent (a : Pk) (y : Ξ) :
    (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).Transparent
      (lstate X (.inr (.inr y)) ≫ lincl real X (.inr (.inr y))) := by
  rw [lstate_lincl real X fix]
  exact unitPow_transparent real a (side y) (hut _ _) _

include fix in
/-- The realized state of a lift vanishes only with the state. -/
theorem lstate_lincl_ne_zero (y : Ξ) (h : lstate X (.inr (.inr y)) ≠ 0) :
    lstate X (.inr (.inr y)) ≫ lincl real X (.inr (.inr y)) ≠ 0 := by
  intro h0
  apply h
  rw [← Category.comp_id (lstate X (.inr (.inr y))), ← lincl_lift_iso real X y, ← Category.assoc, h0,
    Limits.zero_comp]

include fix hru in
/-- **A lift with a vanishing state lives in a zero category**: the identity of the unit vanishes. -/
theorem unit_id_zero_of_lstate (y : Ξ) (h : lstate X (.inr (.inr y)) = 0) : 𝟙 (𝟙_ C) = 0 := by
  have e : (S (side y)).unitPow (X y).n = 0 := by
    have h' : (S (side y)).unitPow (X y).n ≫ d.adjoint (X y).incl = 0 := h
    rw [← lstate_incl X fix y, h', Limits.zero_comp]
  rw [← unitPow_ruPow ru hru (side y) (X y).n, e, Limits.zero_comp]

/-- In a category whose unit has vanishing identity, any two parallel maps agree. -/
theorem eq_of_unit_id_zero {A B : C} (f g : A ⟶ B) (h : 𝟙 (𝟙_ C) = 0) : f = g := by
  have hB : 𝟙 B = 0 := by
    have e : 𝟙 B = (λ_ B).inv ≫ (𝟙 (𝟙_ C) ▷ B) ≫ (λ_ B).hom := by
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rw [e, h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [← Category.comp_id f, ← Category.comp_id g, hB, Limits.comp_zero, Limits.comp_zero]

/-- **The passage of a probe through a realized lift as a passage**, when the range projection of the realization of
the lift passes the word passage of the probe (Lemma 15.16). -/
def probeCrossPassage (a : Pk) (y : Ξ)
    (rule : ((S a).probe.obj ◁ (d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y)))) ≫
        (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map =
      (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map ≫
        ((d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y))) ▷ (S a).probe.obj)) :
    Passage d (S a).probe.obj (X y).range :=
  (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).restrictCarrier (lincl real X (.inr (.inr y)))
    (lincl_lift_iso real X y) rule

section CrossPassage

variable (a : Pk) (y : Ξ)
  (rule : ((S a).probe.obj ◁ (d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y)))) ≫
      (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map =
    (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map ≫
      ((d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y))) ▷ (S a).probe.obj))

include fix hut in
/-- The passage of a probe through a realized lift passes the state of the lift literally. -/
theorem probeCrossPassage_transparent :
    (probeCrossPassage real X a y rule).Transparent (lstate X (.inr (.inr y))) :=
  transparent_restrictCarrier _ _ _ rule _ (lstate_lincl_transparent real X fix hut a y)

/-- The passage of a probe through a realized lift is natural for the product of the probe. -/
theorem probeCrossPassage_mulNatural : (probeCrossPassage real X a y rule).MulNatural (S a).probe :=
  mulNatural_restrictCarrier (S a).probe _ _ _ rule (word_mul (ChainData.FamilyLaws.laws (D := D) (S := S) a) _)

/-- The passage of a probe through a realized lift flips the unit of the probe. -/
theorem probeCrossPassage_unitFlip : (probeCrossPassage real X a y rule).UnitFlip (S a).probe :=
  unitFlip_restrictCarrier (S a).probe _ _ _ rule (word_unit (ChainData.FamilyLaws.laws (D := D) (S := S) a) _)

end CrossPassage

/-- **The inverse of the passage of a lift through a realized probe is natural for the product of the probe**
(Lemma 15.16 with the unit anchor of Lemma 15.16), as a passage of the probe. -/
theorem inverse_rel_mul (y : Ξ) (a : Pk) :
    MoritaDict.Rel
      (MoritaDict.tens (d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a))).map)
        (d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a))).map))
      (d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a))).map) (S a).probe.mul
      (S a).probe.mul :=
  rel_mul_inverse (S a).probe.mul ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a)))
    ((liftAlphabet real ru X hru fix).natural_of_state ((liftFamily real ru X hru fix hut law).law y)
      ((liftFamily real ru X hru fix hut law).rule y) ((liftFamily real ru X hru fix hut law).states y)
      (U := .tensor (.of (.inr (.inl a))) (.of (.inr (.inl a)))) (V := .of (.inr (.inl a)))
      (S a).probe.mul (unit_tensor_mul (S a).probe) (DetectorFamily.realize_actual (side_mul_actual _)))

/-- **The inverse of the passage of a lift through a realized probe flips the unit of the probe.** -/
theorem inverse_rel_unit (y : Ξ) (a : Pk) :
    MoritaDict.Rel (MoritaDict.unitDict (X y).range)
      (d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a))).map) (S a).probe.unit
      (S a).probe.unit :=
  rel_unit_inverse (S a).probe.unit ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a)))
    ((liftAlphabet real ru X hru fix).transparent_rstate ((liftFamily real ru X hru fix hut law).rule y)
      ((liftFamily real ru X hru fix hut law).states y) (.of (.inr (.inl a))))

namespace LiftVacuum

variable {X} {x : Ξ} (V : LiftVacuum X x)

/-- **The crossing of the lift `x` through the lift `y` is the compression of the passage of the probe of `x` through
the realized `y`** by the inclusion of the letter of `x` into its probe (Lemma 15.16 preamble: the
lift passes the words as
the restriction of the probe). -/
theorem liftCross_eq (y : Ξ) :
    liftCross real X x y =
      (V.ι ▷ (X y).range) ≫ probeCross real X (side x) y ≫ ((X y).range ◁ d.adjoint V.ι) := by
  have h := map_eq_compress_of_objNatural (V.wordNatural (lword real X (.inr (.inr y)))) V.iso
  unfold liftCross probeCross
  rw [h]
  exact compress_whisker _ _ _

/-- **The inverse of the crossing of the lift `y` through the lift `x` is the compression of the inverse of the
passage of `y` through the realized probe of `x`** (Lemma 15.16, the second passage): the strand of `y` is natural for
the inclusion of the letter of `x` into its probe (Lemma 15.16 with the unit anchor of Lemma 15.16). -/
theorem liftCross_adjoint (y : Ξ) :
    d.adjoint (liftCross real X y x) = (V.ι ▷ (X y).range) ≫
      d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl (side x)))).map ≫
      ((X y).range ◁ d.adjoint V.ι) := by
  have h := (liftAlphabet real ru X hru fix).natural_of_state ((liftFamily real ru X hru fix hut law).law y)
    ((liftFamily real ru X hru fix hut law).rule y) ((liftFamily real ru X hru fix hut law).states y)
    (U := .of (.inr (.inr x))) (V := .of (.inr (.inl (side x)))) V.ι V.state
    (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix) V.actual)
  have h' : ((X y).range ◁ V.ι) ≫ ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl (side x)))).map =
      ((liftFamily real ru X hru fix hut law).letters y (.inr (.inr x))).map ≫ (V.ι ▷ (X y).range) := h
  have e : liftCross real X y x = ((X y).range ◁ V.ι) ≫
      ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl (side x)))).map ≫
      (d.adjoint V.ι ▷ (X y).range) := by
    erw [← Category.assoc, h', Category.assoc, ← MonoidalCategory.comp_whiskerRight, V.iso,
      MonoidalCategory.id_whiskerRight, Category.comp_id]
    rfl
  rw [e]
  erw [adjoint_comp', adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint']
  exact Category.assoc _ _ _

include V in
/-- **The state of the letter of a lift passes the strand of the lift through every letter** (Lemma 15.16): it is
natural for the passage of the unit and the passage of the lift through the letter. -/
theorem objNatural_state (l : Bool ⊕ (Pk ⊕ Ξ)) :
    ObjNatural (Passage.ofUnit (lobj X l)) ((liftFamily real ru X hru fix hut law).letters x l)
      (lstate X (.inr (.inr x))) := by
  have hn := V.wordNatural (lword real X l)
  have h0 : ObjNatural (Passage.ofUnit (D.wordObj (lword real X l))) ((X x).wordPassage (lword real X l))
      ((S (side x)).probe.unit ≫ d.adjoint V.ι) :=
    ((unitFlip_iff _ _).mp (word_unit (ChainData.FamilyLaws.laws (D := D) (S := S) (side x)) _)).comp hn.adjoint
  rw [V.unit] at h0
  exact DetectorFamily.objNatural_letter_unit (liftFamily real ru X hru fix hut law) x l h0

include V in
/-- **The inverse of the passage of the lift through a realized probe passes the state of the lift literally.** -/
theorem inverse_transparent (a : Pk) :
    (Passage.inverse ((liftFamily real ru X hru fix hut law).letters x (.inr (.inl a)))).Transparent
      (lstate X (.inr (.inr x))) :=
  transparent_inverse_of_objNatural _ _ (V.objNatural_state real ru hru fix hut law (.inr (.inl a)))

end LiftVacuum

/-! ### The crossings of the lifts as compressions of passages of the powers of the probes -/

/-- **The passage of a power of a probe through a realized lift** (Lemma 15.16, the first passage, on the word `Pⁿ` of a
lift of length `n`): the passage of `Pⁿ`, factor after factor, through the realization word of the lift `y`,
compressed by the realization of `y`. -/
def powerCross (a : Pk) (n : ℕ) (y : Ξ) : (S a).power n ⊗ (X y).range ⟶ (X y).range ⊗ (S a).power n :=
  ((S a).power n ◁ lincl real X (.inr (.inr y))) ≫
    ((S a).powerThrough (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))) n).map ≫
    (d.adjoint (lincl real X (.inr (.inr y))) ▷ (S a).power n)

/-- **The passage of a power of a probe through a realized lift is the power of the passage of the probe**, when the
range projection of the realization of the lift passes the word passage of the probe (Lemma 15.16). -/
theorem powerCross_eq (a : Pk) (n : ℕ) (y : Ξ)
    (rule : ((S a).probe.obj ◁ (d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y)))) ≫
        (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map =
      (D.probeWordPassage (S a) (lword real X (.inr (.inr y)))).map ≫
        ((d.adjoint (lincl real X (.inr (.inr y))) ≫ lincl real X (.inr (.inr y))) ▷ (S a).probe.obj)) :
    powerCross real X a n y = ((S a).powerThrough (probeCrossPassage real X a y rule) n).map :=
  powerThrough_restrictCarrier_map (S a) _ _ (lincl_lift_iso real X y) rule n

/-- **The inverse of the passage of a lift through a realized power of a probe** (Lemma 15.16, the second passage,
inverted, on `Pⁿ`): the passage of `Pⁿ`, factor after factor, by the inverse of the passage of the lift `y` through
the realized probe `a`. -/
def powerInverse (y : Ξ) (a : Pk) (n : ℕ) : (S a).power n ⊗ (X y).range ⟶ (X y).range ⊗ (S a).power n :=
  ((S a).powerThrough (Passage.inverse ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a)))) n).map

/-- The inverse of the passage of a lift through the chain word of `Pⁿ` is the passage of the word, factor after
factor, by the inverse of the passage through the probe. -/
theorem wpowThrough_inverse_map {Y : C} (p : ALetters d (lobj X) Y) (a : Pk) :
    ∀ n, (wpowThrough X (Passage.inverse (p (.inr (.inl a)))) n).map =
      (Passage.inverse (p.word (powWord a n))).map
  | 0 => by
    change (λ_ _).hom ≫ (ρ_ _).inv = d.adjoint ((ρ_ _).hom ≫ (λ_ _).inv)
    simp
  | n + 1 => (tensorLeft_map_congr _ (wpowThrough_inverse_map p a n)).trans
      (inverse_cable_map (p (.inr (.inl a))) (p.word (powWord a n))).symm

/-- **The reading of the power `Pⁿ` as its chain word intertwines the inverse passages** of a lift through the probe,
factor after factor, and through the chain word. -/
theorem powerInverse_objNatural (y : Ξ) (a : Pk) (n : ℕ) :
    ObjNatural ((S a).powerThrough
        (Passage.inverse ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl a)))) n)
      (Passage.inverse (((liftFamily real ru X hru fix hut law).letters y).word (powWord a n))) (powRead X a n) :=
  (powRead_flip X _ n).congr rfl (wpowThrough_inverse_map X _ a n)

/-- **The crossing of the lift `x` through the lift `y` is the compression of the passage of the power of the probe of
`x` through the realized `y`** by the inclusion of `x` into the power (Lemma 15.16 preamble: the
lift passes the words as
the restriction of the power). -/
theorem liftCross_eq_power (x y : Ξ) :
    liftCross real X x y = ((X x).incl ▷ (X y).range) ≫ powerCross real X (side x) (X x).n y ≫
      ((X y).range ◁ d.adjoint (X x).incl) := by
  unfold liftCross powerCross
  rw [(X x).liftWord_map, powerCable_map]
  exact compress_whisker _ _ _

/-- **The inverse of the crossing of the lift `y` through the lift `x` is the compression of the inverse of the
passage of `y` through the realized power of the probe of `x`** (Lemma 15.16, the second passage): the strand of `y` is
natural for the inclusion of `x` into its chain word (Lemma 15.16 with the unit anchor of Lemma 15.16). -/
theorem liftCross_adjoint_power (x y : Ξ) :
    d.adjoint (liftCross real X y x) = ((X x).incl ▷ (X y).range) ≫
      powerInverse real ru X hru fix hut law y (side x) (X x).n ≫ ((X y).range ◁ d.adjoint (X x).incl) := by
  have hg : (liftAlphabet real ru X hru fix).rstate (.of (.inr (.inr x))) ≫ ((X x).incl ≫ powRead X (side x) (X x).n) =
      (liftAlphabet real ru X hru fix).rstate (powWord (side x) (X x).n) := by
    change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl ≫ powRead X _ _ = _
    rw [rstate_powWord real ru X hru fix, ← Category.assoc, lstate_incl X fix]
  have h := (liftAlphabet real ru X hru fix).natural_of_state ((liftFamily real ru X hru fix hut law).law y)
    ((liftFamily real ru X hru fix hut law).rule y) ((liftFamily real ru X hru fix hut law).states y)
    (U := .of (.inr (.inr x))) (V := powWord (side x) (X x).n) ((X x).incl ≫ powRead X (side x) (X x).n) hg
    (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix)
      (act.comp_mem (X x).incl_actual (powRead_actual X _ _)))
  have h3 := (objNatural_inverse_of_relates h).comp
    (powerInverse_objNatural real ru X hru fix hut law y (side x) (X x).n).adjoint
  have hR : ((X x).incl ≫ powRead X (side x) (X x).n) ≫ d.adjoint (powRead X (side x) (X x).n) = (X x).incl := by
    rw [Category.assoc, powRead_iso, Category.comp_id]
  have h4 : ObjNatural (Passage.inverse ((liftFamily real ru X hru fix hut law).letters y (.inr (.inr x))))
      ((S (side x)).powerThrough
        (Passage.inverse ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl (side x))))) (X x).n)
      (X x).incl := hR ▸ h3
  exact map_eq_compress_of_objNatural h4 (X x).incl_iso

/-- **(Section 15) on the lifts from the comparison on the powers of the probes**: if, for all lifts `x`, `y`, the
passage of the power of the probe of `x` through the realized `y` and the inverse of the passage of `y` through the
realized power of the probe of `x` have equal compressions by the inclusion of `x`, the crossings of the lifts are
symmetric. -/
theorem liftSymm_of_powers
    (h : ∀ x y, ((X x).incl ▷ (X y).range) ≫ powerCross real X (side x) (X x).n y ≫
        ((X y).range ◁ d.adjoint (X x).incl) =
      ((X x).incl ▷ (X y).range) ≫ powerInverse real ru X hru fix hut law y (side x) (X x).n ≫
        ((X y).range ◁ d.adjoint (X x).incl)) :
    LiftSymm real X :=
  liftSymm_of_agree real X
    (fun x y => (liftCross_eq_power real X x y).trans
      ((h x y).trans (liftCross_adjoint_power real ru X hru fix hut law x y).symm))
    (fun x y => ((liftFamily real ru X hru fix hut law).letters y (.inr (.inr x))).unitary_right)

/-- **(for Lemma 15.17) on the lifts from the comparison at the vacua**: if, for all lifts `x`, `y`,
the passage of the probe
of `x` through the realized `y` and the inverse of the passage of `y` through the realized probe of `x` have equal
compressions by the inclusion of the letter of `x`, the crossings of the lifts are symmetric. Both compressions are
the crossings (`LiftVacuum.liftCross_eq`, `LiftVacuum.liftCross_adjoint`), so the comparison on the powers holds. -/
theorem liftSymm_of_vacua (V : ∀ x, LiftVacuum X x)
    (h : ∀ x y, ((V x).ι ▷ (X y).range) ≫ probeCross real X (side x) y ≫ ((X y).range ◁ d.adjoint (V x).ι) =
      ((V x).ι ▷ (X y).range) ≫
        d.adjoint ((liftFamily real ru X hru fix hut law).letters y (.inr (.inl (side x)))).map ≫
        ((X y).range ◁ d.adjoint (V x).ι)) :
    LiftSymm real X :=
  liftSymm_of_powers real ru X hru fix hut law fun x y =>
    (liftCross_eq_power real X x y).symm.trans (((V x).liftCross_eq real y).trans ((h x y).trans
      (((V x).liftCross_adjoint real ru hru fix hut law y).symm.trans
        (liftCross_adjoint_power real ru X hru fix hut law x y))))

end Vacua

end SymPlGH.Evaluation.Odd.Detectors.Alpha
