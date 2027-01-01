module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireCharts
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

/-!
# The realized units of the probes: the nested cup of the wires (Section 15)

Lemma 15.16 (the unit goes, up to the fixed normalisation, to the coevaluation
`K → M_bᵛ M_b` with the unit of `M_b M_bᵛ` inserted in the middle, of positive scalar squared norm on `K`; every
full chain passes this unit literally, by the genuine mates and the positions of Section 15, which permit every cut
`b`).

On a chain datum `D`:

* `relates_unitLeft`: an endomorphism of the unit commuting with an object is natural for every passage of
  the object;
* `cap_transparent_of_mate`: a probe whose passages through `W` and `Wᵛ` are genuine mates passes the adjoint cap of
  `W Wᵛ` literally (the dual unit through the counit);
* `ChainData.nestedCup`: **the nested cup of the wires**, the nested cup (`nestCup`) of the cup of `Wᵛ W` and the
  adjoint cap of `W Wᵛ`, each cut by `b` on its letter `W`, read as a state of the word `Wᵛ W Wᵛ W` (`pairWords`);
  `nestedCup_transparent`: it is passed literally by every probe with genuine mates commuting with `b`, since the
  nested cup of two cups passed literally is passed literally (`nestCup_natural`);
* `ChainData.UnitRealization`: **a realization of a probe whose unit is a nonzero multiple of a nested cup of nonzero
  scalar norm**; from it the unit passed literally by the word passages of the probes (`unit_transparent`, the
  hypothesis `hut` of the lift detectors, for a lawful family with the cuts at positions: `hut_of_atPosition`) and a
  left inverse of the unit (`retract`, `unit_retract`: the hypotheses `ru`, `hru`).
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
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **An endomorphism of the unit commuting with an object is natural for every passage of the object.** -/
theorem relates_unitLeft {X Z : C} (p : Passage d X Z) {b : 𝟙_ C ⟶ 𝟙_ C} (hb : UnitCommutes b X) :
    p.Relates p (unitLeft b Z) := by
  unfold Passage.Relates
  rw [← MoritaWire.unitRight_whisker, ← unitLeft_eq_unitRight hb, unitLeft_whiskerRight, unitLeft_natural,
    ← unitLeft_whiskerRight]

variable {D : ChainData d act}

/-- **A probe with genuine mates passes the adjoint cap literally**, through the word `W Wᵛ` (Lemma 15.16: the dual
units through the counits). -/
theorem cap_transparent_of_mate (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) :
    ((s.letterPassage false).cable (s.letterPassage true)).Transparent (d.adjoint D.cap) := by
  have zig : D.W ◁ D.cup ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W = (ρ_ D.W).hom ≫ (λ_ D.W).inv := by
    have h := D.snake_W
    calc D.W ◁ D.cup ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W
        = (ρ_ D.W).hom ≫ ((ρ_ D.W).inv ≫ D.W ◁ D.cup ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom) ≫
            (λ_ D.W).inv := by simp
      _ = _ := by rw [h, Category.id_comp]
  have zag : D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ D.cap = (λ_ D.Wd).hom ≫ (ρ_ D.Wd).inv := by
    have h := D.snake_Wd
    calc D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ D.cap
        = (λ_ D.Wd).hom ≫ ((λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ D.cap ≫
            (ρ_ D.Wd).hom) ≫ (ρ_ D.Wd).inv := by simp
      _ = _ := by rw [h, Category.id_comp]
  have hc : PassNatural (Passage.throughUnit s.probe.obj) (s.toWd.cable s.toW) D.cup :=
    (transparent_iff_passNatural _ _).1 ((cupPasses_iff _ _ _).1 hmate)
  exact (transparent_iff_passNatural _ _).2 (PassNatural.adjoint (cap_natural_of_cup D.cup D.cap zig zag s.toW
    s.toWd hc))

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The word `Wᵛ W Wᵛ W` read from the product of two words `Wᵛ W`. -/
def pairWords : (D.Wd ⊗ D.W) ⊗ (D.Wd ⊗ D.W) ⟶ D.wordObj [true, false, true, false] :=
  ((D.Wd ◁ (ρ_ D.W).inv) ⊗ₘ (D.Wd ◁ (ρ_ D.W).inv)) ≫ (D.appendIso [true, false] [true, false]).inv

/-- **The nested cup of the wires** (Section 15): the nested cup of the cup of `Wᵛ W` and the adjoint cap of `W Wᵛ`,
each cut by `b` on its letter `W`, as a state of the word `Wᵛ W Wᵛ W`. -/
def nestedCup (b : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ D.wordObj [true, false, true, false] :=
  nestCup (D.cup ≫ (D.Wd ◁ unitLeft b D.W)) (d.adjoint D.cap ≫ (unitLeft b D.W ▷ D.Wd)) ≫ D.pairWords

variable {D}

/-- **The nested cup is passed literally by every probe with genuine mates commuting with the cut** (Lemma 15.16,
by the genuine mates and the positions of Section 15, which permit every cut `b`). -/
theorem nestedCup_transparent (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) {b : 𝟙_ C ⟶ 𝟙_ C}
    (hb : UnitCommutes b s.probe.obj) :
    (D.probeWordPassage s [true, false, true, false]).Transparent (D.nestedCup b) := by
  have hcut : s.toW.Relates s.toW (unitLeft b D.W) := relates_unitLeft s.toW hb
  have hcup : (s.toWd.cable s.toW).Transparent D.cup := (cupPasses_iff _ _ _).1 hmate
  have hcap : (s.toW.cable s.toWd).Transparent (d.adjoint D.cap) := cap_transparent_of_mate s hmate
  have ha := (Passage.relates_cable_right s.toWd hcut).transparent hcup
  have hc := (Passage.relates_cable_left s.toWd hcut).transparent hcap
  have hn := nestCup_natural _ _ ((transparent_iff_passNatural _ _).1 ha) ((transparent_iff_passNatural _ _).1 hc)
  have rw2 : (s.toWd.cable s.toW).Relates (D.probeWordPassage s [true, false]) (D.Wd ◁ (ρ_ D.W).inv) :=
    Passage.relates_cable_right s.toWd (relates_unit_right s.toW)
  have rw4 := (Passage.relates_cable rw2 rw2).comp
    (Passage.Relates.inv (D.relates_append s.letterPassage [true, false] [true, false]))
  exact rw4.transparent ((transparent_iff_passNatural _ _).2 hn)

variable (D)

/-- **A realization of a probe whose unit is a nonzero multiple of a nested cup of nonzero scalar norm**
(Section 15): an actual isometric inclusion of the probe into the word `Wᵛ W Wᵛ W` carrying its unit to `κ` times the
nested cup cut by `pos`, whose squared norm is `n` times the identity of the unit. -/
structure UnitRealization (s : D.ProbeSide) where
  incl : s.probe.obj ⟶ D.wordObj [true, false, true, false]
  incl_actual : incl ∈ act.actual
  incl_iso : incl ≫ d.adjoint incl = 𝟙 s.probe.obj
  pos : 𝟙_ C ⟶ 𝟙_ C
  κ : ℂ
  κ_ne : κ ≠ 0
  unit_eq : s.probe.unit ≫ incl = κ • D.nestedCup pos
  n : ℂ
  n_ne : n ≠ 0
  norm_eq : D.nestedCup pos ≫ d.adjoint (D.nestedCup pos) = n • 𝟙 (𝟙_ C)

namespace UnitRealization

variable {D} {s : D.ProbeSide} (U : D.UnitRealization s)

/-- The realization of the probe in the word `Wᵛ W Wᵛ W`. -/
def toReal : ProbeRealization D s := ⟨[true, false, true, false], U.incl, U.incl_actual, U.incl_iso⟩

/-- **The realized unit is passed literally by every probe with genuine mates commuting with the cut** (Lemma 15.16;
the hypothesis `hut` of the lift detectors). -/
theorem unit_transparent (t : D.ProbeSide) (hmate : CupPasses D.cup t.toW t.toWd)
    (hb : UnitCommutes U.pos t.probe.obj) :
    (D.probeWordPassage t U.toReal.word).Transparent (s.probe.unit ≫ U.toReal.incl) := by
  change (D.probeWordPassage t [true, false, true, false]).Transparent (s.probe.unit ≫ U.incl)
  rw [U.unit_eq]
  exact Passage.transparent_smul _ (nestedCup_transparent t hmate hb)

/-- **The left inverse of the unit of a realized probe**: the adjoint of the nested cup through the realization,
normalized. -/
def retract : s.probe.obj ⟶ 𝟙_ C := (U.κ * U.n)⁻¹ • (U.incl ≫ d.adjoint (D.nestedCup U.pos))

/-- The unit of the probe followed by the retraction of the nested cup is the identity. -/
theorem unit_retract : s.probe.unit ≫ U.retract = 𝟙 (𝟙_ C) := by
  unfold retract
  rw [Linear.comp_smul, ← Category.assoc, U.unit_eq, Linear.smul_comp, U.norm_eq, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero U.κ_ne U.n_ne), one_smul]

/-- The cut of a realized unit is a position of `D`. -/
def AtPosition : Prop := (∃ i, U.pos = D.zL i) ∨ ∃ j, U.pos = D.zR j

/-- **The realized units of a lawful family cut at positions are passed literally by the word passages of all its
probes** (Lemma 15.16; the hypothesis `hut` of the lift detectors). -/
theorem hut_of_atPosition {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
    (U : ∀ b, D.UnitRealization (S b)) (hU : ∀ b, (U b).AtPosition) (a b : Pk) :
    (D.probeWordPassage (S a) (U b).toReal.word).Transparent ((S b).probe.unit ≫ (U b).toReal.incl) := by
  refine (U b).unit_transparent (S a) (FamilyLaws.mate a) ?_
  rcases hU b with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]
    exact (FamilyLaws.positions a).1 i
  · rw [hj]
    exact (FamilyLaws.positions a).2 j

end UnitRealization

end SymPlGH.Evaluation.Odd.Chains.ChainData
