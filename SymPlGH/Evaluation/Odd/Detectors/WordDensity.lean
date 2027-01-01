module

public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Detectors.Rules

/-!
# The density law on the words in `W`, `Wᵛ` from density neutrality (Lemma 15.16)

The proof of Lemma 15.16 for (a)–(b): bend `f^+` by the ordinary duality of `Z_T`
into an actual state `t_f` of the eligible word `Z_(T') Z_T^v`; (o) for `X` and `t_f`, unbent by the
genuine mate, gives the density law.

* `SideLaws s`: the passages of the probe through `W` and `Wᵛ` are natural for its product and
  unit, and the cup of `Wᵛ ⊗ W` passes their cable (the genuine mate); both chains satisfy them
  (`leftSide_laws`, `rightSide_laws`).
* `wordCarrier`: every word `T` in `W`, `Wᵛ` with the cabled passage of the probe is an eligible
  carrier; `wordDual T`: its duality, with the dual word read backwards and letters exchanged, the
  cup of `W` the cup of the chain data and the cup of `Wᵛ` the adjoint of the cap; the cups pass
  literally (for `Wᵛ` by `cap_natural_of_cup`, the genuine mate passing the second cup).
* `TotalZeroLift.densityLaw_of_stateNeutral`: the density law `DensityLaw` (Rules.lean) of a lift from
  Lemma 15.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- The passage through the unit is natural for every multiplication. -/
theorem throughUnit_mulNatural (A : FrobeniusAlgebra d) :
    (Passage.throughUnit (d := d) A.obj).MulNatural A := by
  unfold Passage.MulNatural Passage.throughUnit; monoidal

/-- The passage through the unit respects every unit. -/
theorem throughUnit_unitFlip (A : FrobeniusAlgebra d) :
    (Passage.throughUnit (d := d) A.obj).UnitFlip A := by
  unfold Passage.UnitFlip Passage.throughUnit; monoidal

/-- The passage through the unit is actual. -/
theorem throughUnit_actual (A : C) : (Passage.throughUnit (d := d) A).map ∈ act.actual := by
  have h := act.adjoint_mem (act.leftUnitor_mem A)
  rw [adjoint_leftUnitor_hom] at h
  exact act.comp_mem (act.rightUnitor_mem A) h

section Words

variable {D : ChainData d act}

/-- **The laws of the passages of a probe through the letters** (for Lemma 15.17): natural for the
product and the unit of the probe, and the cup of `Wᵛ ⊗ W` passing their cable (the genuine mate). -/
structure SideLaws (s : D.ProbeSide) : Prop where
  mulW : s.toW.MulNatural s.probe
  mulWd : s.toWd.MulNatural s.probe
  unitW : s.toW.UnitFlip s.probe
  unitWd : s.toWd.UnitFlip s.probe
  mate : CupPasses D.cup s.toW s.toWd

/-- The left side of a chain satisfies the side laws. -/
theorem leftSide_laws (D : ChainData d act) : SideLaws D.leftSide :=
  ⟨D.R_mul, D.Rd_mul, D.R_unit, D.Rd_unit, D.R_mate⟩

/-- The right side of a chain satisfies the side laws. -/
theorem rightSide_laws (D : ChainData d act) : SideLaws D.rightSide :=
  ⟨D.S_mul, D.Sd_mul, D.S_unit, D.Sd_unit, D.S_mate⟩

variable {s : D.ProbeSide} (hs : SideLaws s)

/-- The letter passages of a probe side are actual. -/
theorem letterPassage_actual (b : Bool) : (s.letterPassage b).map ∈ act.actual := by
  cases b
  · exact s.toW_actual
  · exact s.toWd_actual

include hs in
/-- The letter passages of a probe side are natural for the multiplication of the probe. -/
theorem letterPassage_mul (b : Bool) : (s.letterPassage b).MulNatural s.probe := by
  cases b
  · exact hs.mulW
  · exact hs.mulWd

include hs in
/-- The letter passages of a probe side respect the unit of the probe. -/
theorem letterPassage_unit (b : Bool) : (s.letterPassage b).UnitFlip s.probe := by
  cases b
  · exact hs.unitW
  · exact hs.unitWd

/-- The letter `W` or `Wᵛ` as an eligible carrier. -/
def letterCarrier (b : Bool) : EligibleCarrier s :=
  ⟨D.letter b, s.letterPassage b, letterPassage_actual b, letterPassage_mul hs b,
    letterPassage_unit hs b⟩

/-- The unit as an eligible carrier. -/
def unitCarrier (s : D.ProbeSide) : EligibleCarrier s :=
  ⟨𝟙_ C, Passage.throughUnit _, throughUnit_actual _, throughUnit_mulNatural _,
    throughUnit_unitFlip _⟩

/-- The passage of a probe side through every wire word is actual. -/
theorem word_actual : ∀ T : List Bool, (D.cablePassage s.letterPassage T).map ∈ act.actual
  | [] => throughUnit_actual _
  | b :: T => cable_actual (letterPassage_actual b) (word_actual T)

include hs in
/-- The passage of a probe side through every wire word is natural for the multiplication of the
    probe. -/
theorem word_mul : ∀ T : List Bool, (D.cablePassage s.letterPassage T).MulNatural s.probe
  | [] => throughUnit_mulNatural _
  | b :: T => cable_mulNatural _ (letterPassage_mul hs b) (word_mul T)

include hs in
/-- The passage of a probe side through every wire word respects the unit of the probe. -/
theorem word_unit : ∀ T : List Bool, (D.cablePassage s.letterPassage T).UnitFlip s.probe
  | [] => throughUnit_unitFlip _
  | b :: T => cable_unitFlip _ (letterPassage_unit hs b) (word_unit T)

/-- **A word in `W`, `Wᵛ` as an eligible carrier**, with the cabled passage of the probe. -/
def wordCarrier (T : List Bool) : EligibleCarrier s :=
  ⟨D.wordObj T, D.cablePassage s.letterPassage T, word_actual T, word_mul hs T, word_unit hs T⟩

/-- **The dual word**: the letters read backwards and exchanged. -/
def dualCarrier : List Bool → EligibleCarrier s
  | [] => unitCarrier s
  | b :: T => (dualCarrier T).cable (letterCarrier hs (!b))

/-- The cup of a letter: the cup of the chain data for `W`, the adjoint of its cap for `Wᵛ`. -/
def letterCup (D : ChainData d act) : ∀ b : Bool, 𝟙_ C ⟶ D.letter (!b) ⊗ D.letter b
  | false => D.cup
  | true => d.adjoint D.cap

/-- The cap of a letter. -/
def letterCap (D : ChainData d act) : ∀ b : Bool, D.letter b ⊗ D.letter (!b) ⟶ 𝟙_ C
  | false => D.cap
  | true => d.adjoint D.cup

/-- The cup of a word. -/
def wordCup : ∀ T : List Bool, 𝟙_ C ⟶ (dualCarrier hs T).obj ⊗ D.wordObj T
  | [] => (λ_ (𝟙_ C)).inv
  | b :: T => nestCup (wordCup T) (letterCup D b)

/-- The cap of a word. -/
def wordCap : ∀ T : List Bool, D.wordObj T ⊗ (dualCarrier hs T).obj ⟶ 𝟙_ C
  | [] => (λ_ (𝟙_ C)).hom
  | b :: T => nestCap (wordCap T) (letterCap D b)

/-- The cup of each wire letter is actual. -/
theorem letterCup_actual (b : Bool) : letterCup D b ∈ act.actual := by
  cases b
  · exact D.cup_actual
  · exact act.adjoint_mem D.cap_actual

end Words

/-- The cable of passages depends only on the passage maps. -/
theorem cable_map_congr {A Z₁ Z₂ : C} {p p' : Passage d A Z₁} {q q' : Passage d A Z₂}
    (hp : p.map = p'.map) (hq : q.map = q'.map) : (p.cable q).map = (p'.cable q').map := by
  simp only [Passage.cable, hp, hq]

/-- The power passage through the unit is the passage through the unit. -/
theorem powerThrough_unit_map {D : ChainData d act} (s : D.ProbeSide) :
    ∀ n, (s.powerThrough (Passage.throughUnit s.probe.obj) n).map =
      (Passage.throughUnit (d := d) (s.power n)).map
  | 0 => by
    change (Passage.ofUnit (d := d) (𝟙_ C)).map = (Passage.throughUnit (d := d) (𝟙_ C)).map
    simp only [Passage.ofUnit, Passage.throughUnit]; monoidal
  | n + 1 => by
    change ((Passage.throughUnit s.probe.obj).tensorLeft
      (s.powerThrough (Passage.throughUnit s.probe.obj) n)).map =
      (Passage.throughUnit (d := d) (s.probe.obj ⊗ s.power n)).map
    rw [tensorLeft_map_congr _ (powerThrough_unit_map s n)]
    simp only [Passage.tensorLeft, Passage.throughUnit]; monoidal

namespace TotalZeroLift

variable {D : ChainData d act} {s : D.ProbeSide} (X : TotalZeroLift s)

/-- A lift passes the passage through the unit. -/
theorem passes_unit : X.Passes (Passage.throughUnit s.probe.obj) := by
  unfold Passes
  rw [powerThrough_unit_map]
  simp only [Passage.throughUnit]; monoidal

/-- A lift passes the letter passages. -/
theorem passes_letter (b : Bool) : X.Passes (s.letterPassage b) := by
  unfold Passes
  rw [← powerPassage_eq_powerThrough]
  exact X.passes b

/-- A lift passes the passage of the probe through every wire word. -/
theorem passes_word : ∀ T : List Bool, X.Passes (D.cablePassage s.letterPassage T)
  | [] => X.passes_unit
  | b :: T => X.passes_cable (X.passes_letter b) (passes_word T)

/-- The passage of a lift through a letter passage is its letter passage. -/
theorem through_letter_map (b : Bool) (h : X.Passes (s.letterPassage b)) :
    (X.through (s.letterPassage b) h).map = (X.letterPassage b).map := by
  simp only [through, letterPassage, Passage.restrict, powerPassage_eq_powerThrough]

/-- The passage of a lift through a wire word is its word passage. -/
theorem through_word_map : ∀ (T : List Bool) (h : X.Passes (D.cablePassage s.letterPassage T)),
    (X.through (D.cablePassage s.letterPassage T) h).map = (X.wordPassage T).map
  | [] => fun h => by
    change (X.incl ▷ 𝟙_ C) ≫ (s.powerThrough (Passage.throughUnit s.probe.obj) X.n).map ≫
      (𝟙_ C ◁ d.adjoint X.incl) = (Passage.throughUnit (d := d) X.range).map
    rw [powerThrough_unit_map]
    simp only [Passage.throughUnit]
    calc X.incl ▷ 𝟙_ C ≫ ((ρ_ (s.power X.n)).hom ≫ (λ_ (s.power X.n)).inv) ≫ 𝟙_ C ◁ d.adjoint X.incl
        = (ρ_ X.range).hom ≫ (X.incl ≫ d.adjoint X.incl) ≫ (λ_ X.range).inv := by monoidal
      _ = _ := by rw [X.incl_iso, Category.id_comp]
  | b :: T => fun h => by
    change (X.through ((s.letterPassage b).cable (D.cablePassage s.letterPassage T)) h).map =
      ((X.letterPassage b).cable (X.wordPassage T)).map
    exact (X.through_cable_map (X.passes_letter b) (X.passes_word T) h).trans
      (cable_map_congr (X.through_letter_map b _) (through_word_map T _))

end TotalZeroLift

end SymPlGH.Evaluation.Odd.Detectors
