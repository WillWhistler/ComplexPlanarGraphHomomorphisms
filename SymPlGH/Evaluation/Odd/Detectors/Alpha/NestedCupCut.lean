module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Chains.JointCorner
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Chains.ChainCoreUnit

/-!
# The nested cup of the wires cut by a closed arrow (Section 15)

Lemma 15.16 (the unit goes, up to the fixed normalisation, to the coevaluation `K → M_bᵛ M_b`
with the unit of `M_b M_bᵛ` inserted in the middle; every full chain passes this unit literally, by the genuine
mates and the positions of Section 15, which permit every cut `b`).

On a chain datum `D`:

* `ChainData.cutPair b`: the cut of the two letters `W` of the word `Wᵛ W Wᵛ W` by the closed arrow `b`;
* `nestedCup_eq_cut`: the nested cup cut by `b` is the uncut nested cup followed by `cutPair b`;
* `cutPair_idem`, `cutPair_actual`: the cut by an idempotent is idempotent, by an actual arrow actual;
* `nestedCup_one_transparent`: the uncut nested cup is passed literally by every probe with genuine mates, and by
  every total-zero lift of it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

section Generic

variable {P A E : C}

/-- A map `s` intertwined with `c` through `r` passes through the conjugated tensor square. -/
theorem conj_tensor_mid (e : E ≅ A ⊗ A) (r : P ⟶ A) (s : P ⟶ P) (c : A ⟶ A) (h : s ≫ r = r ≫ c) :
    (s ⊗ₘ s) ≫ (r ⊗ₘ r) ≫ e.inv = ((r ⊗ₘ r) ≫ e.inv) ≫ (e.hom ≫ (c ⊗ₘ c) ≫ e.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]

/-- Conjugating a tensor square of an idempotent gives an idempotent. -/
theorem conj_tensor_idem (e : E ≅ A ⊗ A) {c : A ⟶ A} (hc : c ≫ c = c) :
    (e.hom ≫ (c ⊗ₘ c) ≫ e.inv) ≫ (e.hom ≫ (c ⊗ₘ c) ≫ e.inv) = e.hom ≫ (c ⊗ₘ c) ≫ e.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (c ⊗ₘ c), tensorHom_comp_tensorHom, hc]

/-- Conjugating a tensor square of an actual map by an actual isomorphism is actual. -/
theorem conj_tensor_actual (e : E ≅ A ⊗ A) (he : e.hom ∈ act.actual) (he' : e.inv ∈ act.actual) {c : A ⟶ A}
    (hc : c ∈ act.actual) : e.hom ≫ (c ⊗ₘ c) ≫ e.inv ∈ act.actual := by
  refine act.comp_mem he (act.comp_mem ?_ he')
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hc) (act.whiskerLeft_mem _ hc)

end Generic

/-- The cut of the letter `W` of the word `Wᵛ W` by a closed arrow. -/
def cutW (b : 𝟙_ C ⟶ 𝟙_ C) : D.wordObj [true, false] ⟶ D.wordObj [true, false] :=
  D.letter true ◁ unitLeft b (D.wordObj [false])

/-- **The cut of the two letters `W` of the word `Wᵛ W Wᵛ W` by a closed arrow.** -/
def cutPair (b : 𝟙_ C ⟶ 𝟙_ C) : D.wordObj [true, false, true, false] ⟶ D.wordObj [true, false, true, false] :=
  (D.appendIso [true, false] [true, false]).hom ≫ (D.cutW b ⊗ₘ D.cutW b) ≫
    (D.appendIso [true, false] [true, false]).inv

/-- Left action of the identity is the identity. -/
theorem unitLeft_one (X : C) : unitLeft (𝟙 (𝟙_ C)) X = 𝟙 X := by
  unfold unitLeft
  simp

/-- The wire cut by an idempotent scalar is idempotent. -/
theorem cutW_idem {b : 𝟙_ C ⟶ 𝟙_ C} (hb : b ≫ b = b) : D.cutW b ≫ D.cutW b = D.cutW b := by
  unfold cutW
  show (D.letter true ◁ unitLeft b (D.wordObj [false])) ≫ (D.letter true ◁ unitLeft b (D.wordObj [false])) =
    (D.letter true ◁ unitLeft b (D.wordObj [false]) : D.letter true ⊗ D.wordObj [false] ⟶ _)
  rw [← MonoidalCategory.whiskerLeft_comp, unitLeft_idem' hb]

/-- The cut by an idempotent is idempotent. -/
theorem cutPair_idem {b : 𝟙_ C ⟶ 𝟙_ C} (hb : b ≫ b = b) : D.cutPair b ≫ D.cutPair b = D.cutPair b :=
  conj_tensor_idem (D.appendIso [true, false] [true, false]) (D.cutW_idem hb)

/-- The cut by an actual arrow is actual. -/
theorem cutPair_actual {b : 𝟙_ C ⟶ 𝟙_ C} (hb : b ∈ act.actual) : D.cutPair b ∈ act.actual := by
  have hl : unitLeft b (D.wordObj [false]) ∈ act.actual :=
    act.comp_mem (ChainData.leftUnitor_inv_actual (act := act) _)
      (act.comp_mem (act.whiskerRight_mem _ hb) (act.leftUnitor_mem _))
  exact conj_tensor_actual (act := act) (D.appendIso [true, false] [true, false]) (D.appendIso_hom_actual _ _)
    (D.appendIso_inv_actual _ _) (act.whiskerLeft_mem (D.letter true) hl)

/-- The uncut nested cup is the nested cup of the cup and the adjoint cap, read in the word `Wᵛ W Wᵛ W`. -/
theorem nestedCup_one_eq : D.nestedCup (𝟙 _) = nestCup D.cup (d.adjoint D.cap) ≫ D.pairWords := by
  unfold nestedCup
  rw [unitLeft_one, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.comp_id]

/-- **The nested cup cut by `b` is the uncut nested cup followed by the cut of its letters `W`.** -/
theorem nestedCup_eq_cut (b : 𝟙_ C ⟶ 𝟙_ C) : D.nestedCup b = D.nestedCup (𝟙 _) ≫ D.cutPair b := by
  have hc := CornerCross.nestCup_comp D.cup (d.adjoint D.cap) (𝟙 D.Wd) (unitLeft b D.W) (unitLeft b D.W) (𝟙 D.Wd)
  simp only [id_tensorHom, tensorHom_id] at hc
  have hr : (D.Wd ◁ unitLeft b D.W) ≫ (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) =
      (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) ≫ D.cutW b := by
    unfold cutW
    show D.Wd ◁ unitLeft b D.W ≫ D.Wd ◁ (ρ_ D.W).inv = D.Wd ◁ (ρ_ D.W).inv ≫ D.Wd ◁ unitLeft b (D.W ⊗ 𝟙_ C)
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, unitLeft_natural b (ρ_ D.W).inv]
  have mid := conj_tensor_mid (D.appendIso [true, false] [true, false])
    (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) _ _ hr
  have h1 := D.nestedCup_one_eq
  rw [h1]
  unfold nestedCup cutPair
  unfold pairWords at mid ⊢
  rw [← hc, Category.assoc]
  refine (congrArg (fun t => nestCup D.cup (d.adjoint D.cap) ≫ t) mid).trans ?_
  exact (Category.assoc _ _ _).symm

variable {D}

/-- **The uncut nested cup is passed literally by every probe with genuine mates** (Section 15). -/
theorem nestedCup_one_transparent (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) :
    (D.probeWordPassage s [true, false, true, false]).Transparent (D.nestedCup (𝟙 _)) :=
  nestedCup_transparent s hmate (ChainCore.unitCommutes_id _)

/-- **The uncut nested cup is passed literally by every total-zero lift of a probe with genuine mates.** -/
theorem nestedCup_one_lift_transparent {s : D.ProbeSide} (hmate : CupPasses D.cup s.toW s.toWd)
    (X : TotalZeroLift s) : (X.wordPassage [true, false, true, false]).Transparent (D.nestedCup (𝟙 _)) :=
  X.lift_transparent (nestedCup_one_transparent s hmate)

end SymPlGH.Evaluation.Odd.Chains.ChainData
