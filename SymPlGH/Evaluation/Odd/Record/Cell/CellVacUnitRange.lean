module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassLambda
public import SymPlGH.Evaluation.Odd.Chains.TurnedSideCommRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeUnitConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The range of one vacuum lift beside the unit state of the other (Lemma 15.17)

Lemma 15.17 (the passage of the vacuum through the host), Lemma 15.17 (the crossed centrality
`μ(x ⊗ β) = μ r_{B,C}^{-1}(x ⊗ β)` with `β` in one supported vacuum block `B`).

For two passages `p`, `q` of `A`, `B` through `Z` and the passage `V = tensorLeft p q` of `A ⊗ B`, and a normalized
state `u` of `B` that `q` passes literally (`(u ▷ Z) q = λ ρ⁻¹ (Z ◁ u)`):

* `passage_stateProj_natural`: `q` is natural for the projection `u^* u`;
* `tensorLeft_whiskerLeft_natural`, `tensorLeft_whiskerRight_natural`: `V` is natural for a map natural for `q`
  (resp. `p`) on its factor;
* `unitRangeL_iso`, `unitRangeL_rule`: **`w = ρ⁻¹ (A ◁ u) : A ⟶ A ⊗ B` is an isometry whose range projection commutes
  with `V^*`**, the data `iso`, `rule` of the compression `r_A` of `V^*` to `A`; `unitRangeR_iso`, `unitRangeR_rule`:
  the same for `λ⁻¹ (u ▷ B) : B ⟶ A ⊗ B` and a state of `A` that `p` passes literally.

At the cell (`RNatCell`), `V` is the passage of the vacuum letters `X_t ⊗ X_f` through the host, the cable of the
passages of the two vacuum lifts (`cellJVacCable`); the range of the lift `t` beside a normalized state of the lift `f`
passed literally, and symmetrically, are the ranges `w_t`, `w_f` of the two blocks (`cellUnitRangeT_iso`,
`cellUnitRangeT_rule`, `cellUnitRangeF_iso`, `cellUnitRangeF_rule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A passage that passes a state literally is natural for its projection** `u^* u`. -/
theorem passage_stateProj_natural {B Z : C} (q : Passage d B Z) (u : 𝟙_ C ⟶ B)
    (hq : (u ▷ Z) ≫ q.map = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ u)) :
    ((d.adjoint u ≫ u) ▷ Z) ≫ q.map = q.map ≫ (Z ◁ (d.adjoint u ≫ u)) := by
  have e := congrArg d.adjoint hq
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_leftUnitor_hom,
    adjoint_rightUnitor_inv, Category.assoc] at e
  have ha : (d.adjoint u ▷ Z) = q.map ≫ (Z ◁ d.adjoint u) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv := by
    calc (d.adjoint u ▷ Z) = (q.map ≫ d.adjoint q.map) ≫ (d.adjoint u ▷ Z) := by
          rw [q.unitary_left, Category.id_comp]
      _ = q.map ≫ (d.adjoint q.map ≫ (d.adjoint u ▷ Z)) := Category.assoc _ _ _
      _ = _ := by rw [e]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hq, ha]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The passage of a tensor product is natural for a map of its second factor natural for that factor's
passage.** -/
theorem tensorLeft_whiskerLeft_natural {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (P : B ⟶ B)
    (hP : (P ▷ Z) ≫ q.map = q.map ≫ (Z ◁ P)) :
    ((A ◁ P) ▷ Z) ≫ (Passage.tensorLeft p q).map = (Passage.tensorLeft p q).map ≫ (Z ◁ (A ◁ P)) := by
  change ((A ◁ P) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom =
    ((α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom) ≫ (Z ◁ (A ◁ P))
  rw [MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hP,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.whisker_exchange_assoc]
  simp only [Category.assoc, MonoidalCategory.associator_naturality_right]

/-- **The passage of a tensor product is natural for a map of its first factor natural for that factor's
passage.** -/
theorem tensorLeft_whiskerRight_natural {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (P : A ⟶ A)
    (hP : (P ▷ Z) ≫ p.map = p.map ≫ (Z ◁ P)) :
    ((P ▷ B) ▷ Z) ≫ (Passage.tensorLeft p q).map = (Passage.tensorLeft p q).map ≫ (Z ◁ (P ▷ B)) := by
  change ((P ▷ B) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom =
    ((α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom) ≫ (Z ◁ (P ▷ B))
  rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hP,
    MonoidalCategory.comp_whiskerRight_assoc]
  simp only [Category.assoc, MonoidalCategory.associator_naturality_middle]

/-- **The range of the first factor beside a normalized state of the second is an isometry.** -/
theorem unitRangeL_iso (A : C) {B : C} (u : 𝟙_ C ⟶ B) (hu : u ≫ d.adjoint u = 𝟙 _) :
    ((ρ_ A).inv ≫ (A ◁ u)) ≫ d.adjoint ((ρ_ A).inv ≫ (A ◁ u)) = 𝟙 A := by
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_rightUnitor_inv, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hu, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id]

/-- **The range of the second factor beside a normalized state of the first is an isometry.** -/
theorem unitRangeR_iso {A : C} (B : C) (u : 𝟙_ C ⟶ A) (hu : u ≫ d.adjoint u = 𝟙 _) :
    ((λ_ B).inv ≫ (u ▷ B)) ≫ d.adjoint ((λ_ B).inv ≫ (u ▷ B)) = 𝟙 B := by
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_leftUnitor_inv, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

/-- **The range projection of `ρ⁻¹ (A ◁ u)` commutes with the reverse of the passage of `A ⊗ B`** when the passage of
`B` passes `u` literally (the premise `rule` of the compression to `A`). -/
theorem unitRangeL_rule {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (u : 𝟙_ C ⟶ B)
    (hq : (u ▷ Z) ≫ q.map = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ u)) :
    (Z ◁ (d.adjoint ((ρ_ A).inv ≫ (A ◁ u)) ≫ ((ρ_ A).inv ≫ (A ◁ u)))) ≫
        (Passage.reverse (Passage.tensorLeft p q)).map =
      (Passage.reverse (Passage.tensorLeft p q)).map ≫
        ((d.adjoint ((ρ_ A).inv ≫ (A ◁ u)) ≫ ((ρ_ A).inv ≫ (A ◁ u))) ▷ Z) := by
  have e : d.adjoint ((ρ_ A).inv ≫ (A ◁ u)) ≫ ((ρ_ A).inv ≫ (A ◁ u)) = A ◁ (d.adjoint u ≫ u) := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_comp]
  have N := tensorLeft_whiskerLeft_natural p q _ (passage_stateProj_natural q u hq)
  rw [e]
  change (Z ◁ (A ◁ (d.adjoint u ≫ u))) ≫ d.adjoint (Passage.tensorLeft p q).map =
    d.adjoint (Passage.tensorLeft p q).map ≫ ((A ◁ (d.adjoint u ≫ u)) ▷ Z)
  generalize (Passage.tensorLeft p q).map = M at N ⊢
  have N' := congrArg d.adjoint N
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint'] at N'
  exact N'.symm

/-- **The range projection of `λ⁻¹ (u ▷ B)` commutes with the reverse of the passage of `A ⊗ B`** when the passage of
`A` passes `u` literally (the premise `rule` of the compression to `B`). -/
theorem unitRangeR_rule {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (u : 𝟙_ C ⟶ A)
    (hp : (u ▷ Z) ≫ p.map = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ u)) :
    (Z ◁ (d.adjoint ((λ_ B).inv ≫ (u ▷ B)) ≫ ((λ_ B).inv ≫ (u ▷ B)))) ≫
        (Passage.reverse (Passage.tensorLeft p q)).map =
      (Passage.reverse (Passage.tensorLeft p q)).map ≫
        ((d.adjoint ((λ_ B).inv ≫ (u ▷ B)) ≫ ((λ_ B).inv ≫ (u ▷ B))) ▷ Z) := by
  have e : d.adjoint ((λ_ B).inv ≫ (u ▷ B)) ≫ ((λ_ B).inv ≫ (u ▷ B)) = (d.adjoint u ≫ u) ▷ B := by
    simp only [adjoint_comp', adjoint_whiskerRight', adjoint_leftUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.comp_whiskerRight]
  have N := tensorLeft_whiskerRight_natural p q _ (passage_stateProj_natural p u hp)
  rw [e]
  change (Z ◁ ((d.adjoint u ≫ u) ▷ B)) ≫ d.adjoint (Passage.tensorLeft p q).map =
    d.adjoint (Passage.tensorLeft p q).map ≫ (((d.adjoint u ≫ u) ▷ B) ▷ Z)
  generalize (Passage.tensorLeft p q).map = M at N ⊢
  have N' := congrArg d.adjoint N
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint'] at N'
  exact N'.symm

/-- **A state of Gram `n • 1` divided by `√n` is normalized.** -/
theorem normState_iso {R : C} (x : 𝟙_ C ⟶ R) {n : ℕ} (hn : 0 < n) (hx : x ≫ d.adjoint x = (n : ℂ) • 𝟙 _) :
    ((((Real.sqrt n : ℝ) : ℂ)⁻¹) • x) ≫ d.adjoint ((((Real.sqrt n : ℝ) : ℂ)⁻¹) • x) = 𝟙 _ := by
  have hs := Structure.RangeFrobenius.sqrtScale_special hn
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hx, smul_smul,
    mul_comm _ (starRingEnd ℂ _), hs, one_smul]

/-- **A state read in a range through its isometry keeps its Gram** when the range projection fixes it. -/
theorem state_range_gram {R P : C} (u : 𝟙_ C ⟶ P) (I : R ⟶ P) (E : P ⟶ P) (hp : d.adjoint I ≫ I = E)
    (hE : u ≫ E = u) (k : ℂ) (hg : u ≫ d.adjoint u = k • 𝟙 _) :
    (u ≫ d.adjoint I) ≫ d.adjoint (u ≫ d.adjoint I) = k • 𝟙 _ := by
  rw [adjoint_comp', adjoint_adjoint', Category.assoc, ← Category.assoc (d.adjoint I), hp, ← Category.assoc, hE, hg]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP Notation.AY
  Notation.EvY Notation.LamY Notation.HvY Notation.EDagRY Notation.IncLY

/-- **The normalized unit state of the vacuum lift `b`** (Section 15): the unit of the probe read in the
letter of the lift, divided by the square root of its Gram `|S_b|`. -/
def cellVacUnitState (b : Bool) : 𝟙_ _ ⟶ ((LiftsY) b).range :=
  (((Real.sqrt (cellVacSupport Y.M b) : ℝ) : ℂ)⁻¹) • (((ExtCY).side b).probe.unit ≫ (EDagCY).adjoint ((IncLY) b))

/-- **The unit state of a vacuum lift is normalized.** -/
theorem cellVacUnitState_iso (b : Bool) : Y.cellVacUnitState b ≫ (EDagCY).adjoint (Y.cellVacUnitState b) = 𝟙 _ := by
  have hp := cellLastι_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b
  have hE := cellVacE_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b
  have hg := Y.probeUnit_gram b
  have core := state_range_gram _ _ _ hp hE _ hg
  exact normState_iso _ (cellVacSupport_pos Y.M b) core

open scoped Notation.CabY Notation.CoW

/-- **The range of the lift `t` beside a normalized state `u` of the lift `f` is an isometry** (Lemma 15.17). -/
theorem cellUnitRangeT_iso (u : 𝟙_ _ ⟶ ((LiftsY) false).range) (hu : u ≫ (EDagCY).adjoint u = 𝟙 _) :
    ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom ≫
        (dBY).adjoint ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom = 𝟙 _ := by
  have h := congrArg InducedCategory.Hom.hom (unitRangeL_iso (d := EDagCY) ((LiftsY) true).range u hu)
  exact h

/-- **The range of the lift `f` beside a normalized state `u` of the lift `t` is an isometry** (Lemma 15.17). -/
theorem cellUnitRangeF_iso (u : 𝟙_ _ ⟶ ((LiftsY) true).range) (hu : u ≫ (EDagCY).adjoint u = 𝟙 _) :
    ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom ≫
        (dBY).adjoint ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom = 𝟙 _ := by
  have h := congrArg InducedCategory.Hom.hom (unitRangeR_iso (d := EDagCY) ((LiftsY) false).range u hu)
  exact h

/-- **The range projection of the lift `t` beside a state of the lift `f` commutes with the reverse of the vacuum
passage** (Lemma 15.17), when the passage of the lift `f` through the host passes the state literally: the
premise `rule` of `cellVacRD` and `cellVacRDL` at `w_t = ρ⁻¹ (X_t ◁ u)`. -/
theorem cellUnitRangeT_rule (u : 𝟙_ _ ⟶ ((LiftsY) false).range)
    (hq : (u ▷ (CoW)) ≫ (CabY false).map = (λ_ (CoW)).hom ≫ (ρ_ (CoW)).inv ≫ ((CoW) ◁ u)) :
    ((RCoY) ◁ ((dBY).adjoint ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom ≫
        ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom)) ≫
        (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫
        (((dBY).adjoint ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom ≫
          ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ u)).hom) ▷ (RCoY)) := by
  have h := congrArg InducedCategory.Hom.hom (unitRangeL_rule (CabY true) (CabY false) u hq)
  exact h

/-- **The range projection of the lift `f` beside a state of the lift `t` commutes with the reverse of the vacuum
passage** (Lemma 15.17), when the passage of the lift `t` through the host passes the state literally: the
premise `rule` at `w_f = λ⁻¹ (u ▷ X_f)`. -/
theorem cellUnitRangeF_rule (u : 𝟙_ _ ⟶ ((LiftsY) true).range)
    (hp : (u ▷ (CoW)) ≫ (CabY true).map = (λ_ (CoW)).hom ≫ (ρ_ (CoW)).inv ≫ ((CoW) ◁ u)) :
    ((RCoY) ◁ ((dBY).adjoint ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom ≫
        ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom)) ≫
        (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫
        (((dBY).adjoint ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom ≫
          ((λ_ ((LiftsY) false).range).inv ≫ (u ▷ ((LiftsY) false).range)).hom) ▷ (RCoY)) := by
  have h := congrArg InducedCategory.Hom.hom (unitRangeR_rule (CabY true) (CabY false) u hp)
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
