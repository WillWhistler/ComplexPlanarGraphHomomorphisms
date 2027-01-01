module

public import SymPlGH.Evaluation.Odd.Chains.ChainAssembly
public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily
public import SymPlGH.Evaluation.Odd.Detectors.DetectorRules
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress

/-!
# The lifts of the single wires: places, cups and the passage of one lift through another (Section 15, Step 10)

Named steps (10g), (10h) and (10j) of the proof of Section 15, in the formalisation's terms.

The lift of a single wire at a place is the descended probe `P` of a shore (`ShoreData.probe`), a special dagger
Frobenius algebra; its passages through the two legs are the chain `R : P W ⟶ W P` (`ShoreData.chainPassage`) and its
genuine mate `P Wᵛ ⟶ Wᵛ P` (`ShoreData.matePassage`). The places are the products `z_i z'_k` of the positions of the
two sides: the positions `own` of the side of the wire and the positions `opp` of the other side. A shore of each
side at each place of the other side is supplied by `OddSupportPair.ShoreMatrices.pairFam`.

* (10g), equation (15.hostplaces): the host passage of the probe fixes the state of the right multiplication by every
  position of the other side (`singleWireLift_hostPlace`); equation (15.diag): every place acts alike on the two sides
  of the lift (`singleWireLift_place_diag`), the own positions and the other positions separately
  (`singleWireLift_own_diag`, `singleWireLift_other_diag`).
* (10h), equation (15.cuppass): the lift passes the cup of the leg by its two passages
  (`singleWireLift_cupPass`), and the cap on the two letters `Wᵛ W` with no cut between them
  (`singleWireLift_capPass`, from `capPasses_of_cupPasses`); and these passages are unitary and keep the product,
  the unit and the seed of the leg
  (`singleWireLift_legPassages`).
* (10j), equation (15.wirecross): for a family of lifts with realisations `ρ_Q` whose range projections commute with
  the passages (`FamBridge`), the passage `c_{P,Q}` of the lift `P` through the lift `Q` is the passage of `P` through
  the realisation word of `Q` compressed by `ρ_Q`; it is unitary and `R (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`
  (`wireCross_intertwines`); (W1) it carries both lifted units across (`wireCross_passes_unit`,
  `wireCross_unitFlip`); (W2) it is natural for the product of the wire that passes (`wireCross_mulNatural`) and for
  every map of the wires that passes compatibly through the realisation word (`wireCross_natural`); (W4) the passage
  through the dual leg is the mate of the passage through the leg (`wireCross_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### (10g) Every place survives; (10h) the cups of a leg -/

section Shore

variable {act : ActualClass d} {Wi : WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
  (S : ShoreData act Wi dim own opp)

/-- **Equation (15.hostplaces), step (10g), for a position of the other side**: the passage of the single wire
through its host fixes a state whose action on the cut wire is the right multiplication by the position. -/
theorem singleWireLift_hostPlace (k : Fin hp) :
    ∃ s, FixesState S.X.c s ∧ S.A.stateAct s = unitRight (opp k) S.A.M :=
  S.opp_fixed k

/-- **Step (10g) for a position of the other side**: it acts alike on the two sides of the lift of the single wire. -/
theorem singleWireLift_other_diag (k : Fin hp) : UnitCommutes (opp k) S.probe.obj :=
  S.opp_commute k

/-- **Step (10g) for a position of the own side**: it acts alike on the two sides of the lift of the single wire. -/
theorem singleWireLift_own_diag (i : Fin ho) : UnitCommutes (own i) S.probe.obj :=
  S.own_commute i

/-- **Equation (15.diag), step (10g)**: every place, the product of a position of each side, acts alike on the two
sides of the lift of the single wire. -/
theorem singleWireLift_place_diag (i : Fin ho) (k : Fin hp) : UnitCommutes (own i ≫ opp k) S.probe.obj :=
  Alpha.unitCommutes_comp (S.own_commute i) (S.opp_commute k)

/-- **Equation (15.cuppass), step (10h)**: the lift of the single wire passes the cup of the leg, its passage
through the dual leg being the genuine mate of its passage through the leg. -/
theorem singleWireLift_cupPass : CupPasses Wi.cup S.chainPassage S.matePassage :=
  S.mate_cup

/-- **The uncut cap of a leg commutes with a passage** (step (10h)): if the passage through `Wᵛ` is the genuine mate of
the passage through `W` for the cup `Wᵛ W` (`CupPasses`), the adjoint of that cup, the cap applied to the two letters
`Wᵛ W` with no cut between them, commutes with the cabled passage through `Wᵛ W`. -/
theorem capPasses_of_cupPasses {A W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (r : Passage d A W) (rd : Passage d A Wd)
    (h : CupPasses cup r rd) :
    (A ◁ d.adjoint cup) ≫ (ρ_ A).hom = (rd.cable r).map ≫ (d.adjoint cup ▷ A) ≫ (λ_ A).hom := by
  have e : (ρ_ A).inv ≫ (A ◁ cup) ≫ (rd.cable r).map = (λ_ A).inv ≫ (cup ▷ A) := by
    unfold CupPasses at h
    simp only [Passage.cable]
    exact h
  have e2 := congrArg d.adjoint e
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_whiskerRight',
    LiftDagger.adjoint_rightUnitor_inv, LiftDagger.adjoint_leftUnitor_inv, Category.assoc] at e2
  rw [← e2, ← Category.assoc (rd.cable r).map, (rd.cable r).unitary_left, Category.id_comp]

/-- **Step (10h), the uncut cap**: the cap of the leg on the two letters `Wᵛ W`, with no cut between them, commutes
with the passage of the lift of the single wire. -/
theorem singleWireLift_capPass :
    (S.probe.obj ◁ d.adjoint Wi.cup) ≫ (ρ_ S.probe.obj).hom =
      (S.matePassage.cable S.chainPassage).map ≫ (d.adjoint Wi.cup ▷ S.probe.obj) ≫ (λ_ S.probe.obj).hom :=
  capPasses_of_cupPasses Wi.cup S.chainPassage S.matePassage S.mate_cup

/-- **The passages of the lift of a single wire through the two legs** (step (10f), used in (10h) and (10k)): they
are natural for the product of the lift and carry its unit across, and the passage through the leg carries the seed
across. (Unitarity is part of `Passage`.) -/
theorem singleWireLift_legPassages :
    S.chainPassage.MulNatural S.probe ∧ S.chainPassage.UnitFlip S.probe ∧
      S.matePassage.MulNatural S.probe ∧ S.matePassage.UnitFlip S.probe ∧
      S.chainPassage.Transparent Wi.seed :=
  ⟨S.chain_mul, S.chain_unit, S.mate_mul, S.mate_unit, S.chain_seed⟩

end Shore

/-! ### (10j) One single-wire lift passes another -/

section Cross

variable {act : ActualClass d} {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (B : FamBridge D S)

/-- **Equation (15.wirecross), step (10j)**: the passage `c_{P,Q}` of the lift `P = S a` through the lift `Q = S b`,
the passage of `P` through the realisation word of `Q` compressed by the realisation `ρ_Q`, is a unitary passage, and
`R (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`. -/
theorem wireCross_intertwines (a b : Pk) :
    ((S a).probe.obj ◁ (B.real b).incl) ≫ (D.probeWordPassage (S a) (B.real b).word).map =
        (B.crossing a b).map ≫ ((B.real b).incl ▷ (S a).probe.obj) ∧
      (B.crossing a b).map ≫ d.adjoint (B.crossing a b).map = 𝟙 _ ∧
      d.adjoint (B.crossing a b).map ≫ (B.crossing a b).map = 𝟙 _ :=
  ⟨B.crossing_intertwines a b, (B.crossing a b).unitary_left, (B.crossing a b).unitary_right⟩

/-- **The range rule at the realisation** (step (10j), from (10i)): the range projection of the realisation of `Q`
commutes with the passage of `P` through the realisation word. -/
theorem wireCross_rangeRule (a b : Pk) :
    ((S a).probe.obj ◁ (d.adjoint (B.real b).incl ≫ (B.real b).incl)) ≫
        (D.probeWordPassage (S a) (B.real b).word).map =
      (D.probeWordPassage (S a) (B.real b).word).map ≫
        ((d.adjoint (B.real b).incl ≫ (B.real b).incl) ▷ (S a).probe.obj) :=
  B.rule a b

/-- **(W1), the unit of the wire that is passed**: when the passages through the realisation words pass the realised
units unchanged (equation (15.unitpass)), `c_{P,Q} (1 ⊗ u_Q) = u_Q ⊗ 1`. -/
theorem wireCross_passes_unit
    (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl))
    (a b : Pk) : (B.crossing a b).Transparent (S b).probe.unit :=
  B.unit_transparent_crossing hut a b

/-- **(W1), the unit of the wire that passes**: `c_{P,Q} (u_P ⊗ 1) = 1 ⊗ u_P`. -/
theorem wireCross_unitFlip (a b : Pk) : (B.crossing a b).UnitFlip (S a).probe :=
  Alpha.unitFlip_restrictCarrier _ _ _ _ _ (word_unit (ChainData.FamilyLaws.laws a) _)

/-- **(W2) for the product**: the passage `c_{P,Q}` is natural for the product of the wire `P` that passes. -/
theorem wireCross_mulNatural (a b : Pk) : (B.crossing a b).MulNatural (S a).probe :=
  Alpha.mulNatural_restrictCarrier _ _ _ _ _ (word_mul (ChainData.FamilyLaws.laws a) _)

/-- **(W2)**: a map `f` from the lift `P` to the lift `P'` that intertwines their passages through the realisation
word of `Q` intertwines the passages `c_{P,Q}` and `c_{P',Q}`. -/
theorem wireCross_natural (a a' b : Pk) (f : (S a).probe.obj ⟶ (S a').probe.obj)
    (hf : (f ▷ D.wordObj (B.real b).word) ≫ (D.probeWordPassage (S a') (B.real b).word).map =
      (D.probeWordPassage (S a) (B.real b).word).map ≫ (D.wordObj (B.real b).word ◁ f)) :
    (f ▷ (S b).probe.obj) ≫ (B.crossing a' b).map = (B.crossing a b).map ≫ ((S b).probe.obj ◁ f) :=
  Passage.restrictCarrier_natural _ _ _ _ _ _ f hf

/-- **(W4), duals**: the passage of the lift `P` through the dual leg is the genuine mate of its passage through the
leg, so that the cup of the leg passes; and both passages keep the product and the unit of `P`. -/
theorem wireCross_dual (a : Pk) :
    CupPasses D.cup (S a).toW (S a).toWd ∧ (S a).toWd.MulNatural (S a).probe ∧
      (S a).toWd.UnitFlip (S a).probe :=
  ⟨ChainData.FamilyLaws.mate a, (ChainData.FamilyLaws.laws a).mulWd, (ChainData.FamilyLaws.laws a).unitWd⟩

end Cross

end SymPlGH.Paper.OddWeight
