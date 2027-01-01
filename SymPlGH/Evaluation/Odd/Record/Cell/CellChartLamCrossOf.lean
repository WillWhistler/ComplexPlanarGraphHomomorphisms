module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassLambda
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacUnitPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJLawsEvery
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSideLifts
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTree
public import SymPlGH.Evaluation.Odd.Structure.PinchStateIdentify
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The chart of a block crosses the chart through `Λ` (Lemma 15.17)

Lemma 15.17 (the vacuum passes the range of `Λ`), Lemma 15.17 (the crossed law of the vacuum
with `Λχ`), Lemma 15.17 (the legs of `J` act on the vacua), Lemma 15.16 (the passage of a lift
through a word is the cable of its passages through the letters).

For passages `p`, `q` of `A`, `B` through `Z` and a state `u` of `B` that `q` passes literally, the passage of `A ⊗ B`
along `w = ρ⁻¹ (A ◁ u)` is `p` (`tensorLeft_rangeL_map`), and symmetrically (`tensorLeft_rangeR_map`). At the cell
(`RNatCell`):

* `cellVacRDL_blockRange`: **the passage `r_D^*` of the range of the block `b` through the host is the passage of the
  lift `b` through the two probes**;
* `strand_natural_probeIncl`: **the strand of a vacuum lift is natural for the realization `I` of the two probes** in
  their wire twin, since the passage through a probe is the compression of the passage through its realization word;
* `jHostChartLam_eq`: the chart through `Λ` is `I^*` followed by `Λ` and the chart on the probe letters;
* `cellChartLamCross`: **the chart of every block and the chart through `Λ` cross in `W Wᵛ` through the passage of
  the vacuum strand of the block over the wire twin** (`CellChartLamCross`): the crossed law of the vacuum with `Λ` on
  the output (`hostLeg_crossed_out`) at the range of the block, carried by the pad inclusion and the realization.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The passage of `A ⊗ B` along the range of `A` beside a state `u` of `B` passed literally is the passage of
`A`**: `((ρ⁻¹ (A ◁ u)) ▷ Z) V = p (Z ◁ ρ⁻¹ (A ◁ u))` for `V = tensorLeft p q`. -/
theorem tensorLeft_rangeL_map {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (u : 𝟙_ C ⟶ B)
    (hq : (u ▷ Z) ≫ q.map = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ u)) :
    (((ρ_ A).inv ≫ (A ◁ u)) ▷ Z) ≫ (Passage.tensorLeft p q).map = p.map ≫ (Z ◁ ((ρ_ A).inv ≫ (A ◁ u))) := by
  change (((ρ_ A).inv ≫ (A ◁ u)) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫
    (α_ Z A B).hom = _
  calc (((ρ_ A).inv ≫ (A ◁ u)) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫
        (α_ Z A B).hom
      = (A ◁ ((λ_ Z).inv ≫ (u ▷ Z) ≫ q.map)) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom := by monoidal
    _ = (A ◁ (ρ_ Z).inv) ≫ (α_ A Z (𝟙_ C)).inv ≫ ((A ⊗ Z) ◁ u) ≫ (p.map ▷ B) ≫ (α_ Z A B).hom := by
        rw [hq]; monoidal
    _ = (A ◁ (ρ_ Z).inv) ≫ (α_ A Z (𝟙_ C)).inv ≫ (p.map ▷ 𝟙_ C) ≫ ((Z ⊗ A) ◁ u) ≫ (α_ Z A B).hom := by
        rw [whisker_exchange_assoc]
    _ = p.map ≫ (Z ◁ ((ρ_ A).inv ≫ (A ◁ u))) := by monoidal

/-- **The passage of `A ⊗ B` along the range of `B` beside a state `u` of `A` passed literally is the passage of
`B`**: `((λ⁻¹ (u ▷ B)) ▷ Z) V = q (Z ◁ λ⁻¹ (u ▷ B))` for `V = tensorLeft p q`. -/
theorem tensorLeft_rangeR_map {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (u : 𝟙_ C ⟶ A)
    (hp : (u ▷ Z) ≫ p.map = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (Z ◁ u)) :
    (((λ_ B).inv ≫ (u ▷ B)) ▷ Z) ≫ (Passage.tensorLeft p q).map = q.map ≫ (Z ◁ ((λ_ B).inv ≫ (u ▷ B))) := by
  change (((λ_ B).inv ≫ (u ▷ B)) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫
    (α_ Z A B).hom = _
  calc (((λ_ B).inv ≫ (u ▷ B)) ▷ Z) ≫ (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫
        (α_ Z A B).hom
      = (λ_ (B ⊗ Z)).inv ≫ (u ▷ (B ⊗ Z)) ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom := by
        monoidal
    _ = (λ_ (B ⊗ Z)).inv ≫ (𝟙_ C ◁ q.map) ≫ (u ▷ (Z ⊗ B)) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫
          (α_ Z A B).hom := by
        rw [← whisker_exchange_assoc]
    _ = (λ_ (B ⊗ Z)).inv ≫ (𝟙_ C ◁ q.map) ≫ (α_ (𝟙_ C) Z B).inv ≫ (((u ▷ Z) ≫ p.map) ▷ B) ≫
          (α_ Z A B).hom := by
        monoidal
    _ = q.map ≫ (Z ◁ ((λ_ B).inv ≫ (u ▷ B))) := by
        rw [hp]; monoidal

/-- **A crossed law carried by a multiplicative map and scaled**: if `(F ⊗ G) m_A = r (G ⊗ F) m_A` and
`(I ⊗ I) m_E = m_A I`, then `((κ (F I)) ⊗ (G I)) (c m_E) = r ((G I) ⊗ (κ (F I))) (c m_E)`, stated for maps equal
to these. -/
theorem cross_comp_mul_smul {Dc G₀ X Xe : C} {Am : X ⊗ X ⟶ X} {Em : Xe ⊗ Xe ⟶ Xe} (F : Dc ⟶ X) (G : G₀ ⟶ X)
    (I : X ⟶ Xe) (r : Dc ⊗ G₀ ⟶ G₀ ⊗ Dc) (hc : (F ⊗ₘ G) ≫ Am = r ≫ (G ⊗ₘ F) ≫ Am)
    (hI : (I ⊗ₘ I) ≫ Em = Am ≫ I) (κ c : ℂ) (core : Dc ⟶ Xe) (hcore : core = κ • (F ≫ I)) (Gt : G₀ ⟶ Xe)
    (hG : Gt = G ≫ I) (M : Xe ⊗ Xe ⟶ Xe) (hM : M = c • Em) (r' : Dc ⊗ G₀ ⟶ G₀ ⊗ Dc) (hr : r = r') :
    (core ⊗ₘ Gt) ≫ M = r' ≫ (Gt ⊗ₘ core) ≫ M := by
  subst hcore hG hM hr
  have e : ∀ {Y₀ Y₁ : C} (a : Y₀ ⟶ X) (a' : Y₁ ⟶ X), ((a ≫ I) ⊗ₘ (a' ≫ I)) ≫ Em = (a ⊗ₘ a') ≫ Am ≫ I := by
    intro Y₀ Y₁ a a'
    rw [← tensorHom_comp_tensorHom, Category.assoc, hI]
  rw [smul_tensorHom_state, tensorHom_smul_state]
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [e, e, ← Category.assoc (F ⊗ₘ G), hc]
  simp only [Category.assoc]

open LiftDagger in
/-- **The reverse of the compression of `V^*` along `w` is a passage `p` along which `V` is natural**:
if `(w ▷ X) V = p (X ◁ w)` then the reverse of the compression is `p`. -/
theorem reverse_restrict_reverse_map {X R L : C} (V : Passage d R X) (w : L ⟶ R) (iso : w ≫ d.adjoint w = 𝟙 L)
    (rule : (X ◁ (d.adjoint w ≫ w)) ≫ (Passage.reverse V).map = (Passage.reverse V).map ≫ ((d.adjoint w ≫ w) ▷ X))
    (p : L ⊗ X ⟶ X ⊗ L) (hA : (w ▷ X) ≫ V.map = p ≫ (X ◁ w)) :
    (Passage.reverse ((Passage.reverse V).restrictCarrier w iso rule)).map = p := by
  change d.adjoint ((X ◁ w) ≫ d.adjoint V.map ≫ (d.adjoint w ▷ X)) = p
  rw [adjoint_comp', adjoint_comp', adjoint_whiskerRight', adjoint_adjoint', adjoint_adjoint', adjoint_whiskerLeft',
    Category.assoc, ← Category.assoc (w ▷ X), hA, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, iso,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **A compression of a passage relates to any passage with the same map, after the identity**: if
`p = (X ◁ i) r (i^* ▷ X)` with `i = 𝟙`, then the compression of `r` along `u` relates to `p` by `u`. -/
theorem relates_restrict_of_compress {X T L : C} (r : Passage d X T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X)) (p : Passage d X T) (i : T ⟶ T)
    (hi : i = 𝟙 T) (hp : p.map = (X ◁ i) ≫ r.map ≫ (d.adjoint i ▷ X)) :
    (r.restrictCarrier u iso rule).Relates p u := by
  subst hi
  rw [d.adjoint_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id] at hp
  unfold Passage.Relates
  rw [hp]
  exact Passage.restrictCarrier_intertwines r u iso rule

open LiftDagger in
/-- **A map relating two passages relates them back by its adjoint**: if `(X ◁ g) q = p (g ▷ X)` then
`(X ◁ g^*) p = q (g^* ▷ X)`, the passages being unitary. -/
theorem relates_adjoint {X A B : C} {p : Passage d X A} {q : Passage d X B} {g : A ⟶ B} (h : p.Relates q g) :
    q.Relates p (d.adjoint g) := by
  unfold Passage.Relates at *
  have e := congrArg d.adjoint h
  rw [adjoint_comp', adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  calc (X ◁ d.adjoint g) ≫ p.map = (q.map ≫ d.adjoint q.map) ≫ (X ◁ d.adjoint g) ≫ p.map := by
        rw [q.unitary_left, Category.id_comp]
    _ = q.map ≫ ((d.adjoint g ▷ X) ≫ d.adjoint p.map) ≫ p.map := by
        rw [← e]; simp only [Category.assoc]
    _ = q.map ≫ (d.adjoint g ▷ X) := by
        rw [Category.assoc, p.unitary_right, Category.comp_id]

/-- **A crossed law precomposed on the second chart**: if `(B ◁ a) p' = p (a ▷ B)` and the charts `f`, `g` cross
through `p'`, then `f` and `a ≫ g` cross through `p`. -/
theorem cross_precomp {B H H' Z : C} (f : B ⟶ Z) (a : H ⟶ H') (g : H' ⟶ Z) (χ : H ⟶ Z) (hχ : χ = a ≫ g)
    (m : Z ⊗ Z ⟶ Z) (p : B ⊗ H ⟶ H ⊗ B) (p' : B ⊗ H' ⟶ H' ⊗ B) (hn : (B ◁ a) ≫ p' = p ≫ (a ▷ B))
    (hp : (f ⊗ₘ g) ≫ m = p' ≫ (g ⊗ₘ f) ≫ m) : (f ⊗ₘ χ) ≫ m = p ≫ (χ ⊗ₘ f) ≫ m := by
  subst hχ
  have t1 : f ⊗ₘ (a ≫ g) = (B ◁ a) ≫ (f ⊗ₘ g) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have t2 : (a ≫ g) ⊗ₘ f = (a ▷ B) ≫ (g ⊗ₘ f) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [t1, t2, Category.assoc, hp, ← Category.assoc, hn]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP Notation.AY
  Notation.EvY Notation.LamY Notation.HvY Notation.EDagRY Notation.IncLY Notation.CabY Notation.CoW Notation.VacLY
  Notation.LObjY Notation.VacY Notation.ExtY Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.EActY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF Notation.LamPY Notation.IY
  Notation.StrandY_2 Notation.AlphY Notation.WLY Notation.cSY SymPlGH.Evaluation.Odd.Record.Notation.padInclY

/-- **The passage `r_D^*` of the range of the block `b` through the host is the passage of the lift `b` through the
two probes** (Lemma 15.17): the other lift sits at its unit state, which its passage carries literally. -/
theorem cellVacRDL_blockRange (b : Bool) :
    (Y.cellVacRDL (Y.cellBlockRange b) (Y.cellBlockRange_iso b) (Y.cellBlockRange_rule b)).map = (CabY b).map.hom := by
  have hA : ((Y.cellBlockRange b) ▷ (RCoY)) ≫ (VY).map = (CabY b).map.hom ≫ ((RCoY) ◁ Y.cellBlockRange b) := by
    cases b
    · have h := congrArg InducedCategory.Hom.hom (tensorLeft_rangeR_map (CabY true) (CabY false)
        (Y.cellVacUnitState true) (Y.cellVacUnitState_pass true))
      exact h
    · have h := congrArg InducedCategory.Hom.hom (tensorLeft_rangeL_map (CabY true) (CabY false)
        (Y.cellVacUnitState false) (Y.cellVacUnitState_pass false))
      exact h
  have k := reverse_restrict_reverse_map (VY) (Y.cellBlockRange b) (Y.cellBlockRange_iso b) (Y.cellBlockRange_rule b)
    _ hA
  exact k

/-- **The passage of a vacuum lift through a probe is the compression of its passage through the wire twin of the
probe** along the realization of the probe (Section 15). -/
theorem probeLetter_relates (b k : Bool) :
    Structure.Passage.Relates ((FamY).letters b (.inr (.inl k))) (((FamY).letters b).word Y.jRealWord)
      ((URealY) k).toReal.incl := by
  have hw := (AlphY).word_map ((FamY).rule b) Y.jRealWord
  exact relates_restrict_of_compress _ ((URealY) k).toReal.incl ((AlphY).ι_iso (.inr (.inl k)))
    ((FamY).rule b (.inr (.inl k))) _ _ Y.rincl_jRealWord hw

/-- **The strand of a vacuum lift is natural for the adjoint of the realization of the two probes in their wire
twin** (Section 15): the passage through a probe is the compression of the passage through its wire twin. -/
theorem strand_natural_probeIncl (b : Bool) :
    (blockWord Y b ◁ (AWY).adjoint (IY)) ≫ (PassY).pass b Y.probeWord =
      (PassY).pass b (Y.jRealWord ⊗ Y.jRealWord) ≫ ((AWY).adjoint (IY) ▷ blockWord Y b) := by
  apply InducedCategory.hom_ext
  exact relates_adjoint (Structure.Passage.relates_cable (Y.probeLetter_relates b true) (Y.probeLetter_relates b false))

/-- **The chart through `Λ` is `I^*` followed by `Λ` and the chart on the probe letters.** -/
theorem jHostChartLam_eq : Y.jHostChartLam = (AWY).adjoint (IY) ≫ (LamPY) ≫ Y.jHostChartL := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  show ((AWY).adjoint (IY) ≫ (LamPY) ≫ (IY)) ≫ Y.jHostChartW = _
  exact (Category.assoc _ _ _).trans (congrArg ((AWY).adjoint (IY) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg ((LamPY) ≫ ·) e)))

/-- **The chart of a block before the unitors, read in the bimodules**, is `κ_b • (F_b ≫ ι_pad)`. -/
theorem cellChartCore_hom : ∀ b, (cellChartCore Y b).hom.hom = Y.cellUnitScale (!b) •
    (((Y.cellBlockRange b ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ≫ (padInclY))
  | true => by
    have h := congrArg InducedCategory.Hom.hom (Y.cellChartWord_core_true Y.jHostChartL.hom)
    refine h.trans (congrArg (Y.cellUnitScale false • ·) ?_)
    show ((Y.cellBlockRange true ≫ (VIY).hom) ≫ (EvY).hom) ≫ (Y.jHostChart ≫ (padInclY)) = _
    simp only [Category.assoc]
  | false => by
    have h := congrArg InducedCategory.Hom.hom (Y.cellChartWord_core_false Y.jHostChartL.hom)
    refine h.trans (congrArg (Y.cellUnitScale true • ·) ?_)
    show ((Y.cellBlockRange false ≫ (VIY).hom) ≫ (EvY).hom) ≫ (Y.jHostChart ≫ (padInclY)) = _
    simp only [Category.assoc]

/-- **The product of `W Wᵛ` through the cap, read in the bimodules**, is `c_S` times the product of `W.dualEnd c_S`. -/
theorem cellPairMul_hom : (cellPairMul Y).hom.hom = (cSY) • ((WLY).dualEnd (cSY)).mul := by
  have hc : (cSY) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hostAnchor_scale_ne Y))
  change (α_ (WLY) (BimCat.dualObj (WLY)) ((WLY) ⊗ BimCat.dualObj (WLY))).hom ≫
      ((WLY) ◁ (α_ (BimCat.dualObj (WLY)) (WLY) (BimCat.dualObj (WLY))).inv) ≫
      ((WLY) ◁ (((EDagCY).adjoint (ExtCY).cup).hom ▷ BimCat.dualObj (WLY))) ≫
      ((WLY) ◁ (λ_ (BimCat.dualObj (WLY))).hom) = _
  rw [Y.cellCupAdj_hom]
  simp only [EndAlgebra.mul, BimCat.dualEnd, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]
  exact (smul_inv_smul₀ hc _).symm

/-- **The chart of a block and the chart on the probe letters through `Λ` cross in `W Wᵛ` through the passage of the
vacuum strand of the block over the two probes** (Lemma 15.17): the crossed law of the vacuum with `Λ`
on the output (`hostLeg_crossed_out`) at the range of the block, carried by the pad inclusion. -/
theorem chartLam_cross_probe (b : Bool) :
    (cellChartCore Y b ⊗ₘ ((LamPY) ≫ Y.jHostChartL)) ≫ cellPairMul Y =
      (PassY).pass b Y.probeWord ≫ (((LamPY) ≫ Y.jHostChartL) ⊗ₘ cellChartCore Y b) ≫ cellPairMul Y := by
  refine Exists.elim Y.jCompInputs_cell fun c hc => Exists.elim hc fun n hn => Exists.elim hn fun h _ => ?_
  have hc := Y.hostLeg_crossed_out c n h Y.cellJVacReads (Y.cellBlockRange b) (Y.cellBlockRange_iso b)
    (Y.cellBlockRange_rule b)
  have hI := BimCat.pairIncl_mul _ (BimCat.cutι_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) (cSY)
  have k := cross_comp_mul_smul _ _ (padInclY) _ hc hI (Y.cellUnitScale (!b)) (cSY) _ (Y.cellChartCore_hom b) _
    (Category.assoc _ _ _).symm _ Y.cellPairMul_hom _ (Y.cellVacRDL_blockRange b)
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  change ((cellChartCore Y b).hom.hom ⊗ₘ ((LamY).hom ≫ Y.jHostChart ≫ (padInclY))) ≫ (cellPairMul Y).hom.hom =
    (CabY b).map.hom ≫ (((LamY).hom ≫ Y.jHostChart ≫ (padInclY)) ⊗ₘ (cellChartCore Y b).hom.hom) ≫
      (cellPairMul Y).hom.hom
  exact k

/-- **The chart of every block and the chart through `Λ` cross in `W Wᵛ` through the passage of the vacuum strand of
the block over the wire twin** (Lemma 15.17): `I^*` passes the strand (`strand_natural_probeIncl`),
and on the two probes the charts cross (`chartLam_cross_probe`). -/
theorem cellChartLamCross : Y.CellChartLamCross := by
  intro b
  exact cross_precomp (cellChartCore Y b) ((AWY).adjoint (IY)) ((LamPY) ≫ Y.jHostChartL) _ Y.jHostChartLam_eq
    (cellPairMul Y) _ _ (Y.strand_natural_probeIncl b) (Y.chartLam_cross_probe b)

/-- **The right leg of the chart through `Λ` crosses the right actions of the blocks at the cell** (Lemma 15.17). -/
theorem legsCrossBlocks_jHostChartLam_cell : Y.LegsCrossBlocks Y.jHostChartLam :=
  legsCrossBlocks_jHostChartLam Y Y.cellChartLamCross

end RNatCell

end SymPlGH.Evaluation.Odd.Record
