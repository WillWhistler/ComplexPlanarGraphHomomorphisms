module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The squares of the cut crossings with the identity of a strand word and with a strand passage (Section 15)

Section 15 (the structural maps are natural for the passages of the extra words), Lemmas 15.17 and 15.16 (the anchor
rule), Section 15 (the realized units and the seed are transparent).

* `Detectors.Alpha.realize_vacUnit₀`, `RNatCell.cutState_vacUnit₀`: the realized unscaled unit of a vacuum is the
  uncut power of the realized units followed by the cut of their letters, so it factors (`CutState`); with the Gram of
  the unit of the probe (`RNatCell.vacUnit₀_back`) it has an actual map back of composite a nonzero multiple of the
  identity, and it passes the strand of its lift literally (`RNatCell.cellStrand_unit₀_pass`);
* `RNatCell.cutState_wireSeed`, `RNatCell.cellWireSeed_retr`: the seed tensor of a word in the wire factors and has
  the left inverse of the tensor of the wire retractions;
* `RNatCell.conjLift_strandPass`: **B2 at the passage of a strand through a word in the wire**, from the anchors
  `u ⊗ σ → σ ⊗ u` of the vacuum unit `u` and the seed `σ` (the unit passes the strand literally,
  `RNatCell.cellStrand_unit_pass`);
* `RNatCell.cellNatural_id`, `RNatCell.cellNatural_strandPass`: the checking rule at the identity of
  a word, by the projection
  rule, and at the passage of a strand, from B2 and the bridges of the codes; `RNatCell.olin_realNat_strandId` and
  `RNatCell.olin_liftCable_strand`: the right-linearity of the realized identity of the strand word and of the record
  cable of the lift, the hypotheses of `RNatCell.hostCable_natural_of_lifts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (U : ∀ b, D.UnitRealization (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {side : Bool → Pk}
  {X : ∀ x, TotalZeroLift (S (side x))} (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

include fix in
/-- **The realized unscaled unit of a vacuum is the uncut power of the realized units followed by the cut of their
letters** (Section 15). -/
theorem realize_vacUnit₀ {x : Bool} (V : LiftVacuum X x) :
    (liftAlphabet (fun k => (U k).toReal) ru X hru fix).realize
        ((wordChain X (side x)).unit ≫ (AWords.dagger d (lobj X)).adjoint V.ιW).hom =
      unitPowCut U (side x) (X x).n ≫ powCut U (side x) (X x).n := by
  rw [← unitPow_powIncl, ← lstate_lincl_lift U X fix]
  change d.adjoint (𝟙 (𝟙_ C)) ≫ ((S (side x)).probe.unit ≫ d.adjoint V.ι) ≫
    lincl (fun k => (U k).toReal) X (.inr (.inr x)) = _
  rw [V.unit, d.adjoint_id, Category.id_comp]
  rfl

/-- **A unit passing a map literally carries the anchor `u ⊗ σ` to `σ ⊗ u`.** -/
theorem anchor_of_unitPass {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A L : 𝒞} {u : 𝟙_ 𝒞 ⟶ A}
    {p : A ⊗ L ⟶ L ⊗ A} (hp : (u ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ u)) (σ : 𝟙_ 𝒞 ⟶ L) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ σ)) ≫ p = (λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, hp, MonoidalCategory.tensorHom_def]
  monoidal

/-- **A product of two states followed by the product of their left inverses is the identity.** -/
theorem states_back_one {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {L A : 𝒞} {σ : 𝟙_ 𝒞 ⟶ L} {r : L ⟶ 𝟙_ 𝒞}
    {u : 𝟙_ 𝒞 ⟶ A} {v : A ⟶ 𝟙_ 𝒞} (hσ : σ ≫ r = 𝟙 _) (hu : u ≫ v = 𝟙 _) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u)) ≫ ((r ⊗ₘ v) ≫ (λ_ (𝟙_ 𝒞)).hom) = 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (σ ⊗ₘ u), tensorHom_comp_tensorHom, hσ, hu,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- **A nonzero multiple of a point passes a map as the unitors only if the point does.** -/
theorem unitPass_of_smul {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {A L : 𝒞} {u v : 𝟙_ 𝒞 ⟶ A} {p : A ⊗ L ⟶ L ⊗ A} {k : ℂ}
    (hk : k ≠ 0) (hv : v = k • u) (hp : (v ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ v)) :
    (u ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ u) := by
  subst hv
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul] at hp
  exact smul_right_injective _ hk hp

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y Notation.StrandY_4

/-- The unscaled unit of the vacuum of a lift of the cell: the unit of the probe read in the letter of the lift. -/
abbrev vacUnit₀ (x : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ ((VacY) x).alg.obj :=
  (Detectors.Alpha.wordChain (D := ExtCY) (S := (ExtCY).side) (side := id) (LiftsY) x).unit ≫
    (AWY).adjoint ((VacY) x).ιW

/-- **The unscaled unit of a vacuum of the cell factors** (Section 15): the uncut power of the realized units followed
by the cut of their letters. -/
theorem cutState_vacUnit₀ (x : Bool) : CutState (Y := Y) (vacUnit₀ Y x) := by
  have hpos := cellUnitReal_pos Y
  exact ⟨_, _, Detectors.Alpha.realize_vacUnit₀ (UReal) (fun k => ((UReal) k).retract)
      (fun k => ((UReal) k).unit_retract) (FixY) ((VacY) x),
    tfix_unitPowCut x _, fun y => unitPowCut_transparent (UReal)
      (ChainData.FamilyLaws.mate (D := ExtCY) (S := (ExtCY).side) _) (Y.codeLifts y) x _,
    powCut_actual (UReal) (fun b => (hpos b).1) x _, powCut_idem (UReal) (fun b => (hpos b).2) x _⟩

/-- The map back from the vacuum of a lift of the cell: the adjoint of its unscaled unit. -/
abbrev vacUnitRetr (x : Bool) : ((VacY) x).alg.obj ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk ((EDagY).adjoint (((ExtCY).side x).probe.unit ≫ (EDagY).adjoint ((VacY) x).ι))

/-- The vacuum unit retractions are actual. -/
theorem vacUnitRetr_actual (x : Bool) : (vacUnitRetr Y x).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem ((VacY) x).unit₀_actual

/-- **The unscaled unit of a vacuum followed by the map back is the Gram of the unit of the probe.** -/
theorem vacUnit₀_back (x : Bool) : vacUnit₀ Y x ≫ vacUnitRetr Y x = (cellVacSupport Y.M x : ℂ) • 𝟙 _ :=
  InducedCategory.hom_ext (Detectors.Alpha.liftVacuum_unit_gram₀ (LiftsY) (VacY) x (cellProbeUnit_gram Y.M Y.xfer
    Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw x))

/-- The vacuum supports of the cell are nonzero. -/
theorem cellVacSupport_ne (x : Bool) : (cellVacSupport Y.M x : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (cellVacSupport_pos Y.M x).ne'

/-- **The strand of a vacuum lift passes the unscaled unit of its vacuum beside a word as the unitors.** -/
theorem cellStrand_unit₀_pass (x : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    (vacUnit₀ Y x ▷ T) ≫ (StrandY x).pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ vacUnit₀ Y x) := by
  refine Detectors.Alpha.unitPass_of_smul ?_ (Detectors.Alpha.LiftVacuum.alg_unit ((VacY) x))
    (cellStrand_unit_pass Y x T)
  change ((Real.sqrt ((VacY) x).s : ℝ) : ℂ) ≠ 0
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr ((VacY) x).closure.pos).ne'

/-- **The seed tensor of a word in the wire factors**, with the identity as idempotent: its realization is the seed
tensor of the realization word, read as an opening and passed literally by every lift. -/
theorem cutState_wireSeed (l : List Bool) : CutState (Y := Y) (cellWireSeed Y l) := by
  obtain ⟨hA, G, hG⟩ := cellRead_wordSeed Y ((AlphY).rword (wire (LObjY) l))
  exact ⟨_, 𝟙 _, (realize_cellWireSeed Y l).trans (Category.comp_id _).symm, tfix_of_read hA hG,
    fun y => (Y.codeLifts y).lift_transparent
      (Detectors.Alpha.wordSeed_transparent (D := ExtCY) (S := (ExtCY).side) _ _),
    (EActY).id_mem _, Category.id_comp _⟩

/-- The left inverse of the state of a wire letter. -/
theorem wireLetterState_retr (b : Bool) : wireLetterState (Y := Y) b ≫ wireLetterRetr (Y := Y) b = 𝟙 _ :=
  InducedCategory.hom_ext (Detectors.Alpha.wireState_retr (D := ExtCY) b)

/-- **The tensor of the retractions of the wire letters along a word in the wire.** -/
def wireSeedRetr (l : List Bool) : wire (LObjY) l ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  List.rec (motive := fun l => wire (LObjY) l ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))) (𝟙 _)
    (fun b _ r => (wireLetterRetr (Y := Y) b ⊗ₘ r) ≫ (λ_ _).hom) l

/-- The wire seed retractions are actual. -/
theorem wireSeedRetr_actual (l : List Bool) : (wireSeedRetr Y l).hom ∈ (EActY).actual := by
  induction l with
  | nil => exact (EActY).id_mem _
  | cons b l ih =>
    dsimp only [wireSeedRetr] at ih ⊢
    exact (EActY).comp_mem (actual_tensorHom_mem (EActY) (wireLetterRetr_actual b) ih) ((EActY).leftUnitor_mem _)

set_option maxHeartbeats 440000 in
/-- **The seed tensor of a word in the wire has the left inverse of the tensor of the wire retractions.** -/
theorem cellWireSeed_retr (l : List Bool) : cellWireSeed Y l ≫ wireSeedRetr Y l = 𝟙 _ := by
  induction l with
  | nil => exact Category.comp_id _
  | cons b l ih =>
    dsimp only [wireSeedRetr] at ih ⊢
    exact Detectors.Alpha.states_back_one (wireLetterState_retr Y b) ih

set_option maxHeartbeats 440000 in
/-- **B2 at the passage of a strand of the cell through a word in the wire** (Section 15): the
anchors `u ⊗ σ → σ ⊗ u` of the vacuum unit `u`, passed literally by the strand, and the seed `σ` of the word carry
their slot conjugates, with the map back of the seed retraction and the adjoint of the unscaled unit. -/
theorem conjLift_strandPass (x : Bool) (l : List Bool) :
    ConjLiftForm (Y := Y) (Y.realizeWire ((StrandY x).pass (wire (LObjY) l))) := by
  have hanc : ((λ_ _).inv ≫ (vacUnit₀ Y x ⊗ₘ cellWireSeed Y l)) ≫ (StrandY x).pass (wire (LObjY) l) =
      (λ_ _).inv ≫ (cellWireSeed Y l ⊗ₘ vacUnit₀ Y x) :=
    Detectors.Alpha.anchor_of_unitPass (cellStrand_unit₀_pass Y x _) (cellWireSeed Y l)
  have hback' : ((λ_ _).inv ≫ (cellWireSeed Y l ⊗ₘ vacUnit₀ Y x)) ≫
      ((wireSeedRetr Y l ⊗ₘ vacUnitRetr Y x) ≫ (λ_ _).hom) =
      (cellVacSupport Y.M x : ℂ) • 𝟙 _ :=
    tensor_states_back (cellWireSeed_retr Y l) (vacUnit₀_back Y x)
  have hract : (RY).act (Y.realizeWire ((wireSeedRetr Y l ⊗ₘ vacUnitRetr Y x) ≫ (λ_ _).hom)) :=
    realizeWire_act' ((EActY).comp_mem (actual_tensorHom_mem (EActY) (wireSeedRetr_actual Y l)
      (vacUnitRetr_actual Y x)) ((EActY).leftUnitor_mem _))
  exact conjLift_of_conjAnchor Y (realizeWire_act' (cellStrand_pass_actual Y x _)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire hanc))
    (conjAnc_of_retract (conjNat_tensorStates (cutState_vacUnit₀ Y x).conj_nat (cutState_wireSeed Y l).conj_nat)
      (conjNat_tensorStates (cutState_wireSeed Y l).conj_nat (cutState_vacUnit₀ Y x).conj_nat) hract
      (cellVacSupport_ne Y x) (realizeWire_back hback'))

/-- The word of a list in the reading at the pair is the word of the list over the alphabet of the cell. -/
theorem wireListWord_eq (l : List Bool) : wireListWord Y l = wire (LObjY) l :=
  WireTree.eval_obj _ _ (fun b => (cellWireLetter Y b).2) _

end RNatCell

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (codes : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws fun t => Y.sortOpened (codes t) hper)
  {Cd : (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).charged)
    (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).G
    (openedNewCodes (fun t => Y.sortOpened (codes t) hper) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.YB Notation.PcY Notation.passcY_jCY_etc Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.CTY Notation.EDagY
  Notation.AWY_2 Notation.CTinjY Notation.CTcompY Notation.CTadjY Notation.EWY Notation.TEY Notation.RY
  Notation.crLetterY Notation.UReal Notation.LiftsY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Rn
  Notation.RLaws Notation.NY_XsY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
