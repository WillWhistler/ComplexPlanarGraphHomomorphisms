module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundle
public import SymPlGH.Evaluation.Odd.Fine.TwistPairCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The passages of the host of the cell through the wire letters, read on the letters (Section 15)

Lemma 15.17 (the passages of a code of the cell through `W` and `Wᵛ`: unitary, actual, keeping
the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate of the passage
through `W`), Lemma 15.16, Section 15 (the passage of the host through a word is the cable of the passages of the
strands; the structural maps are natural for the passages through `W` and `Wᵛ`), Lemma 15.17 (the code of
the centre on the host), Lemma 15.17.

* `cupPasses_areadPassage`: a detector of words natural for a cup passes the two letters of the cup as genuine
  mates, read in the category of the letters;
* `objNatural_ofUnit_of_unitFlip`: a unit passed literally by a detector is flipped by its passage.

At the cell of the last pair of slots, the passage of the uncut host through a wire letter read on the letters
(`cellHostPass`) is actual (`cellHostPass_actual`: the cable of the passages of the two vacuum lifts), keeps the
centre projection (`cellHostPass_centre`), passes the unscaled product of the code of the centre
(`cellHostPass_centreMul₀`) and flips the unscaled unit of the host (`cellHostPass_unit₀`); the passage through `Wᵛ`
is the genuine mate of the passage through `W` (`cellHostPass_mate`: the strands pass the cup of the wires
literally).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {f : L → C}

/-- **A detector of words natural for a cup passes the two letters of the cup as genuine mates**, read in the
category of the letters: the passage through the tensor of the letters is the cable of the two passages, and through
the unit it is the identity. -/
theorem cupPasses_areadPassage (X : DetectorPassage (AWords.dagger d f)) {W Wd : AWords f}
    {cup : 𝟙_ (AWords f) ⟶ Wd ⊗ W} (h : X.Natural cup) :
    Chains.CupPasses cup.hom (areadPassage (X.passAt W)) (areadPassage (X.passAt Wd)) := by
  have h2 : (ρ_ X.obj).inv ≫ (X.obj ◁ cup) ≫ (α_ X.obj Wd W).inv ≫ (X.pass Wd ▷ W) ≫ (α_ Wd X.obj W).hom ≫
      (Wd ◁ X.pass W) ≫ (α_ Wd W X.obj).inv = (λ_ X.obj).inv ≫ (cup ▷ X.obj) := by
    have e : (X.obj ◁ cup) ≫ X.pass (Wd ⊗ W) = X.pass (𝟙_ _) ≫ (cup ▷ X.obj) := h
    first | rw [X.tensor, X.unit] at e | (rw [X.tensor] at e; dsimp only at e; rw [X.unit] at e)
    rw [e]
    simp
  exact congrArg InducedCategory.Hom.hom h2

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A unit passed literally by a detector is flipped by its passage.** -/
theorem objNatural_ofUnit_of_unitFlip {X : DetectorPassage d} {e : 𝟙_ C ⟶ X.obj} {T : C} (h : X.UnitFlip e T) :
    ObjNatural (Passage.ofUnit T) (X.passAt T) e := by
  unfold ObjNatural
  change (e ▷ T) ≫ X.pass T = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ (T ◁ e)
  have h' : (λ_ T).inv ≫ (e ▷ T) ≫ X.pass T = (ρ_ T).inv ≫ (T ◁ e) := h
  calc (e ▷ T) ≫ X.pass T = (λ_ T).hom ≫ ((λ_ T).inv ≫ (e ▷ T) ≫ X.pass T) := by simp
    _ = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ (T ◁ e) := by rw [h', Category.assoc]

/-- **A map natural for two passages is natural after dividing by a nonzero scalar**: if `g = k • g₀`, `k ≠ 0`. -/
theorem objNatural_of_eq_smul {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {g g₀ : A ⟶ B} {k : ℂ}
    (hk : k ≠ 0) (hg : g = k • g₀) (h : ObjNatural p q g) : ObjNatural p q g₀ := by
  subst hg
  have h' := SymPlGH.Evaluation.Odd.Fine.objNatural_smul_of k⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at h'

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.Corec

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.BraidedN

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped RNatCell.Notation.HostR

without_info_trees
open scoped Notation.CentreN

without_info_trees
open scoped RNatCell.Notation.CentresOne

without_info_trees
open scoped Notation.CentreL

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HP " b:max => ((BraidedN).hostDetector.passAt (FreeMonoidalCategory.of (Sum.inl b)))

without_info_trees
open scoped Notation.M0

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => Detectors.Alpha.liftHostUnit₀ (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw (Vac) symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CHP" => cellHostPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw vacLaw symm

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))


/-- **The passage of the uncut host of the cell through a wire letter**, `W` (`false`) or `Wᵛ` (`true`), read in the
category of the letters. -/
def cellHostPass (b : Bool) :
    Structure.Passage (EDagC) (Detectors.Alpha.aread (LObj) (HostN).obj) ((ExtC).letter b) :=
  Detectors.Alpha.areadPassage (HP b)

set_option maxHeartbeats 910000 in
/-- **The passage of the host of the cell through a wire letter is actual**: it is the cable of the passages of the
two vacuum lifts (`cellHost_wire_lifts`), each actual. -/
theorem cellHostPass_actual (b : Bool) : ((CHP) b).map ∈ (EActC).actual := by
  have e : ((CHP) b).map = ((((Lifts) true).letterPassage b).tensorLeft (((Lifts) false).letterPassage b)).map :=
    cellHost_wire_lifts M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm b
  rw [e]
  exact ChainData.tensorLeft_actual (((Lifts) true).letterPassage_actual b) (((Lifts) false).letterPassage_actual b)

/-- **The passage of the host through a wire letter keeps the centre projection**, on the words. -/
theorem cellHostPass_centre_words (b : Bool) : ObjNatural (HP b) (HP b) (HostN).regular.loopProj :=
  cellCentre_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm (FreeMonoidalCategory.of (Sum.inl b))

/-- **The passage of the host of the cell through a wire letter keeps the centre projection.** -/
theorem cellHostPass_centre (b : Bool) : ObjNatural ((CHP) b) ((CHP) b) (HostN).regular.loopProj.hom :=
  Detectors.Alpha.objNatural_areadPassage
    (cellHostPass_centre_words M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw vacLaw symm b)

/-- The scale of the product of the host is nonzero. -/
theorem cellHostScaleMul_ne_zero :
    RangeClosure.k ((Vac) true).s * RangeClosure.k ((Vac) false).s ≠ 0 := by
  have h : ∀ p, RangeClosure.k ((Vac) p).s ≠ 0 := fun p => by
    change (((Real.sqrt ((Vac) p).s)⁻¹ : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr ((Vac) p).closure.pos).ne'
  exact mul_ne_zero (h true) (h false)

/-- The scale of the unit of the host is nonzero. -/
theorem cellHostScaleUnit_ne_zero :
    RangeClosure.k' ((Vac) true).s * RangeClosure.k' ((Vac) false).s ≠ 0 := by
  have h : ∀ p, RangeClosure.k' ((Vac) p).s ≠ 0 := fun p => by
    change ((Real.sqrt ((Vac) p).s : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr ((Vac) p).closure.pos).ne'
  exact mul_ne_zero (h true) (h false)

/-- **The passage of the host through a wire letter passes the unscaled product of the host**, on the words. -/
theorem cellHostPass_mul₀_words (b : Bool) : ObjNatural ((HP b).tensorLeft (HP b)) (HP b) (M0) :=
  objNatural_of_eq_smul (cellHostScaleMul_ne_zero M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHost_mul_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw
      symm)
    (cellHost_wire_mulFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw symm (Sum.inl b))

/-- **The passage of the host of the cell through a wire letter passes the unscaled product of the code of the
centre** `(Z ⊗ Z) m₀ Z`. -/
theorem cellHostPass_centreMul₀ (b : Bool) :
    ObjNatural (((CHP) b).tensorLeft ((CHP) b)) ((CHP) b) ((HostN).centreMul₀ (M0)).hom := by
  have hZ := cellHostPass_centre_words M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw vacLaw symm b
  have hm := cellHostPass_mul₀_words M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw vacLaw symm b
  exact Detectors.Alpha.objNatural_areadPassage (ObjNatural.comp (ObjNatural.tensor hZ hZ) (ObjNatural.comp hm hZ))

set_option maxHeartbeats 240000 in
/-- **The passage of the host of the cell through a wire letter flips the unscaled unit of the host.** -/
theorem cellHostPass_unit₀ (b : Bool) :
    ObjNatural (Passage.ofUnit ((ExtC).letter b)) ((CHP) b) (U0).hom :=
  Detectors.Alpha.objNatural_areadPassage (objNatural_of_eq_smul (cellHostScaleUnit_ne_zero M xfer O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side) (side := id)
      (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
      (Hut) vacLaw (Vac) symm)
    (objNatural_ofUnit_of_unitFlip
      (cellHost_wire_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw vacLaw symm (Sum.inl b))))

/-- **The passage of the host of the cell through `Wᵛ` is the genuine mate of the passage through `W`**: the strands
pass the cup of the wires literally (`cupWW_natural`), hence so does their cable. -/
theorem cellHostPass_mate : Chains.CupPasses (ExtC).cup ((CHP) false) ((CHP) true) :=
  Detectors.Alpha.cupPasses_areadPassage (BraidedN).hostDetector
    ((BraidedN).hostDetector_natural (fun p => Detectors.Alpha.cupWW_natural (D := ExtC) (S := (ExtC).side)
      (side := id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts)
      (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw p))

end SymPlGH.Evaluation.Odd.Record
