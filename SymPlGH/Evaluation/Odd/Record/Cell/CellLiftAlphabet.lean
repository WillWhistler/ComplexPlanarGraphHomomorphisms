module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLift
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusSplit
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized alphabet of the vacuum lifts of a cell (Section 15)

Lemma 15.16 (the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum projection, with
its passages), Lemma 15.16 (the anchored realizations: the probes realized by their units, the lifts by their
inclusions), Lemma 15.17 (the vacua of the two probes) and Lemma 15.16 (the
rows of the vacuum).

At the matrices `M : ShoreMatrices`, a `FineCodeData` `d` with both charts of `M`, on a joint old opening, on the chain
datum of a cell `c` with the projection letters (`famExt`):

* `famVacE_unit`, `famVacE_exposed`, `famVacE_vacuum`: the unit, exposed and vacuum rows of the vacuum of every probe on
  the words with the projection letters, with the size `famVacScale` of the vacuum block;
* `famVacLift_fix`: the projection of the vacuum lift of every shore fixes the tensor of units;
* `cellLiftSide`, `cellLift`: the two probes of the cell, the mirror probe at `c.1` (`true`) and the left probe at
  `c.2` (`false`), and their one-letter vacuum lifts; `cellLift_fix`: the projection of each lift fixes the tensor of
  units;
* `cellLiftAlphabet`, `cellLiftFamily`: the realized alphabet of the wires, the probes of all the shores and the two
  vacuum lifts, and the detector family of the two lifts under the anchor rule of Lemma 15.16 for the vacuum lifts
  (`vacLaw`);
* `Detectors.Alpha.wordChain_rangeClosure`: a projection of the probe of a side with the unit, exposed and vacuum rows
  is a closed projection of its word chain in the words over the alphabet.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The tensor of units of the first power of a probe is fixed by an endomorphism of the probe fixing the unit. -/
theorem unitPow_one_whiskerRight {D : ChainData d act} (s : D.ProbeSide) {E : s.probe.obj ⟶ s.probe.obj}
    (hE : s.probe.unit ≫ E = s.probe.unit) : s.unitPow 1 ≫ (E ▷ 𝟙_ C) = s.unitPow 1 := by
  change ((λ_ _).inv ≫ (s.probe.unit ⊗ₘ 𝟙 _)) ≫ (E ▷ 𝟙_ C) = (λ_ _).inv ≫ (s.probe.unit ⊗ₘ 𝟙 _)
  rw [Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, hE, Category.id_comp]

/-- **A closed projection of the probe of a side, on its letter** in the words over the alphabet of the lifts: the
unit, exposed and vacuum rows of the projection on the probe give a closed projection of the word chain. -/
theorem wordChain_rangeClosure {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
    {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x))) (b : Pk)
    {E : (S b).probe.obj ⟶ (S b).probe.obj} {c : ℝ} {s : ℂ} (hc : (c : ℂ) = s) (idem : E ≫ E = E)
    (sa : d.adjoint E = E) (unit : (S b).probe.unit ≫ E = (S b).probe.unit)
    (exposed : d.adjoint (S b).probe.mul ≫ (E ▷ (S b).probe.obj) ≫ (S b).probe.mul = s • 𝟙 _)
    (vac : d.adjoint (S b).probe.mul ≫ (E ⊗ₘ E) ≫ (S b).probe.mul = s • E) (pos : 0 < c)
    (faithful : ∀ {U V : AWords (lobj X)} (f : U ⟶ V), f ≫ (AWords.dagger d (lobj X)).adjoint f = 0 → f = 0) :
    RangeClosure (wordChain X b) (InducedCategory.homMk E) c := by
  subst hc
  exact RangeClosure.of_rows (InducedCategory.hom_ext idem) (InducedCategory.hom_ext sa)
    (InducedCategory.hom_ext unit) (InducedCategory.hom_ext exposed) (InducedCategory.hom_ext vac) pos faithful

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
open scoped Notation.EDag

without_info_trees
open scoped Notation.EAct

without_info_trees
set_option hygiene false in
local notation "Ext" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c

without_info_trees
set_option hygiene false in
local notation "Sides" => famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c

without_info_trees
set_option hygiene false in
local notation "VacE" => famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c

without_info_trees
set_option hygiene false in
local notation "VacLift" => famVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c

without_info_trees
set_option hygiene false in
local notation "UReal" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c

/-! ### The rows of the vacuum of every probe -/

/-- **The vacuum of every probe fixes the unit of the probe**, on the words with the projection letters. -/
theorem famVacE_unit : ∀ k, ((Sides) k).probe.unit ≫ (VacE) k = ((Sides) k).probe.unit
  | .inl j => by
    have h := M.leftSide.probeVac_unit (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _) = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact h
  | .inr l => by
    have h := M.rightSide.probeVac_unit (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1
      pRv (M.outerFamily.sort_slotAt false l)
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _) = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact h

/-! ### The realized alphabet of the vacuum lifts of the cell -/

/-- **The two probes of the cell** `c`: the mirror probe at the slot `c.1` (`true`, the probe `Q`) and the left probe at
the slot `c.2` (`false`, the probe `P`). -/
def cellLiftSide : Bool → Fin (M.outerFamily.slotCount O.sort true) ⊕ Fin (M.outerFamily.slotCount O.sort false)
  | true => .inr c.1
  | false => .inl c.2

without_info_trees
set_option hygiene false in
local notation "Side" => cellLiftSide M O c

/-- **The vacuum lifts of the two probes of the cell** (Lemma 15.16 with `B` one letter, Lemma 15.17). -/
noncomputable abbrev cellLift (x : Bool) :=
  famVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c (cellLiftSide M O c x)

without_info_trees
set_option hygiene false in
local notation "Lifts" => cellLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c

/-- **The projection of the vacuum lift of every shore fixes the tensor of units** (Section 15): the vacuum of the probe
fixes its unit (`famVacE_unit`). -/
theorem famVacLift_fix (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((Sides) k).unitPow ((VacLift) k).n ≫ ((VacLift) k).proj = ((Sides) k).unitPow ((VacLift) k).n := by
  simp only [famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c k]
  exact Detectors.Alpha.unitPow_one_whiskerRight _
    (famVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c k)

set_option hygiene false in
local notation "LObj" => Detectors.Alpha.lobj (D := famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
  conj keep roots hw c) (S := famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c)
  (side := cellLiftSide M O c)
  (cellLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c)

variable (vacLaw : ∀ k, Detectors.Alpha.AnchorLaw ((VacLift) k).wordPassage)

end SymPlGH.Evaluation.Odd.Record
