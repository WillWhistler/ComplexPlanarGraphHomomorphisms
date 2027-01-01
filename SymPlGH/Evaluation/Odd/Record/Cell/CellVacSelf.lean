module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-passage of the whole lift at the cell (Lemma 15.16)

Section 15 (every crossing intertwines the passages through `W` and `Wᵛ`; the braid identity
by the naturality at each other's passages), Lemma 15.16 (the anchor rule, for the passage of a neutral lift;
the vacuum `C_0 = A_0 ⊗_τ D_0` of the two vacua; the words of total grade zero
with their crossings lie in the symmetric family, and the passage of such a word through `C` is the cable of the
fine passages), Lemma 15.17 (the half-passages of the whole lift through `V` and `Vᵛ`).

The crossings natural for the passages through `W` and `Wᵛ` are those of the symmetric family of Section 15, generated
by the total-zero lifts: the anchor rule Lemma 15.16, which makes a crossing natural for these passages, concerns the
passage of a neutral object. At the cell the self-passage of the whole lift is the cable of the crossings of the two
vacuum lifts through each other's realizations: the self-passage of the twisted vacuum over the realized alphabet
(`cellLastHostN`, Lemma 15.16), read in the bimodules.

* `ReadWords.readPassage`, `Detectors.Alpha.areadPassage`: a passage of words read in the category of the letters;
  maps natural for passages of words stay natural (`ReadWords.objNatural_readPassage`,
  `Detectors.Alpha.objNatural_areadPassage`);
* `Detectors.DetectorPassage.objNatural_selfPass`: the passage of a detector through itself intertwines its passages
  through an object for which the detector is natural;
* `Detectors.selfConj`: a self-passage carried along a map, `(φ^* ⊗ φ^*) c (φ ⊗ φ)`; it stays self-adjoint, an
  involution along a unitary map, and natural for the products of passages intertwined by `φ`
  (`selfConj_adjoint`, `selfConj_invol`, `objNatural_selfConj`);
* `Detectors.Alpha.liftStrand_pass_wire`: the strand of a lift passes a letter `W` or `Wᵛ` by the passage of the lift;
* `cellVacHostIso`: **the identification of the twisted vacuum at the cell with the whole lift**: the inclusions of the
  letters of the two vacuum lifts into their probes, followed by the adjoint of the inclusion of the whole lift
  `cellVacObjU` into the host `Q ⊗ P`; it is unitary (`cellVacHostIso_iso`, `cellVacHostIso_coiso`);
* `cellVacHostPass`: the passages of the twisted vacuum through the letters `W` and `Wᵛ` (the cables of the strands of
  the two lifts), read in the bimodules; the identification carries them to the half-passages of the whole lift
  (`cellVacHostIso_naturalW`, `cellVacHostIso_naturalWd`);
* `cellVacHostSelf`: the self-passage of the twisted vacuum read in the bimodules (`cellLastHostN_self_map`),
  self-adjoint, an involution and natural for the passages through the letters of the wires
  (`cellVacHostSelf_adjoint`, `cellVacHostSelf_invol`, `cellVacHostSelf_natural`);
* `cellVacSelfU`: **the self-passage of the whole lift at the cell**, the self-passage of the twisted vacuum carried by
  the identification (`cellVacSelfU_eq`); it is self-adjoint and an involution (`cellVacSelfU_adjoint`,
  `cellVacSelfU_invol`);
* `cellVacSelfU_naturalW`, `cellVacSelfU_naturalWd`: **the self-passage intertwines the passages of the whole lift
  through `W` and `Wᵛ`** (Section 15), from the braid relations of the strands of the two lifts.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Passages of words read in the category of the letters -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {read : L → C}

/-- **A passage of words read in the category of the letters.** -/
def readPassage {A Z : Words read} (p : Passage (dagger read d) A Z) :
    Passage d (Words.real read A) (Words.real read Z) where
  map := p.map.hom
  unitary_left := by have h := congrArg InducedCategory.Hom.hom p.unitary_left; exact h
  unitary_right := by have h := congrArg InducedCategory.Hom.hom p.unitary_right; exact h

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {f : L → C}

/-- **A passage of words over an alphabet read in the category of the letters.** -/
def areadPassage {A Z : AWords f} (p : Passage (AWords.dagger d f) A Z) : Passage d (aread f A) (aread f Z) where
  map := p.map.hom
  unitary_left := by have h := congrArg InducedCategory.Hom.hom p.unitary_left; exact h
  unitary_right := by have h := congrArg InducedCategory.Hom.hom p.unitary_right; exact h

/-- **A map natural for two passages of words over an alphabet is natural for the passages read in the category of
the letters.** -/
theorem objNatural_areadPassage {A B Z : AWords f} {p : Passage (AWords.dagger d f) A Z}
    {q : Passage (AWords.dagger d f) B Z} {g : A ⟶ B} (h : ObjNatural p q g) :
    ObjNatural (areadPassage p) (areadPassage q) g.hom := by
  have h' := congrArg InducedCategory.Hom.hom h
  exact h'

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The passage of a detector through itself -/

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The passage of a detector through an object, as a passage. -/
def passAt (X : DetectorPassage d) (T : C) : SymPlGH.Evaluation.Odd.Structure.Passage d X.obj T :=
  ⟨X.pass T, X.unitary' T, X.unitary T⟩

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

/-! ### A self-passage carried along a unitary map -/

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A self-passage carried along a map** `φ : H → U`: `(φ^* ⊗ φ^*) c (φ ⊗ φ)` on `U U`. -/
def selfConj (d : MonoidalDagger C) {H U : C} (φ : H ⟶ U) (c : H ⊗ H ⟶ H ⊗ H) : U ⊗ U ⟶ U ⊗ U :=
  (d.adjoint φ ⊗ₘ d.adjoint φ) ≫ c ≫ (φ ⊗ₘ φ)

end SymPlGH.Evaluation.Odd.Detectors

/-! ### The strands of the lifts through the letters of the wires -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The self-passage of the whole lift at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped RNatCell.Notation.BraidedN

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped RNatCell.Notation.VacU

without_info_trees
open scoped RNatCell.Notation.IotaU

without_info_trees
open scoped RNatCell.Notation.PassW

without_info_trees
open scoped RNatCell.Notation.PassWd

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Phi" => cellVacHostIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HPass" => cellVacHostPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HSelf" => cellVacHostSelf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw symm

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SelfU" => cellVacSelfU M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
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

/-! #### The identification of the twisted vacuum with the whole lift -/

/-- **The identification of the twisted vacuum at the cell with the whole lift** (Lemmas 15.16 and 15.17): the
letters of the two vacuum lifts `A_0` (the mirror probe at `l₀`) and `D_0` (the left probe at `r₀`), included into
their probes, followed by the adjoint of the inclusion of the whole lift into the host `Q ⊗ P`. -/
def cellVacHostIso :=
  ((IncC true).hom ⊗ₘ (IncC false).hom) ≫ BimCat.adj (IotaU)

/-! #### The passages of the twisted vacuum through the letters of the wires -/

/-- **The passage of the twisted vacuum through the letter `W` (`false`) or `Wᵛ` (`true`)**, read in the bimodules: the
cable of the strands of the two vacuum lifts through the letter, the strand of `D_0` passing first
(Lemmas 15.16 and 15.17). -/
def cellVacHostPass (b : Bool) :=
  ReadWords.readPassage (Detectors.Alpha.areadPassage ((BraidedN).hostDetector.passAt (FreeMonoidalCategory.of
    (Sum.inl b))))

/-- The chain of the mirror probe on the words with the projection letters, read in the bimodules. -/
theorem cellExtSide_toW_true :
    (((ExtC).side true).letterPassage false).map.hom = ((Pre).toShores.sh true).S.chainPassage.map := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-- The chain of the left probe on the words with the projection letters, read in the bimodules. -/
theorem cellExtSide_toW_false :
    (((ExtC).side false).letterPassage false).map.hom = ((Pre).toShores.sh false).S.chainPassage.map := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-- The genuine mate of the chain of the mirror probe on the words with the projection letters, read in the
bimodules. -/
theorem cellExtSide_toWd_true :
    (((ExtC).side true).letterPassage true).map.hom = ((Pre).toShores.sh true).S.matePassage.map := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-- The genuine mate of the chain of the left probe on the words with the projection letters, read in the
bimodules. -/
theorem cellExtSide_toWd_false :
    (((ExtC).side false).letterPassage true).map.hom = ((Pre).toShores.sh false).S.matePassage.map := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-! #### The self-passage of the whole lift -/

/-- The self-passage of the twisted vacuum at the cell is the cable of the strands of the two vacuum lifts through the
host (Lemma 15.16). -/
theorem cellLastHostN_self_map : (HostN).self.map = (BraidedN).hostCable.map := by
  show ((BraidedN).vacuumPassage (cellLastStrandsSymm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)).self.map = _
  exact BraidedStrands.vacuumPassage_self _ _

/-- **The self-passage of the twisted vacuum at the cell, read in the bimodules** (Lemma 15.16): the cable of the
crossings of the two vacuum lifts through each other's realizations. -/
def cellVacHostSelf := (BraidedN).hostCable.map.hom.hom

/-- **The self-passage of the whole lift at the cell** (Lemma 15.16): the self-passage of the twisted
vacuum `A_0 ⊗_τ D_0` (`cellLastHostN_self_map`), the cable of the crossings of the two vacuum lifts through each
other's realizations, carried to the whole lift by the identification. -/
def cellVacSelfU : (VacU) ⊗ (VacU) ⟶ (VacU) ⊗ (VacU) :=
  Detectors.selfConj BimCat.bimMonoidalDagger (Phi) (HSelf)

end SymPlGH.Evaluation.Odd.Record
