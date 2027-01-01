module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftPairs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightPairs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamPadding
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftsActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the lifts at the cell positions read at the frame of the cell (Section 44)

Lemma 15.16 (the lift of `P_B B` is the range of the projection that `P_B` induces on the corresponding word in `P`),
Lemma 15.16: at an outer opening whose last two slots carry the cell `(l₀, r₀)`, the shores of the family at the slots
of the cell (the left shore `inl r₀`, the mirror shore `inr l₀`) are the shores of the cell, so the passages of their
probes and lifts are supported actual maps over the members opened by the slots before the last two, on the ranges of
the letters of the cell.

* `chainWordRange`, `rangeActual_cablePassage`, `powerRange`, `rangeActual_powerPassage`, `rangeActual_liftLetter`,
  `rangeActual_liftWord`: the ranges of the words of a chain datum and of the powers of a probe, and the cables of
  range-actual passages through them;
* `rangeActual_probeCross`, `rangeActual_inverseLetters`: the two passages of a probe through a realized lift are
  range-actual when the realizations and the passages through the realization words are;
* `famCellLetterRange`, `famCellProbeRangeL`, `famCellProbeRangeR`: the ranges of the letters `W`, `Wᵛ` and of the
  probes at the cell, on the words of the family;
* `fam_cell_letter_l`, `fam_cell_letter_r`, `fam_cell_word_l`, `fam_cell_word_r`: **the passages of the probes of the shores of
  the family at the cell through the letters and through every word in the wire are range-actual over the members
  opened by the slots before the last two** (`rangeActual_chain_of`, `rangeActual_mate_of` at the cell, with the
  chains of the family at the slots of the cell, `famChain_hom`, `famChainR_hom`);
* `famCellLiftProjL`, `fam_cell_lift_proj_r`: the projections of the total-zero lifts at the slots of the cell are
  range-actual, as descents of the cuts of the opened total-zero pairs;
* `famCellLiftDataL`, `famCellLiftDataR`, `fam_cell_incl_l`, `fam_cell_incl_r`, `fam_cell_lift_word_l`, `fam_cell_lift_word_r`: the
  ranges of these lifts as range letters at the cell, with range-actual inclusions and word passages;
* `fam_cell_real_l`, `fam_cell_real_r`, `fam_cell_pow_incl_l`, `fam_cell_pow_incl_r`, `fam_cell_lincl_l`, `fam_cell_lincl_r`: the
  realizations of the probes, of their squares and of the lifts are range-actual at the cell.

The statements are indexed by a shore equal to a slot of the cell (`k = inl r₀`, `k = inr l₀`), so that they apply to
every expression of that shore, in particular to `ofLex (toLex k)` in the lexicographic indexing of the lifts.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

section CableRange

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {B : L → BimCat F} {act : ActualClass (ReadWords.dagger B (BimCat.bimMonoidalDagger (F := F)))}
  (D : ChainData (ReadWords.dagger B (BimCat.bimMonoidalDagger (F := F))) act)
  {L₀ : Type} {read₀ : L₀ → BimCat F} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  (rL : ∀ b, ReadWords.RangeLetterData act₀ (Words.real B (D.letter b)))

/-- **The ranges of the words in the wire of a chain datum**, the products of ranges of their letters. -/
def chainWordRange : ∀ T : List Bool, ReadWords.RangeLetterData act₀ (Words.real B (D.wordObj T))
  | [] => rangeUnit _
  | b :: T => rangeTensor _ (rL b) (chainWordRange T)

/-- **A passage cabled from range-actual passages through the letters is range-actual through every word**, between
the products of the ranges. -/
theorem rangeActual_cablePassage {A : ReadWords.Words B} (rA : ReadWords.RangeLetterData act₀ (Words.real B A))
    (p : ∀ b, Passage (ReadWords.dagger B (BimCat.bimMonoidalDagger (F := F))) A (D.letter b))
    (hp : ∀ b, RangeActual act₀ (rangeTensor _ rA (rL b)) (rangeTensor _ (rL b) rA) (p b).map.hom) :
    ∀ T : List Bool, RangeActual act₀ (rangeTensor _ rA (chainWordRange D rL T))
      (rangeTensor _ (chainWordRange D rL T) rA) (D.cablePassage p T).map.hom
  | [] => by
    change RangeActual _ _ _ ((ρ_ _).hom ≫ (λ_ _).inv)
    exact (RangeActual.rightUnitor_hom _).comp (RangeActual.leftUnitor_inv _)
  | b :: T => by
    have ih := rangeActual_cablePassage rA p hp T
    change RangeActual _ _ _ ((α_ _ _ _).inv ≫ ((p b).map.hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (D.cablePassage p T).map.hom) ≫ (α_ _ _ _).inv)
    exact (RangeActual.assoc_inv rA (rL b) (chainWordRange D rL T)).comp (((hp b).whiskerRight _).comp
      ((RangeActual.assoc_hom (rL b) rA (chainWordRange D rL T)).comp ((RangeActual.whiskerLeft (rL b) ih).comp
        (RangeActual.assoc_inv (rL b) (chainWordRange D rL T) rA))))

without_info_trees
variable {D} (s : D.ProbeSide) (rP : ReadWords.RangeLetterData act₀ (Words.real B s.probe.obj))

/-- **The ranges of the powers `Pⁿ` of a probe**, the products of the ranges of the probe. -/
def powerRange : ∀ n : ℕ, ReadWords.RangeLetterData act₀ (Words.real B (s.power n))
  | 0 => rangeUnit _
  | n + 1 => rangeTensor _ rP (powerRange n)

without_info_trees
variable (hp : ∀ b, RangeActual act₀ (rangeTensor _ rP (rL b)) (rangeTensor _ (rL b) rP) (s.letterPassage b).map.hom)

include hp in
/-- **The passages of the powers of a probe through a letter are range-actual** when those of the probe are. -/
theorem rangeActual_powerPassage (b : Bool) :
    ∀ n : ℕ, RangeActual act₀ (rangeTensor _ (powerRange s rP n) (rL b)) (rangeTensor _ (rL b) (powerRange s rP n))
      (s.powerPassage b n).map.hom
  | 0 => by
    change RangeActual _ _ _ ((λ_ _).hom ≫ (ρ_ _).inv)
    exact (RangeActual.leftUnitor_hom _).comp (RangeActual.rightUnitor_inv _)
  | n + 1 => by
    have ih := rangeActual_powerPassage b n
    change RangeActual _ _ _ ((α_ _ _ _).hom ≫ (_ ◁ (s.powerPassage b n).map.hom) ≫ (α_ _ _ _).inv ≫
      ((s.letterPassage b).map.hom ▷ _) ≫ (α_ _ _ _).hom)
    exact (RangeActual.assoc_hom rP (powerRange s rP n) (rL b)).comp ((RangeActual.whiskerLeft rP ih).comp
      ((RangeActual.assoc_inv rP (rL b) (powerRange s rP n)).comp (((hp b).whiskerRight _).comp
        (RangeActual.assoc_hom (rL b) rP (powerRange s rP n)))))

include hp in
/-- **The passages of a lift through the letters are range-actual** when its inclusion into the power of the probe is:
the compressions of the passages of the power. -/
theorem rangeActual_liftLetter (X : Detectors.TotalZeroLift s)
    (rX : ReadWords.RangeLetterData act₀ (Words.real B X.range))
    (hincl : RangeActual act₀ rX (powerRange s rP X.n) X.incl.hom) (b : Bool) :
    RangeActual act₀ (rangeTensor _ rX (rL b)) (rangeTensor _ (rL b) rX) (X.letterPassage b).map.hom := by
  change RangeActual _ _ _ ((X.incl.hom ▷ _) ≫ (s.powerPassage b X.n).map.hom ≫
    (_ ◁ BimCat.bimMonoidalDagger.adjoint X.incl.hom))
  exact (hincl.whiskerRight (rL b)).comp ((rangeActual_powerPassage rL s rP hp b X.n).comp
    (RangeActual.whiskerLeft (rL b) hincl.adjoint))

include hp in
/-- **The passages of a lift through every word in the wire are range-actual** when its inclusion into the power of
the probe is (`rangeActual_cablePassage` of `rangeActual_liftLetter`). -/
theorem rangeActual_liftWord (X : Detectors.TotalZeroLift s)
    (rX : ReadWords.RangeLetterData act₀ (Words.real B X.range))
    (hincl : RangeActual act₀ rX (powerRange s rP X.n) X.incl.hom) (T : List Bool) :
    RangeActual act₀ (rangeTensor _ rX (chainWordRange D rL T)) (rangeTensor _ (chainWordRange D rL T) rX)
      (X.wordPassage T).map.hom :=
  rangeActual_cablePassage D rL rX X.letterPassage (rangeActual_liftLetter rL s rP hp X rX hincl) T

end CableRange

section CrossRange

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {B : L → BimCat F} {act : ActualClass (ReadWords.dagger B (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger B (BimCat.bimMonoidalDagger (F := F))) act}
  {L₀ : Type} {read₀ : L₀ → BimCat F} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (real : ∀ b, Detectors.ProbeRealization D (S b))
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, Detectors.TotalZeroLift (S (side x)))

/-- **The passage of a probe through a realized lift is range-actual** when the realization of the lift and the passage
of the probe through its realization word are. -/
theorem rangeActual_probeCross (a : Pk) (y : Ξ) {rA : ReadWords.RangeLetterData act₀ (Words.real B (S a).probe.obj)}
    {rY : ReadWords.RangeLetterData act₀ (Words.real B (X y).range)}
    {rWd : ReadWords.RangeLetterData act₀
      (Words.real B (D.wordObj (Detectors.Alpha.lword real X (.inr (.inr y)))))}
    (hlincl : RangeActual act₀ rY rWd (Detectors.Alpha.lincl real X (.inr (.inr y))).hom)
    (hw : RangeActual act₀ (rangeTensor _ rA rWd) (rangeTensor _ rWd rA)
      (D.probeWordPassage (S a) (Detectors.Alpha.lword real X (.inr (.inr y)))).map.hom) :
    RangeActual act₀ (rangeTensor _ rA rY) (rangeTensor _ rY rA) (Detectors.Alpha.probeCross real X a y).hom := by
  change RangeActual _ _ _ ((_ ◁ (Detectors.Alpha.lincl real X (.inr (.inr y))).hom) ≫
    (D.probeWordPassage (S a) (Detectors.Alpha.lword real X (.inr (.inr y)))).map.hom ≫
    (BimCat.bimMonoidalDagger.adjoint (Detectors.Alpha.lincl real X (.inr (.inr y))).hom ▷ _))
  exact (RangeActual.whiskerLeft rA hlincl).comp (hw.comp (hlincl.adjoint.whiskerRight rA))

without_info_trees
variable (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ (ReadWords.Words B)) (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, Detectors.Alpha.AnchorLaw (X x).wordPassage)

/-- **The inverse of the passage of a lift through a realized probe is range-actual** when the realization of the
probe and the passage of the lift through the realization word of the probe are. -/
theorem rangeActual_inverseLetters (y : Ξ) (a : Pk) {rA : ReadWords.RangeLetterData act₀ (Words.real B (S a).probe.obj)}
    {rY : ReadWords.RangeLetterData act₀ (Words.real B (X y).range)}
    {rWd : ReadWords.RangeLetterData act₀ (Words.real B (D.wordObj (real a).word))}
    (hreal : RangeActual act₀ rA rWd (real a).incl.hom)
    (hlw : RangeActual act₀ (rangeTensor _ rY rWd) (rangeTensor _ rWd rY) ((X y).wordPassage (real a).word).map.hom) :
    RangeActual act₀ (rangeTensor _ rA rY) (rangeTensor _ rY rA)
      (Detectors.Passage.inverse ((Detectors.Alpha.liftFamily real ru X hru fix hut law).letters y
        (.inr (.inl a)))).map.hom := by
  change RangeActual _ _ _ (BimCat.bimMonoidalDagger.adjoint ((_ ◁ (real a).incl.hom) ≫
    ((X y).wordPassage (real a).word).map.hom ≫ (BimCat.bimMonoidalDagger.adjoint (real a).incl.hom ▷ _)))
  exact ((RangeActual.whiskerLeft rY hreal).comp (hlw.comp (hreal.adjoint.whiskerRight rY))).adjoint

end CrossRange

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

without_info_trees
open scoped Notation.LIn

without_info_trees
open scoped Notation.RIn

/-! ### The ranges of the words in the wire -/

/-- **The ranges of the letters `W`, `Wᵛ` of the wire at the cell**, on the words of the family. -/
def famCellLetterRange : ∀ b : Bool, ReadWords.RangeLetterData (actc) ((EReal) ((Ext).letter b))
  | false => (rlc) .W
  | true => (rlc) .Wd

without_info_trees
open scoped Notation.rL

without_info_trees
open scoped Notation.rW

/-! ### The ranges of the probes at the slots of the cell

The statements below are indexed by a shore `k` equal to the slot of the cell, so that they apply verbatim to every
expression of that shore (in particular `ofLex (toLex k)` in the lexicographic indexing of the lifts). -/

/-- **The range of the left probe of the family at the slot `r₀`** at the cell, on the words of the family. -/
def famCellProbeRangeL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) k).probe.obj) := by
  subst hk
  exact (rlc) (.P false)

/-- **The range of the mirror probe of the family at the slot `l₀`** at the cell, on the words of the family. -/
def famCellProbeRangeR (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) k).probe.obj) := by
  subst hk
  exact (rlc) (.P true)

without_info_trees
open scoped Notation.rPL

without_info_trees
open scoped Notation.rPR

/-! ### The passages of the probes through the letters and the words -/

/-- **The passages of the left probe of the family at the slot `r₀` through `W`, `Wᵛ` are range-actual at the cell**:
the chain and its genuine mate of the shore of the cell (`rangeActual_chain_of`, `rangeActual_mate_of`). -/
theorem fam_cell_letter_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) (b : Bool) :
    RangeActual (actc) (rangeTensor _ ((rPL) k hk) ((rL) b)) (rangeTensor _ ((rL) b) ((rPL) k hk))
      (((Sides) k).letterPassage b).map.hom := by
  subst hk
  cases b
  · exact (rangeActual_chain_of (rlc) false
      (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)).congr
      (famChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀).symm
  · exact (rangeActual_mate_of (rlc) false
      (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (mem_rangeLetterAct_of_transport _ (LIn).wire_cup) (mem_rangeLetterAct_of_transport _ (LIn).wire_cap)).congr
      (famMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀).symm

/-- **The passages of the mirror probe of the family at the slot `l₀` through `W`, `Wᵛ` are range-actual at the
cell**: the chain of the split `u^* ι` and its genuine mate (`rangeActual_chain_of`, `rangeActual_mate_of`). -/
theorem fam_cell_letter_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) (b : Bool) :
    RangeActual (actc) (rangeTensor _ ((rPR) k hk) ((rL) b)) (rangeTensor _ ((rL) b) ((rPR) k hk))
      (((Sides) k).letterPassage b).map.hom := by
  subst hk
  cases b
  · exact (rangeActual_chain_of (rlc) true
      (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)).congr
      (famChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀).symm
  · exact (rangeActual_mate_of (rlc) true
      (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (mem_rangeLetterAct_of_transport _ (LIn).wire_cup) (mem_rangeLetterAct_of_transport _ (LIn).wire_cap)).congr
      (famMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀).symm

/-- **The passage of the left probe of the family at the slot `r₀` through every word in the wire is range-actual at
the cell**: the cable of the passages through the letters (`fam_cell_letter_l`). -/
theorem fam_cell_word_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) (T : List Bool) :
    RangeActual (actc) (rangeTensor _ ((rPL) k hk) ((rW) T)) (rangeTensor _ ((rW) T) ((rPL) k hk))
      ((Ext).probeWordPassage ((Sides) k) T).map.hom :=
  rangeActual_cablePassage (Ext) (rL) ((rPL) k hk) ((Sides) k).letterPassage
    (fam_cell_letter_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ k hk) T

/-- **The passage of the mirror probe of the family at the slot `l₀` through every word in the wire is range-actual at
the cell** (`fam_cell_letter_r`). -/
theorem fam_cell_word_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) (T : List Bool) :
    RangeActual (actc) (rangeTensor _ ((rPR) k hk) ((rW) T)) (rangeTensor _ ((rW) T) ((rPR) k hk))
      ((Ext).probeWordPassage ((Sides) k) T).map.hom :=
  rangeActual_cablePassage (Ext) (rL) ((rPR) k hk) ((Sides) k).letterPassage
    (fam_cell_letter_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ k hk) T

/-! ### The total-zero pairs at the cell -/

/-- **The opened total-zero pair `F(P_DD)` of the left shore is actual over the members opened by the slots before the
last two** (the base memberships of the opened class, `jointBase_cellOpenedAct`). -/
theorem cellRangeActual_openedPDDL (d : FineCodeData M.X S.charts.right S.charts.left) :
    RangeActual (actc)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp (M.leftPDD d).hom pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).wordHom
    (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (M.leftPDD d).hom (leftPDD_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr false) (c := Sum.inr false) (d := Sum.inr false)
    (M.leftPDD d).hom).symm h

/-- **The opened conjugate total-zero pair `F(P̄_DD)` of the mirror shore is actual over the members opened by the
slots before the last two.** -/
theorem cellRangeActual_openedPDDR (d : FineCodeData M.X S.charts.right S.charts.left) :
    RangeActual (actc)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp (M.rightPDD d).hom pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).wordHom
    (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (M.rightPDD d).hom (rightPDD_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) (d := Sum.inr true)
    (M.rightPDD d).hom).symm h

without_info_trees
variable (d : FineCodeData M.X S.charts.right S.charts.left)

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

without_info_trees
set_option hygiene false in
local notation "MapL" => Detectors.famCoordinates_map_inl (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

without_info_trees
set_option hygiene false in
local notation "MapR" => Detectors.famCoordinates_map_inr (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

without_info_trees
open scoped Notation.Actc

without_info_trees
open scoped RNatCell.Notation.hac

without_info_trees
open scoped RNatCell.Notation.hacR

/-- **The ranges of the square `P ⊗ (P ⊗ 𝟙)` of the probe of a shore of the cell.** -/
abbrev cellSquareRange (b : Bool) :
    ReadWords.RangeLetterData (actc) ((Shc).read (.P b) ⊗ ((Shc).read (.P b) ⊗ 𝟙_ (BimCat (cornerRefFrobenius hV)))) :=
  rangeTensor _ ((rlc) (.P b)) (rangeTensor _ ((rlc) (.P b)) (rangeUnit _))

without_info_trees
set_option hygiene false in
local notation "rPP" => cellSquareRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

/-- The ranges of the square of the left probe of the family at `r₀`, on the words of the family. -/
abbrev famCellSquareRangeL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    ReadWords.RangeLetterData (actc) ((EReal) (((Sides) k).power 2)) :=
  powerRange ((Sides) k) ((rPL) k hk) 2

/-- The ranges of the square of the mirror probe of the family at `l₀`, on the words of the family. -/
abbrev famCellSquareRangeR (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    ReadWords.RangeLetterData (actc) ((EReal) (((Sides) k).power 2)) :=
  powerRange ((Sides) k) ((rPR) k hk) 2

without_info_trees
set_option hygiene false in
local notation "rSqL" => famCellSquareRangeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "rSqR" => famCellSquareRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

set_option maxHeartbeats 2800000 in
/-- **The projection of the total-zero lift of the left shore at the slot `r₀` is range-actual at the cell**
(Lemma 15.16): the descent of the cut of the opened total-zero pair, over the members
opened by the slots before the last two. -/
theorem famCellLiftProjL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    RangeActual (actc) ((rSqL) k hk) ((rSqL) k hk) ((Lift) k).proj.hom := by
  subst hk
  change RangeActual (actc) ((rPP) false) ((rPP) false) ((Lift) (.inl r₀)).proj.hom
  have hcut : (InducedCategory.homMk (M.leftSide.cutPair O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true r₀) (M.leftPDD d).hom) :
      @Quiver.Hom (ReadWords.Words (Shc).read) _ (.tensor (.letter (.D false)) (.letter (.D false)))
        (.tensor (.letter (.D false)) (.letter (.D false)))) ∈ (Actc).actual :=
    mem_rangeLetterAct_of_transport _ ((LIn).cutPair_actual (M.leftPDD d).hom
      (cellRangeActual_openedPDDL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))
  have hdesc := transport_mem_of_rangeLetterAct
    (((Shc).liftProbe false).descend₂_actual (Actc) (hac).c (hac).ev (hac).ι hcut)
  have hproj : ((Lift) (.inl r₀)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapL r₀ (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl r₀))]
  exact (RangeActual.whiskerLeft _ (RangeActual.rightUnitor_hom _)).comp
    ((show RangeActual (actc) (rangeTensor _ ((rlc) (.P false)) ((rlc) (.P false)))
      (rangeTensor _ ((rlc) (.P false)) ((rlc) (.P false))) _ from hdesc).comp
      (RangeActual.whiskerLeft _ (RangeActual.rightUnitor_inv _)))

set_option maxHeartbeats 2800000 in
/-- **The projection of the total-zero lift of the mirror shore at the slot `l₀` is range-actual at the cell**: the
descent of the cut of the opened conjugate total-zero pair. -/
theorem fam_cell_lift_proj_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    RangeActual (actc) ((rSqR) k hk) ((rSqR) k hk) ((Lift) k).proj.hom := by
  subst hk
  change RangeActual (actc) ((rPP) true) ((rPP) true) ((Lift) (.inr l₀)).proj.hom
  have hcut : (InducedCategory.homMk (M.rightSide.cutPair O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false l₀) (M.rightPDD d).hom) :
      @Quiver.Hom (ReadWords.Words (Shc).read) _ (.tensor (.letter (.D true)) (.letter (.D true)))
        (.tensor (.letter (.D true)) (.letter (.D true)))) ∈ (Actc).actual :=
    mem_rangeLetterAct_of_transport _ ((RIn).cutPair_actual (M.rightPDD d).hom
      (cellRangeActual_openedPDDR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))
  have hdesc := transport_mem_of_rangeLetterAct
    (((Shc).liftProbe true).descend₂_actual (Actc) (hacR).c (hacR).ev (hacR).ι hcut)
  have hproj : ((Lift) (.inr l₀)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  rw [hproj, MapR l₀ (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l₀))]
  exact (RangeActual.whiskerLeft _ (RangeActual.rightUnitor_hom _)).comp
    ((show RangeActual (actc) (rangeTensor _ ((rlc) (.P true)) ((rlc) (.P true)))
      (rangeTensor _ ((rlc) (.P true)) ((rlc) (.P true))) _ from hdesc).comp
      (RangeActual.whiskerLeft _ (RangeActual.rightUnitor_inv _)))

/-! ### The ranges of the lifts at the cell -/

/-- **The range of the total-zero lift of the left shore at the slot `r₀` as a range letter at the cell**, with its
range-actual inclusion into the square of the probe: the range of its range-actual projection on the square
(`rangeLetter_ofRangeActual`, `RangeActual.rangeι`). -/
def famCellLiftDataL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    Σ' rT : ReadWords.RangeLetterData (actc) ((EReal) ((Lift) k).range),
      RangeActual (actc) rT ((rSqL) k hk) ((Lift) k).incl.hom :=
  ⟨rangeLetter_ofRangeActual ((rSqL) k hk) ((Lift) k).incl.hom (congrArg InducedCategory.Hom.hom ((Lift) k).incl_iso)
    (famCellLiftProjL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d k
      hk), RangeActual.rangeι _ _ _ _⟩

/-- **The range of the total-zero lift of the mirror shore at the slot `l₀` as a range letter at the cell**, with its
range-actual inclusion into the square of the probe. -/
def famCellLiftDataR (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    Σ' rT : ReadWords.RangeLetterData (actc) ((EReal) ((Lift) k).range),
      RangeActual (actc) rT ((rSqR) k hk) ((Lift) k).incl.hom :=
  ⟨rangeLetter_ofRangeActual ((rSqR) k hk) ((Lift) k).incl.hom (congrArg InducedCategory.Hom.hom ((Lift) k).incl_iso)
    (fam_cell_lift_proj_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d k
      hk), RangeActual.rangeι _ _ _ _⟩

without_info_trees
open scoped Notation.rTL

without_info_trees
open scoped Notation.rTR

/-- The inclusion of the total-zero lift of the left shore at `r₀` into the square of the probe is range-actual. -/
theorem fam_cell_incl_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    RangeActual (actc) ((rTL) k hk).1 ((rSqL) k hk) ((Lift) k).incl.hom :=
  ((rTL) k hk).2

/-- The inclusion of the total-zero lift of the mirror shore at `l₀` into the square of the probe is range-actual. -/
theorem fam_cell_incl_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    RangeActual (actc) ((rTR) k hk).1 ((rSqR) k hk) ((Lift) k).incl.hom :=
  ((rTR) k hk).2

/-- **The passage of the total-zero lift of the left shore at `r₀` through every word in the wire is range-actual at
the cell**: the compression of the passages of the square of the probe (`rangeActual_liftWord`). -/
theorem fam_cell_lift_word_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) (T : List Bool) :
    RangeActual (actc) (rangeTensor _ ((rTL) k hk).1 ((rW) T)) (rangeTensor _ ((rW) T) ((rTL) k hk).1)
      (((Lift) k).wordPassage T).map.hom :=
  rangeActual_liftWord (rL) ((Sides) k) ((rPL) k hk)
    (fam_cell_letter_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ k hk)
    ((Lift) k) ((rTL) k hk).1
    (fam_cell_incl_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d k hk) T

/-- **The passage of the total-zero lift of the mirror shore at `l₀` through every word in the wire is range-actual at
the cell.** -/
theorem fam_cell_lift_word_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) (T : List Bool) :
    RangeActual (actc) (rangeTensor _ ((rTR) k hk).1 ((rW) T)) (rangeTensor _ ((rW) T) ((rTR) k hk).1)
      (((Lift) k).wordPassage T).map.hom :=
  rangeActual_liftWord (rL) ((Sides) k) ((rPR) k hk)
    (fam_cell_letter_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ k hk)
    ((Lift) k) ((rTR) k hk).1
    (fam_cell_incl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d k hk) T

/-! ### The realizations of the probes and of the lifts at the cell -/

without_info_trees
open scoped Notation.FReal

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.ExtC

/-- **The realization of the left probe of the family at `r₀` is range-actual at the cell**: it is the realization
of the left probe of the cell (`cellUnitReal`). -/
theorem fam_cell_real_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    RangeActual (actc) ((rPL) k hk) ((rW) ((FReal) k).toReal.word) ((FReal) k).toReal.incl.hom := by
  subst hk
  exact ReadWords.rangeActual_ext (rl := rlc) ((UReal) false).toReal.incl_actual

/-- **The realization of the mirror probe of the family at `l₀` is range-actual at the cell.** -/
theorem fam_cell_real_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    RangeActual (actc) ((rPR) k hk) ((rW) ((FReal) k).toReal.word) ((FReal) k).toReal.incl.hom := by
  subst hk
  exact ReadWords.rangeActual_ext (rl := rlc) ((UReal) true).toReal.incl_actual

set_option maxHeartbeats 400000 in
/-- **The realization of the square of the left probe of the family at `r₀` is range-actual at the cell.** -/
theorem fam_cell_pow_incl_l (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) :
    RangeActual (actc) ((rSqL) k hk) ((rW) (Detectors.Alpha.pw ((FReal) k).toReal.word 2))
      (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) k 2).hom := by
  subst hk
  exact ReadWords.rangeActual_ext (rl := rlc)
    (Detectors.Alpha.powIncl_actual (D := ExtC) (S := (ExtC).side) (fun b => ((UReal) b).toReal) false 2)

set_option maxHeartbeats 400000 in
/-- **The realization of the square of the mirror probe of the family at `l₀` is range-actual at the cell.** -/
theorem fam_cell_pow_incl_r (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) :
    RangeActual (actc) ((rSqR) k hk) ((rW) (Detectors.Alpha.pw ((FReal) k).toReal.word 2))
      (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) k 2).hom := by
  subst hk
  exact ReadWords.rangeActual_ext (rl := rlc)
    (Detectors.Alpha.powIncl_actual (D := ExtC) (S := (ExtC).side) (fun b => ((UReal) b).toReal) true 2)

/-! ### The realizations of the lifts in the lexicographic indexing -/

without_info_trees
set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

without_info_trees
open scoped Notation.Real_2

/-- **The realization of the total-zero lift of the left shore at `r₀` is range-actual at the cell**, for every index
`y` of the lifts at that shore. -/
theorem fam_cell_lincl_l (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inl r₀) :
    RangeActual (actc) ((rTL) (ofLex y) hy).1 ((rW) (Detectors.Alpha.pw ((FReal) (ofLex y)).toReal.word 2))
      (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y))).hom :=
  ((rTL) (ofLex y) hy).2.comp
    (fam_cell_pow_incl_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
      (ofLex y) hy)

/-- **The realization of the total-zero lift of the mirror shore at `l₀` is range-actual at the cell**, for every
index `y` of the lifts at that shore. -/
theorem fam_cell_lincl_r (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inr l₀) :
    RangeActual (actc) ((rTR) (ofLex y) hy).1 ((rW) (Detectors.Alpha.pw ((FReal) (ofLex y)).toReal.word 2))
      (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y))).hom :=
  ((rTR) (ofLex y) hy).2.comp
    (fam_cell_pow_incl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
      (ofLex y) hy)

end SymPlGH.Evaluation.Odd.Record
