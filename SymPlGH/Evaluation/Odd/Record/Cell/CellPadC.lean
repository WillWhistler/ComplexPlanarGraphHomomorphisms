module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDReads
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePadJoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The joint padding of the two probes at the cell (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (at the matching cut `e :=
z_(i,j)`: `S := eF_A(V)`, `Sᵛ = F_A(V)ᵛ e`), Lemma 15.16 (the free
presentations of a probe through the pads, iterated on words of probes), Theorem 15.11 (the rank
fraction of a position on the wire).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the words with the projection letters:

* `cellCutE`: **the matching cut** `e = z^L_{l₀} z^R_{r₀}`, actual, self-adjoint and idempotent, commuting with the cut
  probes and with the probes of both shores (`cellCutE_commD`, `cellCutE_commP`);
* `cellPadLetM`, `cellPadLetH`: **the pads `S = eW` and `Sᵛ = Wᵛe`** as projection letters, with `cellPadV` the unitary
  of `Sᵛ` onto the genuine dual of `S`;
* `cellPadEnd`, `cellPadEnd_evNorm`, `cellPad_left_cancel`, `cellPad_right_cancel`: **tensoring with the pads is
  faithful**: `E = S Sᵛ` with the evaluation normalised by the rank statement of the wire at the cell;
* `cellPadIM`, `cellPadIH` (with `_iso`, `_range`): the pads of the cut inside the pads `pW`, `Wᵛp` of each shore;
* `cellPadJ`: **the padded presentations of the probe of each shore with the pads of the matching cut**;
  `cellPadXo`, `cellPadX`: their coordinates are those of the paddings of the shores (`cellShorePad`), the points of
  the base word of the range of the probe; `cellPadIMw`, `cellPadIHw`: the pads of the cut inside those of the shores
  as maps of words; `cellPadJ_restrictsL`, `cellPadJ_restrictsR`: the presentations at the cut restrict those of the
  shores with the same coordinates;
* `cellPadJ_readsL`, `cellPadJ_readsR` and the forms on powers: maps read by the padding of a shore are read by the
  padding of the cut;
* `cellWordObj`, `cellPadW`, `cellPadC`: **the presentations of every word of probes** (closed by the unit) with the
  pads of the matching cut, and that of the pair `P_t P_f`;
* `cellPDD_joint_reads_false`, `cellPDD_joint_reads_true`, `cellPDD_pair_readsL`, `cellPDD_pair_readsR`: **the
  total-zero pairs of the two probes** on their squares, read by the presentations of the cut as `P_DD^t ⊗ P_DD^f`, in
  the coordinates `cellPadXo₂` of the squares (`cellPDDXL`, `cellPDDXR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (RestrictsL RestrictsR ReadsL₂ ReadsR₂
  readsL_of_restrictsL readsR_of_restrictsR restrictsL_power restrictsR_power powerCoord power)
open scoped Kronecker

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

open scoped Notation.Pre Notation.actc Notation.rlc Notation.ExtC RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.PRC
  Notation.PLift RNatCell.Notation.PadL RNatCell.Notation.PadR

set_option hygiene false in
local notation "eC" => cellCutE M O hV l₀ r₀

open scoped Notation.Wc_cellJ

set_option hygiene false in
local notation "DCc" => cellDualCut M O hV hp pL1 pLv l₀ r₀

open scoped Notation.LetM Notation.LetH

set_option hygiene false in
local notation "Vc" => cellPadV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀

open scoped RNatCell.Notation.IM RNatCell.Notation.IH

set_option hygiene false in
local notation "EndC" => cellPadEnd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

open scoped Notation.PJ

set_option hygiene false in
local notation "PW" => cellPadW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.SPad Notation.XoC

set_option hygiene false in
local notation "XoC₂" => cellPadXo₂ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

open scoped Notation.PX RNatCell.Notation.IMw RNatCell.Notation.IHw Notation.DagW Notation.WdC

set_option hygiene false in
local notation "KwC" => BimCat.wordCoordReading (ReadWords.extRead (actc) (Pre).toShores.read)

set_option hygiene false in
local notation "SqL" => cellPDDXL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
local notation "SqR" => cellPDDXR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

/-! ### The matching cut -/

/-- **The matching cut of the cell** `e = z^L_{l₀} z^R_{r₀}`
(Lemma 15.17: `e := z_(i,j)`): the central element of the cell
as an endomorphism of the unit. -/
abbrev cellCutE : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  BimCat.centralUnit (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))

/-- The matching cut is the product of the left and the right position of the cell. -/
theorem cellCutE_eq : M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀ = eC :=
  M.leftPosS_comp_rightPosS O hV (l₀, r₀)

/-- The cut projection of the cell is idempotent. -/
theorem cellCutE_idem : eC ≫ eC = eC :=
  BimCat.centralUnit_idem _ _ (M.cellPos_mul_self O hV (l₀, r₀))

/-- The cut projection of the cell is self-adjoint. -/
theorem cellCutE_adjoint : BimCat.adj eC = eC :=
  BimCat.adj_centralUnit _ _ (M.cellPos_star O hV (l₀, r₀))

include hl₀ hr₀ in
/-- **The matching cut is actual** over the members opened by the slots before the last two. -/
theorem cellCutE_actual :
    (InducedCategory.homMk eC : @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
      (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ (actc).actual := by
  have h := cellOpenedAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀
  rwa [cellCutE_eq] at h

/-- **The matching cut commutes with the cut probes of both shores**: its two factors are an own position of the shore
(`own_D`) and the position cutting the probe. -/
theorem cellCutE_commD : ∀ b, UnitCommutes eC ((Pre).toShores.sh b).S.X.DF.obj
  | false => by
    rw [← cellCutE_eq]
    exact unitCommutes_comp_of (((Pre).toShores.sh false).S.own_D ⟨0, Nat.one_pos⟩)
      (Detectors.Alpha.unitCommutes_of_isometry (d := BimCat.bimMonoidalDagger) _ (hostc).kiso (hostc).hpA)
  | true => by
    rw [← cellCutE_eq]
    exact unitCommutes_comp_of
      (Detectors.Alpha.unitCommutes_of_isometry (d := BimCat.bimMonoidalDagger) _ (hostR).kiso (hostR).hpA)
      (((Pre).toShores.sh true).S.own_D ⟨0, Nat.one_pos⟩)

/-- **The matching cut commutes with the probes of both shores**: its two factors are an own and an opposite position
of each shore (`own_commute`, `opp_commute`). -/
theorem cellCutE_commP : ∀ b, UnitCommutes eC ((Pre).toShores.sh b).S.probe.obj
  | false => by
    rw [← cellCutE_eq]
    exact unitCommutes_comp_of (((Pre).toShores.sh false).S.own_commute ⟨0, Nat.one_pos⟩)
      (((Pre).toShores.sh false).S.opp_commute ⟨0, Nat.one_pos⟩)
  | true => by
    rw [← cellCutE_eq]
    exact unitCommutes_comp_of (((Pre).toShores.sh true).S.opp_commute ⟨0, Nat.one_pos⟩)
      (((Pre).toShores.sh true).S.own_commute ⟨0, Nat.one_pos⟩)

/-! ### The pads of the matching cut -/

/-- The dual of the cut wire `eW` inside `F(Vᵛ)` (Lemmas 13.19 and 15.16): the dual cut of the left side at the matching
cut. -/
abbrev cellDualCut :=
  dualCut O.res hV hp M.leftSide.W M.leftSide.Wv M.leftSide.cap_hom M.leftSide.cup_hom pL1 pLv
    (passesCarrier_unitC O.res hV hp) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
    (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pL1)
    (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pLv)
    (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_unitC O.res hV hp))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) pL1)
    (passesCarrier_tensor O.res hV hp _ _ pL1 (passesCarrier_tensor O.res hV hp _ _ pLv pL1))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pLv pL1) pLv)
    (passesCarrier_tensor O.res hV hp _ _ pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))
    copy_snake_left copy_snake_right (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
    (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))

/-- The dual cut inclusion is an isometry. -/
theorem cellDualCut_iso : DCc ≫ BimCat.adj DCc = 𝟙 _ := dualCut_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The range projection of the dual cut inclusion is the right unit projection of the letter of
    the carrier data. -/
theorem cellDualCut_range : BimCat.adj DCc ≫ DCc = unitRight eC (carrierData O.res M.Lv hV hp pLv).letter :=
  dualCut_range _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

include hl₀ hr₀ in
/-- **The pad `S = eW` of the matching cut** (Lemma 15.17) as a projection letter: the range of the left action of `e`
on the wire `W = F(V)`. -/
def cellPadLetM : ReadWords.ProjLetter (actc) :=
  ⟨.letter (Sum.inl ShoreCharged.V), BimCat.cutProj (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) Wc,
    actual_unitLeft (actc) (cellCutE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀) _,
    BimCat.cutProj_idem _ _ _ (M.cellPos_mul_self O hV (l₀, r₀)),
    BimCat.cutProj_sa _ _ _ (M.cellPos_star O hV (l₀, r₀))⟩

/-- The range projection of the dual cut is idempotent. -/
theorem cellDualCut_proj_idem : (BimCat.adj DCc ≫ DCc) ≫ (BimCat.adj DCc ≫ DCc) = BimCat.adj DCc ≫ DCc := by
  rw [Category.assoc, reassoc_of% (cellDualCut_iso M O hV hp pL1 pLv l₀ r₀)]

/-- The range projection of the dual cut is self-adjoint. -/
theorem cellDualCut_proj_adjoint : BimCat.adj (BimCat.adj DCc ≫ DCc) = BimCat.adj DCc ≫ DCc := by
  rw [BimCat.adj_comp_bim', BimCat.adj_adj_bim]

include hl₀ hr₀ in
/-- The range projection of the dual cut is actual: it is the right action of the matching cut. -/
theorem cellDualCut_proj_actual :
    (InducedCategory.homMk (BimCat.adj DCc ≫ DCc) : @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M)
      (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ (.letter (Sum.inl ShoreCharged.Vd))
        (.letter (Sum.inl ShoreCharged.Vd))) ∈ (actc).actual :=
  baseHom_mem_of_eq (actc) (cellDualCut_range M O hV hp pL1 pLv l₀ r₀)
    (actual_unitRight (actc) (cellCutE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀) _)

/-- **The pad `Sᵛ = Wᵛe` of the matching cut** (Lemma 15.17) as a projection letter: the range of the dual cut in
`F(Vᵛ)`, the right action of `e`. -/
def cellPadLetH : ReadWords.ProjLetter (actc) :=
  ⟨.letter (Sum.inl ShoreCharged.Vd), BimCat.adj DCc ≫ DCc,
    cellDualCut_proj_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀,
    cellDualCut_proj_idem M O hV hp pL1 pLv l₀ r₀, cellDualCut_proj_adjoint M O hV hp pL1 pLv l₀ r₀⟩

/-- **The pad `Sᵛ` is the genuine dual of `S`**: the unitary of the range of the dual cut onto `(eW)ᵛ`. -/
def cellPadV : PRC (LetH) ⟶ BimCat.dualObj (BimCat.cutObj (M.cellPos O hV (l₀, r₀))
    (M.cellPos_central O hV (l₀, r₀)) Wc (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))) :=
  ReadWords.projJ (LetH) ≫ BimCat.adj DCc

/-- The pad map `V` is an isometry. -/
theorem cellPadV_iso : Vc ≫ BimCat.adj Vc = 𝟙 _ :=
  (BimCat.unitary_of_ranges (ReadWords.projJ_iso (LetH)) (cellDualCut_iso M O hV hp pL1 pLv l₀ r₀)
    (BimCat.rangeι_range _ _ _)).1

/-- The pad map `V` is a coisometry. -/
theorem cellPadV_coiso : BimCat.adj Vc ≫ Vc = 𝟙 _ :=
  (BimCat.unitary_of_ranges (ReadWords.projJ_iso (LetH)) (cellDualCut_iso M O hV hp pL1 pLv l₀ r₀)
    (BimCat.rangeι_range _ _ _)).2

/-- The scale of the evaluation of the pads: the square root of the rank fraction `|S| |T| / q` of the matching cut on
the wire. -/
def cellPadScale : ℂ :=
  ((Real.sqrt ((M.toPair.left.S.card : ℝ) * M.toPair.mirror.S.card / q) : ℝ) : ℂ)

/-- The squared absolute value of the pad scale is the product of the two shore cardinalities
    divided by `q`. -/
theorem cellPadScale_sq : star (cellPadScale M) * cellPadScale M =
    (M.toPair.left.S.card : ℂ) * M.toPair.mirror.S.card * (q : ℂ)⁻¹ := by
  unfold cellPadScale
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- The pad scale is nonzero. -/
theorem cellPadScale_ne : cellPadScale M ≠ 0 := by
  intro h
  have e := cellPadScale_sq M
  rw [h, mul_zero] at e
  exact M.toPair.cellScale_ne e.symm

/-- **The endomorphism algebra `E = S Sᵛ` of the pads of the matching cut** (Lemmas 15.16 and 15.17), in the words with
the projection letters: the cut endomorphism algebra of `eW` with the dual read through `cellPadV`. -/
def cellPadEnd : EndAlgebra (ReadWords.dagger (ReadWords.extRead (actc) (Pre).toShores.read)
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) where
  M := .letter (Sum.inr (LetM))
  Md := .letter (Sum.inr (LetH))
  ev := InducedCategory.homMk ((Vc ▷ _) ≫ (BimCat.cutEnd (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
    Wc (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀)) (cellPadScale M)).ev)
  unit := InducedCategory.homMk ((BimCat.cutEnd (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
    Wc (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀)) (cellPadScale M)).unit ≫
      (_ ◁ BimCat.adj Vc))

/-- **The evaluation of the pads of the matching cut is normalised** (Lemma 15.17), from the rank statement of the wire
at the cell (Theorem 15.11, `trace_wire_cell`). -/
theorem cellPadEnd_evNorm : (EndC).EvNorm := by
  have h := BimCat.cutEnd_evNorm (z := M.cellPos O hV (l₀, r₀)) (hz := M.cellPos_central O hV (l₀, r₀)) (W := Wc)
    (hidem := M.cellPos_mul_self O hV (l₀, r₀)) (hstar := M.cellPos_star O hV (l₀, r₀))
    (fun k => M.toPair.trace_wire_cell O hV hp pL1 (l₀, r₀) k) (cellPadScale_sq M) (cellPadScale_ne M)
  unfold EndAlgebra.EvNorm at h ⊢
  ext1
  exact BimCat.evNorm_of_coiso h (cellPadV_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀)

/-- **Tensoring with the pad `S` on the left is faithful** (Lemma 15.16). -/
theorem cellPad_left_cancel {A B : ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read)} {f g : A ⟶ B}
    (e : .letter (Sum.inr (LetM)) ◁ f = .letter (Sum.inr (LetM)) ◁ g) : f = g :=
  (EndC).whiskerLeft_injective (cellPadEnd_evNorm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀) e

/-- **Tensoring with the pad `Sᵛ` on the right is faithful** (Lemma 15.16). -/
theorem cellPad_right_cancel {A B : ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read)} {f g : A ⟶ B}
    (e : f ▷ .letter (Sum.inr (LetH)) = g ▷ .letter (Sum.inr (LetH))) : f = g :=
  (EndC).whiskerRight_md_injective (cellPadEnd_evNorm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀) e

/-! ### The pads of the cut inside the pads of the shores -/

/-- The matching cut lies under the position cutting the probe of the left shore. -/
theorem cellPos_le_left :
    M.cellPos O hV (l₀, r₀) * M.leftSide.pos O hV (M.outerFamily.slotAt O.sort true r₀) = M.cellPos O hV (l₀, r₀) := by
  change M.leftSide.pos O hV _ * M.rightSide.pos O hV _ * M.leftSide.pos O hV _ =
    M.leftSide.pos O hV (M.outerFamily.slotAt O.sort true r₀) *
      M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false l₀)
  rw [mul_assoc, ← M.leftSide.pos_central O hV _ (M.rightSide.pos O hV _), ← mul_assoc, M.leftSide.pos_idem O hV _]

/-- The matching cut lies under the position cutting the probe of the mirror shore. -/
theorem cellPos_le_right :
    M.cellPos O hV (l₀, r₀) * M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false l₀) =
      M.cellPos O hV (l₀, r₀) := by
  change M.leftSide.pos O hV _ * M.rightSide.pos O hV _ * M.rightSide.pos O hV _ =
    M.leftSide.pos O hV (M.outerFamily.slotAt O.sort true r₀) *
      M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false l₀)
  rw [mul_assoc, M.rightSide.pos_idem O hV _]

/-- The adjoint of the identity of `W` composed with the identity is the identity. -/
theorem cellW_adj_id : BimCat.adj (𝟙 Wc) ≫ 𝟙 Wc = 𝟙 Wc := by
  rw [BimCat.adj_id_bim', Category.comp_id]

/-- The identity of `W` composed with its adjoint is the identity. -/
theorem cellW_id_adj : 𝟙 Wc ≫ BimCat.adj (𝟙 Wc) = 𝟙 Wc := by
  rw [BimCat.adj_id_bim', Category.comp_id]

/-- **The pad `S = eW` inside the pad `pW` of each shore** (Lemmas 15.16 and 15.17): inside `z^R W` for the left shore,
and inside `z^L W'` through the source identification `W' ≅ W` for the mirror shore. -/
def cellPadIM : ∀ b : Bool, PRC (LetM) ⟶ ((Pre).toShores.sh b).S.A.M
  | false => BimCat.cutIncl (M.cellPos_central O hV (l₀, r₀))
      (M.leftSide.pos_central O hV (M.outerFamily.slotAt O.sort true r₀)) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.leftSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.leftSide.pos_star O hV _) (𝟙 Wc)
  | true => BimCat.cutIncl (M.cellPos_central O hV (l₀, r₀))
      (M.rightSide.pos_central O hV (M.outerFamily.slotAt O.sort false l₀)) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.rightSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.rightSide.pos_star O hV _)
      (M.srcWire O hV hp pR1 pL1)

/-- **The pad `Sᵛ` inside the pad `Wᵛp` of each shore**: the conjugate inclusions read through `cellPadV`. -/
def cellPadIH : ∀ b : Bool, PRC (LetH) ⟶ ((Pre).toShores.sh b).S.A.Md
  | false => BimCat.conjIncl (M.cellPos_central O hV (l₀, r₀))
      (M.leftSide.pos_central O hV (M.outerFamily.slotAt O.sort true r₀)) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.leftSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.leftSide.pos_star O hV _) (Vc) (𝟙 Wc)
  | true => BimCat.conjIncl (M.cellPos_central O hV (l₀, r₀))
      (M.rightSide.pos_central O hV (M.outerFamily.slotAt O.sort false l₀)) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.rightSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.rightSide.pos_star O hV _) (Vc)
      (M.srcWire O hV hp pR1 pL1)

/-- The middle pad inclusions are isometries. -/
theorem cellPadIM_iso : ∀ b, IM b ≫ BimCat.adj (IM b) = 𝟙 _
  | false => BimCat.cutIncl_iso _ _ _ _ _ _ (cellPos_le_left M O hV l₀ r₀) (cellW_adj_id M O hV hp pL1)
  | true => BimCat.cutIncl_iso _ _ _ _ _ _ (cellPos_le_right M O hV l₀ r₀) (M.srcWire_coiso O hV hp pR1 pL1)

/-- The range projection of each middle pad inclusion is the left unit projection of the shore. -/
theorem cellPadIM_range : ∀ b, BimCat.adj (IM b) ≫ IM b = unitLeft eC ((Pre).toShores.sh b).S.A.M
  | false => BimCat.cutIncl_range _ _ _ _ _ _ (cellW_id_adj M O hV hp pL1)
  | true => BimCat.cutIncl_range _ _ _ _ _ _ (M.srcWire_iso O hV hp pR1 pL1)

/-- The host pad inclusions are isometries. -/
theorem cellPadIH_iso : ∀ b, IH b ≫ BimCat.adj (IH b) = 𝟙 _
  | false => BimCat.conjIncl_iso _ _ _ _ _ _ (cellPos_le_left M O hV l₀ r₀)
      (cellPadV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
      (cellW_adj_id M O hV hp pL1)
  | true => BimCat.conjIncl_iso _ _ _ _ _ _ (cellPos_le_right M O hV l₀ r₀)
      (cellPadV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
      (M.srcWire_coiso O hV hp pR1 pL1)

/-- The range projection of each host pad inclusion is the right unit projection of the shore. -/
theorem cellPadIH_range : ∀ b, BimCat.adj (IH b) ≫ IH b = unitRight eC ((Pre).toShores.sh b).S.A.Md
  | false => BimCat.conjIncl_range _ _ _ _ _ _
      (cellPadV_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
      (cellW_id_adj M O hV hp pL1)
  | true => BimCat.conjIncl_range _ _ _ _ _ _
      (cellPadV_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
      (M.srcWire_iso O hV hp pR1 pL1)

/-! ### The padded presentations at the matching cut -/

/-- **The padded presentations of the probe of each shore with the pads of the matching cut** (Lemmas 15.16 and 15.17):
the paddings of the shores restricted to `S = eW` and `Sᵛ = Wᵛe`. -/
def cellPadJ : ∀ b : Bool, PaddingPresentations (KwC) (.letter (Sum.inr (LetM))) (.letter (Sum.inr (LetH)))
    ((ExtC).side b).probe.obj
  | false => (Pre).toShores.extPadJoint O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false) (IM false)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (IH false)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)
  | true => (Pre).toShores.extPadJoint O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true) (IM true)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (IH true)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)

/-- **The paddings of the two shores** (Lemma 15.16): `cellExtPadL` for the left shore, `cellExtPadR` for the
mirror shore. -/
abbrev cellShorePad : ∀ b : Bool, PaddingPresentations (KwC) (.letter (Sum.inl (.M b))) (.letter (Sum.inl (.Md b)))
    ((ExtC).side b).probe.obj
  | false => PadL
  | true => PadR

/-! ### The coordinates of the matching cut -/

/-- **The coordinates of the probe of each shore**: the points of the base word of its range, shared by the paddings
of the shore and of the matching cut (Lemma 15.16). -/
abbrev cellPadXo (b : Bool) : SymPlGH.Evaluation.Frames.Coord :=
  ⟨Fine.wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))) (rlc (.D b)).base⟩

/-- **The coordinates of a probe at the matching cut are those at its shore**: the identity of the coordinates of the
base word of its range. -/
def cellPadX : ∀ b : Bool, (PJ b).Xo ⟶ (SPad b).Xo
  | false => 𝟙 (XoC false)
  | true => 𝟙 (XoC true)

/-- **The coordinates of the square of the probe of each shore.** -/
abbrev cellPadXo₂ (b : Bool) : SymPlGH.Evaluation.Frames.Coord :=
  XoC b ⊗ (XoC b ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord)

/-- The square of the left pad crossing is the identity. -/
theorem cellPadX_square_false : powerCoord ((ExtC).side false) (PX false) 2 = 𝟙 (XoC₂ false) :=
  (congrArg (fun f => 𝟙 (XoC false) ⊗ₘ f) (MonoidalCategory.id_tensorHom_id (XoC false) (𝟙_ _))).trans
    (MonoidalCategory.id_tensorHom_id (XoC false) (XoC false ⊗ 𝟙_ _))

/-- The square of the right pad crossing is the identity. -/
theorem cellPadX_square_true : powerCoord ((ExtC).side true) (PX true) 2 = 𝟙 (XoC₂ true) :=
  (congrArg (fun f => 𝟙 (XoC true) ⊗ₘ f) (MonoidalCategory.id_tensorHom_id (XoC true) (𝟙_ _))).trans
    (MonoidalCategory.id_tensorHom_id (XoC true) (XoC true ⊗ 𝟙_ _))

/-- **`P_DD` of the left probe in the coordinates of the base word of its range.** -/
abbrev cellPDDXL : XoC₂ false ⟶ XoC₂ false :=
  cellPDDΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- **`P_DD` of the mirror probe in the coordinates of the base word of its range.** -/
abbrev cellPDDXR : XoC₂ true ⟶ XoC₂ true :=
  cellPDDΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-! ### The paddings of the shores restrict to the matching cut -/

/-- **The pad `S` inside the pad of each shore**, as a map of words. -/
abbrev cellPadIMw (b : Bool) : @Quiver.Hom (WdC) _ (.letter (Sum.inr (LetM))) (.letter (Sum.inl (.M b))) :=
  InducedCategory.homMk (IM b)

/-- **The pad `Sᵛ` inside the dual pad of each shore**, as a map of words. -/
abbrev cellPadIHw (b : Bool) : @Quiver.Hom (WdC) _ (.letter (Sum.inr (LetH))) (.letter (Sum.inl (.Md b))) :=
  InducedCategory.homMk (IH b)

/-- The middle pad inclusions on the words are isometries. -/
theorem cellPadIMw_iso (b : Bool) : IMw b ≫ DagW (IMw b) = 𝟙 _ := by
  ext1
  exact cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b

/-- The host pad inclusions on the words are isometries. -/
theorem cellPadIHw_iso (b : Bool) : IHw b ≫ DagW (IHw b) = 𝟙 _ := by
  ext1
  exact cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b

/-- **The padded presentations at the matching cut restrict those of the shores** (left form), with the same
coordinates (Lemma 15.16). -/
theorem cellPadJ_restrictsL : ∀ b : Bool, RestrictsL (SPad b) (PJ b) (IMw b) (IHw b) (PX b)
  | false => (Pre).toShores.extPadJoint_restrictsL (m' := Sum.inr (LetM)) (h' := Sum.inr (LetH))
      O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false) (IM false)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (IH false)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)
  | true => (Pre).toShores.extPadJoint_restrictsL (m' := Sum.inr (LetM)) (h' := Sum.inr (LetH))
      O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true) (IM true)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (IH true)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)

/-- **The padded presentations at the matching cut restrict those of the shores** (right form). -/
theorem cellPadJ_restrictsR : ∀ b : Bool, RestrictsR (SPad b) (PJ b) (IMw b) (IHw b) (PX b)
  | false => (Pre).toShores.extPadJoint_restrictsR (m' := Sum.inr (LetM)) (h' := Sum.inr (LetH))
      O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false) (IM false)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (IH false)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)
  | true => (Pre).toShores.extPadJoint_restrictsR (m' := Sum.inr (LetM)) (h' := Sum.inr (LetH))
      O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true) (IM true)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (IH true)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ e)

/-- **Maps of a power of a probe read by the padding of its shore are read by the padding of the matching cut**
(left form). -/
theorem cellPadJ_power_readsL (b : Bool) (n : ℕ) {φ : ((ExtC).side b).power n ⟶ ((ExtC).side b).power n}
    {Φ : (power ((ExtC).side b) (SPad b) n).Xo ⟶ (power ((ExtC).side b) (SPad b) n).Xo}
    (h : (power ((ExtC).side b) (SPad b) n).ReadsL φ Φ) :
    (power ((ExtC).side b) (PJ b) n).ReadsL φ (powerCoord ((ExtC).side b) (PX b) n ≫ Φ ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (powerCoord ((ExtC).side b) (PX b) n)) :=
  readsL_of_restrictsL (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ b) (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b)
    (restrictsL_power ((ExtC).side b) (cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw b) n) h

/-- **Maps of a power of a probe read by the padding of its shore are read by the padding of the matching cut**
(right form). -/
theorem cellPadJ_power_readsR (b : Bool) (n : ℕ) {φ : ((ExtC).side b).power n ⟶ ((ExtC).side b).power n}
    {Φ : (power ((ExtC).side b) (SPad b) n).Xo ⟶ (power ((ExtC).side b) (SPad b) n).Xo}
    (h : (power ((ExtC).side b) (SPad b) n).ReadsR φ Φ) :
    (power ((ExtC).side b) (PJ b) n).ReadsR φ (powerCoord ((ExtC).side b) (PX b) n ≫ Φ ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (powerCoord ((ExtC).side b) (PX b) n)) :=
  readsR_of_restrictsR (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ b) (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b)
    (restrictsR_power ((ExtC).side b) (cellPadJ_restrictsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw b) n) h

/-! ### The presentations of the words of probes -/

/-- **The word of probes `u`** of the cell (`true` the probe of the mirror shore), in the given order and closed by
the unit. -/
abbrev cellWordObj : List Bool → WdC :=
  PaddingPresentations.listObj (fun b => ((ExtC).side b).probe.obj)

/-- **The presentations of every word of probes with the pads of the matching cut** (Lemma 15.16: the
presentations iterate): the tensor products of the presentations of the probes. -/
abbrev cellPadW : ∀ u : List Bool, PaddingPresentations (KwC) (.letter (Sum.inr (LetM))) (.letter (Sum.inr (LetH)))
    (cellWordObj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u) :=
  PaddingPresentations.listPres
    (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ e)
    (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ e) (PJ)

/-! ### The total-zero pairs of the two probes at the matching cut -/

private theorem sandwich_id {X : SymPlGH.Evaluation.Frames.Coord} {Φ x : X ⟶ X} (hx : x = 𝟙 X) :
    x ≫ Φ ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint x = Φ := by
  subst hx
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, Category.id_comp, Category.comp_id]

private theorem readsL_coord_eq {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
    [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {κ : PadCoordReading dw}
    {Mp Hp X : Cw} {Pr : PaddingPresentations κ Mp Hp X} {φ : X ⟶ X} {Φ Φ' : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsL φ Φ)
    (e : Φ = Φ') : Pr.ReadsL φ Φ' := e ▸ h

private theorem readsR_coord_eq {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
    [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {κ : PadCoordReading dw}
    {Mp Hp X : Cw} {Pr : PaddingPresentations κ Mp Hp X} {φ : X ⟶ X} {Φ Φ' : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsR φ Φ)
    (e : Φ = Φ') : Pr.ReadsR φ Φ' := e ▸ h

/-- **The total-zero pair of the left probe on its square, read by the padding of the matching cut** as its `P_DD`
(both presentations). -/
theorem cellPDD_joint_reads_false :
    (power ((ExtC).side false) (PJ false) 2).ReadsL ((PLift) false).proj (SqL) ∧
      (power ((ExtC).side false) (PJ false) 2).ReadsR ((PLift) false).proj (SqL) :=
  ⟨readsL_coord_eq (cellPadJ_power_readsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw false 2 (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).1)
      (sandwich_id (X := XoC₂ false) (Φ := SqL) (cellPadX_square_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)),
    readsR_coord_eq (cellPadJ_power_readsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw false 2 (cellPDDLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).2)
      (sandwich_id (X := XoC₂ false) (Φ := SqL) (cellPadX_square_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))⟩

/-- **The total-zero pair of the mirror probe on its square, read by the padding of the matching cut** as its
`P_DD` (both presentations). -/
theorem cellPDD_joint_reads_true :
    (power ((ExtC).side true) (PJ true) 2).ReadsL ((PLift) true).proj (SqR) ∧
      (power ((ExtC).side true) (PJ true) 2).ReadsR ((PLift) true).proj (SqR) :=
  ⟨readsL_coord_eq (cellPadJ_power_readsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw true 2 (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).1)
      (sandwich_id (X := XoC₂ true) (Φ := SqR) (cellPadX_square_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)),
    readsR_coord_eq (cellPadJ_power_readsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw true 2 (cellPDDLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).2)
      (sandwich_id (X := XoC₂ true) (Φ := SqR) (cellPadX_square_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))⟩

end SymPlGH.Evaluation.Odd.Record
