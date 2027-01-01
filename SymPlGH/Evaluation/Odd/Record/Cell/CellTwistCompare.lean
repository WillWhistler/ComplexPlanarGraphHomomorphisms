module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossReads
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCentre
public import SymPlGH.Evaluation.Odd.Fine.TwistRangeCompress
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The native twist of the two vacua at the cell is the compressed joint crossing (Lemma 15.16 and Section 15,
# Lemma 15.17)

Section 15 (two actual eligible passages of a probe agree on every full total-zero word of the
probe; the mixed pair uses the realised passage; the joint crossing
`C` with `e`-corner `e F(τ)`), Lemma 15.16 (the vacuum `B = C_0` of the host `C`), Section 15 (an
equation of lifted maps holds when it holds at the matching cut), Lemma 15.17 (the blocks of one
dimension `d_B` and the centre column).

* `RangeCentre.ofAWords`: a range vacuum of the words over an alphabet is a range vacuum of the reading of its word;
* `cellVacLetter_false_true_cross`: **the passage of the vacuum lift of the left probe through the mirror probe is the
  joint crossing compressed by the letter of the lift**: both are read at the matching cut as the mixed exchange `τ`
  compressed by the coordinate isometry of the lift, and a reading determines the map;
* `cellStrand_pass_lift`: the passage of a vacuum lift through the letter of a vacuum lift is the compression of its
  passage through the probe of the second lift;
* `cellNativeTwist_eq_cross`, `cellNativeTwist_eq_liftVacTau`: **the native twist of the two vacua is the joint
  crossing compressed to the letters of the vacuum lifts**, `τ_N = (ι_f ⊗ ι_t) C (ι_t^* ⊗ ι_f^*)`;
* `cellHostN_mul_hom`, `cellHostN_unit_hom`, `cellHostN_self_hom`: the product, the unit and the self-passage of the
  host with the native twist are those of the host `C = Q ⊗_C P` compressed to the vacuum letters `ι = ι_t ⊗ ι_f`:
  `k (ι ⊗ ι) μ_C ι^*`, `k' η_C ι^*` and `(ι ⊗ ι) V_p (ι^* ⊗ ι^*)`;
* `cellZNHost`: **the restricted vacuum `Z_N` of the host of the cell**, the read `cellHostRange` with its block
  dimension `d_B` and centre column, with these product, unit and self-passage (`cellZNHost_mul`, `cellZNHost_unit`,
  `cellZNHost_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### A range vacuum of the words over an alphabet, read in the category of the letters -/

namespace SymPlGH.Evaluation.Odd.Structure.RangeCentre

open CategoryTheory MonoidalCategory

variable {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀] [MonoidalPreadditive C₀]
  [MonoidalLinear ℂ C₀] {D₀ : MonoidalDagger C₀} {L : Type} {f : L → C₀} {U : Detectors.Alpha.AWords f}
  (B : RangeCentre (Detectors.Alpha.AWords.dagger D₀ f) U)

/-- **A range vacuum of the words over an alphabet is a range vacuum of the reading of its word**, with the read
maps. -/
def ofAWords : RangeCentre D₀ (Detectors.Alpha.aread f U) where
  e := B.e.hom
  e_idem := congrArg (fun g => g.hom) B.e_idem
  e_adj := congrArg (fun g => g.hom) B.e_adj
  mul := B.mul.hom
  mul_supp := congrArg (fun g => g.hom) B.mul_supp
  unit := B.unit.hom
  unit_supp := congrArg (fun g => g.hom) B.unit_supp
  self := B.self.hom
  self_supp := congrArg (fun g => g.hom) B.self_supp
  mul_assoc := congrArg (fun g => g.hom) B.mul_assoc
  unit_mul := congrArg (fun g => g.hom) B.unit_mul
  mul_unit := congrArg (fun g => g.hom) B.mul_unit
  special := congrArg (fun g => g.hom) B.special
  frobenius := congrArg (fun g => g.hom) B.frobenius
  self_unitary := congrArg (fun g => g.hom) B.self_unitary
  self_adjoint := congrArg (fun g => g.hom) B.self_adjoint
  self_mul := congrArg (fun g => g.hom) B.self_mul
  self_unit := congrArg (fun g => g.hom) B.self_unit
  self_braid := congrArg (fun g => g.hom) B.self_braid
  dB := B.dB
  dB_pos := B.dB_pos
  centre_adjoint := congrArg (fun g => g.hom) B.centre_adjoint
  centre_column := congrArg (fun g => g.hom) B.centre_column

end SymPlGH.Evaluation.Odd.Structure.RangeCentre

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.PJ Notation.Law Notation.VFam Notation.VPf
  Notation.IncC Notation.CrossE Notation.Qo

include hVe hpe hVz in
/-- **The passage of the vacuum lift of the left probe through the mirror probe is the joint crossing compressed by
the letter of the lift** (Section 15): both are read by the padded presentations at the matching cut
as the mixed exchange `τ` compressed by the coordinate isometry of the lift. -/
theorem cellVacLetter_false_true_cross :
    ((VFam).letters false (.inr (.inl true))).map =
      ((IncC) false ▷ Qo) ≫ (CrossE) ≫ (Qo ◁ (EDagC).adjoint ((IncC) false)) := by
  have ft := (cellJVacReads_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz).ft
  have hx := cellCross_readsPair_fine M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
  have hi := cellVacIncC_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw
  have h := Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_whiskerRight (PJ true) hi)
    (Detectors.PaddingPresentations.readsL₂_comp hx
      (Detectors.PaddingPresentations.readsL₂_whiskerLeft (PJ true)
        (Detectors.PaddingPresentations.readsL₂_adjoint hi)))
  exact Detectors.PaddingPresentations.readsL₂_unique ft h

/-! ### The strand passages through the letters of the lifts -/

/-- A passage natural for a split monomorphism `f` (with left inverse `g`) through the source is the compression of
the passage through the target. -/
theorem pass_eq_compress_of_natural {C₁ : Type*} [Category C₁] [MonoidalCategory C₁] {A T T' : C₁} (f : T ⟶ T')
    (g : T' ⟶ T) (hfg : f ≫ g = 𝟙 T) (p : A ⊗ T ⟶ T ⊗ A) (p' : A ⊗ T' ⟶ T' ⊗ A)
    (h : (A ◁ f) ≫ p' = p ≫ (f ▷ A)) : p = (A ◁ f) ≫ p' ≫ (g ▷ A) := by
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, hfg, id_whiskerRight, Category.comp_id]

/-- A crossing compressed on the passing strand and then on the passed strand is the crossing compressed by the
tensor products. -/
theorem compress_cross_tensor {C₁ : Type*} [Category C₁] [MonoidalCategory C₁] {A A' B B' : C₁} (i : A ⟶ A')
    (j : B ⟶ B') (c : B' ⊗ A' ⟶ A' ⊗ B') (j' : B' ⟶ B) (i' : A' ⟶ A) :
    (B ◁ i) ≫ ((j ▷ A') ≫ c ≫ (A' ◁ j')) ≫ (i' ▷ B) = (j ⊗ₘ i) ≫ c ≫ (i' ⊗ₘ j') := by
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange, whisker_exchange_assoc]

open scoped Notation.UReal_cellJ Notation.Lifts_cellJ Notation.Fix_cellJ Notation.Hut_cellJ Notation.Vac
set_option hygiene false in
local notation "Strand" => Detectors.Alpha.liftStrand (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) (Law)

/-- **The passage of a vacuum lift through the letter of a vacuum lift is the compression of its passage through the
probe of the second lift** by the letter of the second lift (Section 15): the strand is natural for the
letter. -/
theorem cellStrand_pass_lift (x y : Bool) :
    ((Strand x).pass (FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))).hom =
      (((Lifts) x).range ◁ (IncC) y) ≫ ((VFam).letters x (.inr (.inl y))).map ≫
        ((EDagC).adjoint ((IncC) y) ▷ ((Lifts) x).range) := by
  have hn := ((Vac) y).ιW_natural (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) (Law) x
  have e := pass_eq_compress_of_natural _ _ ((Vac) y).ιW_iso _ _ hn
  exact congrArg InducedCategory.Hom.hom e

set_option hygiene false in
local notation "NPass" => Detectors.Alpha.liftVacPassages (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) (Law) (Vac)

include hVe hpe hVz in
/-- **The native twist of the two vacua at the cell is the joint crossing compressed to the letters of the vacuum
lifts** (Lemma 15.16): `τ_N = (ι_f ⊗ ι_t) C (ι_t^* ⊗ ι_f^*)`. -/
theorem cellNativeTwist_eq_cross :
    (NPass).nativeTwist.hom =
      ((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) ≫ ((EDagC).adjoint ((IncC) true) ⊗ₘ (EDagC).adjoint ((IncC) false)) := by
  have h1 := cellStrand_pass_lift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer false true
  have h2 := cellVacLetter_false_true_cross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have h3 := congrArg (fun z => (((Lifts) false).range ◁ (IncC) true) ≫ z ≫
    ((EDagC).adjoint ((IncC) true) ▷ ((Lifts) false).range)) h2
  have h4 := compress_cross_tensor ((IncC) true) ((IncC) false) (CrossE) ((EDagC).adjoint ((IncC) false))
    ((EDagC).adjoint ((IncC) true))
  exact h1.trans (h3.trans h4)

/-! ### The host of the cell with the native twist, written on the host `C = Q ⊗_C P` -/

open scoped Notation.Symm Notation.HostN
set_option hygiene false in
local notation "BraidedN" => cellLastBraidedN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw (Law) (Symm)
open scoped Notation.Po_cellJ Notation.muC Notation.etaC

include hVe hpe hVz in
/-- The joint crossing keeps the ranges of the letters of the two vacuum lifts (Section 15). -/
theorem cellCross_keeps_vacua :
    ((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) =
      (((IncC) false ⊗ₘ (IncC) true) ≫ (CrossE) ≫ ((EDagC).adjoint ((IncC) true) ⊗ₘ (EDagC).adjoint ((IncC) false))) ≫
        ((IncC) true ⊗ₘ (IncC) false) :=
  Fine.cross_keeps_ranges _ _ _ _
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false) _
    (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
    (cellLastCross_vacL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellLastCross_vacR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)

set_option hygiene false in
local notation "Ib" => cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw
open scoped RNatCell.Notation.Vp

/-! ### The restricted vacuum `Z_N` of the host of the cell -/

/-- **The restricted vacuum `Z_N` of the host of the cell** (Lemmas 15.16 and 15.17) on `N = X_t ⊗ X_f`: the
uncut host with the native twist as a range vacuum (`cellHostRange`, with its block dimension `d_B` and its centre
column), read in the category of the letters. Its product, unit and self-passage are those of the vacuum restricted
inside the host `C = Q ⊗_C P` (`cellZNHost_mul`, `cellZNHost_unit`, `cellZNHost_self`). -/
noncomputable def cellZNHost :
    Structure.RangeCentre (EDagC) (((Lifts) true).range ⊗ ((Lifts) false).range) :=
  (cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law)
    (Symm)).ofAWords

set_option hygiene false in
local notation "ZH" => cellZNHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw
  h_vv lxfer

end SymPlGH.Evaluation.Odd.Record
